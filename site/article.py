"""Compile the manuscript's TeX subset to linked static HTML. Fail on unknown markup."""
from collections import Counter
from html import escape
import json
import re
import shutil
import subprocess
from xml.etree import ElementTree

from article_index import SITE, PAPER, INDEX, digest
from page_view import pages

HOME = 'https://siyuan-chat.github.io/market-crash-reachability/'
TITLE = 'When Can Markets Crash Without News?'
KATEX = SITE.parent / 'build' / 'katex'
LABEL = re.compile(r'\\label\{([^}]+)\}')
HEAD = re.compile(r'\\((?:sub){0,2}section|paragraph)\{')
ENV = re.compile(r'\\begin\{(abstract|equation\*?|align|proof|theorem|lemma|corollary|definition|'
                 r'proposition|remark|table|tabularx|figure|enumerate)\}(.*?)\\end\{\1\}|'
                 r'\\\[(.*?)\\\]|(?m:^\\(?:(?:sub){0,2}section|paragraph)\{[^\n]*)|'
                 r'\\bibliography\{references\}|\\supplementstart\b', re.S)
FONT_NAMES = ('AMS-Regular Caligraphic-Bold Caligraphic-Regular Fraktur-Bold Fraktur-Regular '
              'Main-Bold Main-BoldItalic Main-Italic Main-Regular Math-BoldItalic Math-Italic '
              'SansSerif-Bold SansSerif-Italic SansSerif-Regular Script-Regular Size1-Regular '
              'Size2-Regular Size3-Regular Size4-Regular Typewriter-Regular').split()
READER_FILES = {'paper.html','guide.html','paper-flow.html','guide-flow.html',
                'reader.css','reader.js','symbols.js','katex/katex.min.css',
                'katex/LICENSE.txt', *(f'katex/fonts/KaTeX_{name}.woff2' for name in FONT_NAMES),
                *(f'figures/fig{i}.svg' for i in range(1,9))}


def group(s, pos):
    """Consume a balanced argument, including escaped braces inside math."""
    if s[pos:pos+1] != '{':
        raise ValueError(s[max(0,pos-32):pos+50])
    level = 0
    for m in re.finditer(r'\\.|[{}]', s[pos:]):
        if m[0] == '{':
            level += 1
        elif m[0] == '}':
            level -= 1
            if not level:
                return s[pos+1:pos+m.start()], pos+m.end()
    raise ValueError(s[pos:pos+120])


def source(name):
    return (PAPER / (name + '.tex')).read_text(encoding='utf8')


def manuscript():
    s = source('paper').split(r'\maketitle',1)[1].split(r'\end{document}')[0]
    core = source('core_notation')
    core = core[:core.index(r'\begingroup')] + core[core.index(r'\begin{tabularx}'):].split(r'\end{tabularx}')[0] + r'\end{tabularx}'
    supp = source('supplement').split(r'\end{center}',1)[1]
    s = s.replace(r'\input{mechanics}',source('mechanics')).replace(r'\input{core_notation}',core)
    s = s.replace(r'\input{supplement}',r'\supplementstart'+'\n'+supp)
    s = re.sub(r'(?m)^%.*$|\\(?:clearpage|FloatBarrier|appendix|noindent|medskip)\b|'
               r'\\Needspace\{\d+\\baselineskip\}|\\bibliographystyle\{abbrv\}', '', s)
    return s.replace(r'{\footnotesize\url',r'\url').replace(r'\par}', '\n\n')


def text(s):
    return escape(s, quote=False).replace('---','—').replace('--','–').replace('~','\u00a0').replace("''",'”')


def selflink(key, label):
    return f'<a href="#{key}" class="self">{label}</a>'


def alias(keys):
    return ''.join(f'<span class="alias" id="{k}"></span>' for k in keys)


class Reader:
    def __init__(self, guide=False):
        info = json.loads(INDEX.read_text(encoding='utf8'))
        if info['source'] != digest():
            raise ValueError('Recompile the manuscript and refresh site/article_index.py.')
        self.guide = guide
        self.num = info['numbers']
        self.bib = info['bibliography']
        self.citations = {k:i for i,k in enumerate(self.bib,1)}
        self.maths = {}
        self.sections = []
        self.notes = []
        self.footcount = self.figcount = self.proofs = 0
        self.calls = Counter()
        self.counters = [0,0,0]
        self.phase = 'Main text'
        self.results = 0

    def math(self, expr, display=False):
        expr = expr.strip()
        if not expr or LABEL.search(expr):
            raise ValueError(expr)
        ident = self.maths.setdefault((expr,display),len(self.maths))
        return f'@@M{ident}@@'

    def inline(self, s):
        s = s.replace(r'{\"o}','ö').replace(r"{\'a}",'á').replace(r'{\c{C}}','Ç')
        s = s.replace('\\'+chr(96)+'a','à').replace(chr(96)*2,'“')
        s = ' '.join(s.split())
        out = []
        pos = 0
        while pos < len(s):
            m = re.match(r'[^{}$\\]+',s[pos:])
            if m:
                out.append(text(m[0]))
                pos += len(m[0])
                continue
            if s[pos]=='$':
                stop = s.index('$',pos+1)
                out.append(self.math(s[pos+1:stop]))
                pos = stop+1
                continue
            if s[pos]=='{':
                inner,pos = group(s,pos)
                out.append('<i>'+self.inline(inner[4:])+'</i>' if inner.startswith(r'\em ') else self.inline(inner))
                continue
            m = re.match(r'\\([A-Za-z]+|.)',s[pos:])
            if not m:
                raise ValueError(s[max(0,pos-30):pos+64])
            cmd=m[1]
            pos += len(m[0])
            symbols = {'%':'%', '#':'#', '&':'&amp;', ' ':' ', ',':'\u2009', 'newblock':' ', 'par':' '}
            if cmd in symbols:
                out.append(symbols[cmd])
                continue
            if cmd=='hyperref':
                end=s.index(']',pos)
                key=s[pos+1:end]
                value,pos=group(s,end+1)
                out.append(f'<a href="#{key}">{self.inline(value)}</a>')
                continue
            arg,pos = group(s,pos)
            if cmd in ('ref','eqref'):
                n=self.num[arg]
                label=f'({n})' if cmd=='eqref' else n
                self.calls[cmd]+=1
                out.append(f'<a class="xref {cmd}" href="#{arg}">{label}</a>')
            elif cmd=='cite':
                refs = [k.strip() for k in arg.split(',')]
                links=[f'<a href="#bib-{k}" class="xref cite">{self.citations[k]}</a>' for k in refs]
                out.append('['+', '.join(links)+']')
            elif cmd in ('emph','textbf','textup','nolinkurl'):
                tag={'emph':'em','textbf':'strong','textup':'strong','nolinkurl':'code'}[cmd]
                out.append(f'<{tag}>{self.inline(arg)}</{tag}>')
            elif cmd in ('href','url','filmsection'):
                if cmd=='url':
                    content=escape(arg)
                else:
                    value,pos=group(s,pos)
                    content=self.inline(value)
                url='index.html?episode='+arg+'#series' if cmd=='filmsection' else arg.replace(r'\#','#')
                if url.startswith(HOME):
                    url='index.html'+url[len(HOME):]
                if not url.startswith(('https://','index.html')):
                    raise ValueError(url)
                out.append(f'<a href="{escape(url)}">{content}</a>')
            elif cmd=='footnote':
                self.footcount+=1
                n=self.footcount
                out.append(f'<sup id="note-ref-{n}"><a class="xref note" href="#note-{n}" role="doc-noteref" aria-label="Footnote {n}">{n}</a></sup>')
                self.notes.append(f'<li id="note-{n}" value="{n}">{self.inline(arg)} <a class="back" href="#note-ref-{n}" aria-label="Return to footnote {n} in the text">↩</a></li>')
            elif cmd=='texorpdfstring':
                _,pos=group(s,pos)
                out.append(self.inline(arg))
            elif cmd=='label':
                out.append(alias([arg]))
            else:
                raise ValueError(f'Unknown command {cmd} in {s[:95]}')
        return ''.join(out)

    def paragraphs(self,s):
        return '\n'.join('<p>'+self.inline(p)+'</p>' for p in re.split(r'\n\s*\n|\\par\b',s) if p.strip())

    def flush_notes(self):
        if not self.notes:
            return ''
        html='<aside class="notes"><h3>Notes</h3><ol>'+''.join(self.notes)+'</ol></aside>'
        self.notes.clear()
        return html

    def heading(self, raw):
        m=HEAD.match(raw)
        title,end=group(raw,m.end()-1)
        ids=LABEL.findall(raw[end:])
        if LABEL.sub('',raw[end:]).strip():
            raise ValueError(raw)
        if m[1]=='paragraph':
            return alias(ids)+'<h5>'+self.inline(title)+'</h5>'
        depth=m[1].count('sub')
        self.counters[depth]+=1
        for i in range(depth+1,3):
            self.counters[i]=0
        if not depth:
            self.results=0
            self.chapter=self.num[ids[0]]
            if self.chapter=='A':
                self.phase='Appendices'
        number=self.chapter+''.join('.'+str(n) for n in self.counters[1:depth+1])
        if ids and self.num[ids[0]]!=number:
            raise ValueError((ids,number,self.num[ids[0]]))
        key=ids[0] if ids else 'section-'+number
        anchors=alias(ids[1:]+(['section-'+number] if ids else []))
        title=self.inline(title)
        level=depth+2
        lead=''
        if not depth:
            lead=self.flush_notes()
            self.sections.append((self.phase,key,number,title))
            if self.phase=='Appendices':
                number='Appendix '+number
        return (lead+f'<h{level} id="{key}">'+anchors+selflink(key,f'<span>{number}</span> {title}')+f'</h{level}>')

    def equation(self,body,aligned=False):
        keys=LABEL.findall(body)
        content=LABEL.sub('',body).replace(r'\notag','').strip()
        if len(keys)>1:
            raise ValueError(body)
        if aligned:
            content=r'\begin{aligned}'+content+r'\end{aligned}'
        ident=tag=''
        if keys:
            key=keys[0]
            ident=f' id="{key}"'
            tag=selflink(key,'('+self.num[key]+')')
        return (f'<div class="equation"{ident}><div class="formula">'
                +self.math(content,True)+'</div>'+tag+'</div>')

    def block(self,kind,s):
        opt=re.match(r'\s*\[([^]]*)\]',s)
        title=''
        if opt:
            title=self.inline(opt[1])
            s=s[opt.end():]
        if kind=='proof':
            self.proofs+=1
            return '<div class="proof"><h5>'+(title or 'Proof')+'</h5>'+self.blocks(s)+'</div>'
        label=LABEL.match(s.strip())
        keys=[label[1]] if label else []
        self.results+=1
        number=f'{self.chapter}.{self.results}'
        key=keys[0] if keys else 'statement-'+number
        if keys and (self.num[key]!=number or len(keys)!=1):
            raise ValueError((number,keys))
        heading=selflink(key,f'{kind.title()} {number}')
        if title:
            heading+=' <span>'+title+'</span>'
        body=s.strip()[label.end():] if label else s
        return f'<section class="statement" id="{key}"><h5>{heading}</h5>'+self.blocks(body)+'</section>'

    def illustration(self, kind, s):
        key,=LABEL.findall(s)
        cap,_=group(s,s.index(r'\caption')+8)
        caption=selflink(key,f'{kind.title()} {self.num[key]}')+'  '+self.inline(cap)
        if kind=='figure':
            self.figcount+=1
            url=f'figures/fig{self.figcount}.svg'
            svg=ElementTree.parse(SITE/url).getroot()
            alt=escape(svg.find('{*}desc').text)
            w,h=[round(float(svg.get(attr))) for attr in ('width','height')]
            content=(f'<a class="plot" href="{url}" title="Open full-size figure">'
                     f'<img src="{url}" width="{w}" height="{h}" alt="{alt}" loading="lazy"></a>')
        else:
            content=self.table(s)
        desc=f'<figcaption>{caption}</figcaption>'
        return f'<figure id="{key}">'+(content+desc if kind=='figure' else desc+content)+'</figure>'

    def table(self, s):
        rows=s.split(r'\toprule',1)[1].split(r'\bottomrule')[0].replace(r'\midrule','')
        out=['<div class="tablewrap"><table>']
        for i,row in enumerate(rows.split(r'\\')):
            row=row.strip()
            if not row:
                continue
            if row.startswith(r'\notationgroup'):
                title,end=group(row,len(r'\notationgroup'))
                out.append('<tr><th class="group" colspan="2">'+self.inline(title)+'</th></tr>')
                row=row[end:]
            cells=row.split('&')
            if not i:
                cols=len(cells)
            if cols!=len(cells):
                raise ValueError(row)
            tag='th' if i==0 else 'td'
            out.append('<tr>'+''.join(f'<{tag}>{self.inline(cell)}</{tag}>' for cell in cells)+'</tr>')
        return ''.join(out)+'</table></div>'

    def blocks(self, s):
        pos=0
        out=[]
        for m in ENV.finditer(s):
            out.append(self.paragraphs(s[pos:m.start()]))
            kind,body=m[1],m[2]
            if kind=='abstract':
                self.sections.append(('Main text','abstract','','Abstract'))
                out.append('<section id="abstract"><h2>Abstract</h2>'+self.paragraphs(body)+'</section>')
            elif kind=='align':
                rows=re.split(r'(?<=\})\s*\\\\',body)
                out.extend(self.equation(row,True) for row in rows)
            elif kind in ('equation','equation*') or m[3] is not None:
                out.append(self.equation(body or m[3]))
            elif kind in ('figure','table'):
                out.append(self.illustration(kind,body))
            elif kind=='tabularx':
                out.append(self.table(body))
                out.append('<a class="more" href="guide.html">Full notation guide · 182 entries ↗</a>')
            elif kind=='enumerate':
                out.append('<ol class="roman">'+''.join('<li>'+self.blocks(x)+'</li>' for x in body.split(r'\item')[1:])+'</ol>')
            elif kind:
                out.append(self.block(kind,body))
            elif m[0].startswith(r'\bibliography'):
                self.sections.append(('Appendices','references','','References'))
                out.append('<h2 id="references">References</h2><ol class="bibliography">')
                for key,citation in self.bib.items():
                    out.append(f'<li id="bib-{key}">'+self.inline(citation)+'</li>')
                out.append('</ol>')
            elif m[0]==r'\supplementstart':
                self.phase='Supplement'
                self.sections.append((self.phase,'sup:start','','Overview'))
                out.append('<h2 id="sup:start">Supplementary material</h2><p class="subtitle">Additional bounds, verification and numerical examples</p>')
            else:
                out.append(self.heading(m[0]))
            pos=m.end()
        return '\n'.join(out+[self.paragraphs(s[pos:])])

    def notation(self):
        intro=source('notation').splitlines()[1].split('The page numbers below')[0]
        out=['<p>'+self.inline(intro)+'</p>',
             '<div id="lookup" hidden><label for="search">Find a symbol or meaning</label>'
             '<input type="search" id="search" placeholder="e.g. turnover, δ, Gamma" autocomplete="off">'
             '<output for="search" aria-live="polite"></output></div>']
        count=0
        for f,part in zip(('main','be','fgh'),('Main text','Bounds and proofs','Constructions and extensions')):
            for line in source('notation_'+f).splitlines():
                if not line.strip():
                    continue
                cmd=re.match(r'\\symbol(group|row)',line)
                left,i=group(line,cmd.end())
                right,end=group(line,i)
                assert not line[end:].strip()
                if cmd[1]=='group':
                    if self.sections:
                        out.append('</dl></section>')
                    title=left.split(r'\quad')[-1].strip()
                    key='sym:'+right
                    num=str(len(self.sections)+1)
                    self.sections.append((part,key,num,text(title)))
                    out.append(f'<section class="symbolset" id="{key}"><h2>'+selflink(key,f'<span>{num}</span> '+text(title))+'</h2>')
                    if r'\quad' in left:
                        context=text(left.split(r'\quad')[0])
                        match=re.search(r'(?:Section )?([A-GS]?\d*\.?\d+|[A-G])',context)
                        out.append(f'<a href="paper.html#section-{match[1]}" class="more">{context} ↗</a>')
                    out.append('<dl>')
                else:
                    count+=1
                    out.append('<div><dt>'+self.math(left)+'</dt><dd>'+self.inline(right)+'</dd></div>')
        assert count==182 and len(self.sections)==25
        return '\n'.join(out+['</dl></section>'])

    def contents(self):
        result=[]
        last=None
        for part,key,num,title in self.sections:
            if part!=last:
                result.append(f'<p>{part}</p>')
                last=part
            result.append(f'<a href="#{key}"><span>{num}</span>{title}</a>')
        return '\n'.join(result)

    def build(self):
        if self.guide:
            body=self.notation()
        else:
            body=self.blocks(manuscript())+self.flush_notes()
            ids=re.findall(r' id="([^"]+)"',body)
            if set(self.num)-set(ids):
                raise ValueError(sorted(set(self.num)-set(ids)))
            assert len(ids)==len(set(ids))
            assert self.footcount==9 and self.figcount==8 and self.proofs==61
            assert self.calls=={'ref':219,'eqref':147},self.calls
        print('Article' if not self.guide else 'Guide',len(self.maths),'distinct expressions',flush=True)
        r=subprocess.run(['node',str(SITE/'render_math.cjs')],input=json.dumps(list(self.maths)),
                         encoding='utf8',stdout=subprocess.PIPE,check=True)
        maths=json.loads(r.stdout)
        html=layout(self.guide,self.contents(),body)
        return re.sub(r'@@M(\d+)@@',lambda m:maths[int(m[1])],html)


def build_reader(dist):
    for file in READER_FILES:
        target=dist/file
        target.parent.mkdir(parents=True,exist_ok=True)
        if file in ('paper.html','guide.html'):
            reader=Reader(file=='guide.html')
            flow=reader.build()
            (dist/(target.stem+'-flow.html')).write_text(flow,encoding='utf8',newline='\n')
            fonts,body=pages(target.stem)
            html=layout(reader.guide,reader.contents(),body,fonts)
            target.write_text(html,encoding='utf8',newline='\n')
        elif file.endswith('-flow.html'):
            continue
        elif file=='katex/katex.min.css':
            css=(KATEX/'katex.min.css').read_text(encoding='utf8')
            css=re.sub(r',url\(fonts/[^)]*\) format\("(?:woff|truetype)"\)','',css)
            assert len(re.findall('url\\(',css))==len(FONT_NAMES)
            target.write_text(css,encoding='utf8',newline='\n')
        else:
            shutil.copyfile((KATEX.parent if file.startswith('katex/') else SITE)/file,target)
    return READER_FILES


def layout(guide,contents,body,fonts=''):
    slug='guide' if guide else 'paper'
    name='Guide to notation' if guide else TITLE
    heading=name if guide else 'When Can Markets Crash <em>Without News?</em>'
    sibling='paper.html' if guide else 'guide-flow.html'
    other='Paper' if guide else 'Notation'
    kicker='Companion guide' if guide else 'Research article'
    meta='' if guide else f"""<meta name="citation_title" content="{TITLE}">
<meta name="citation_author" content="Siyuan Ye">
<meta name="citation_publication_date" content="2026/12/16">
<meta name="citation_fulltext_html_url" content="{HOME}paper.html">
<meta name="citation_pdf_url" content="{HOME}paper.pdf">"""
    count=10 if guide else 70
    mode='print' if fonts else 'flow'
    switch=(f'<a id="switch" href="{slug}-flow.html">{"Search" if guide else "Reflow"}</a>' if fonts
            else f'<a id="switch" href="{slug}.html">Pages</a>')
    actions=(f'<div class="page-tools" aria-label="Page controls">'
             f'<label>Page <input type="number" min="1" max="{count}" value="1" id="jump"></label>'
             f'<span> / {count}</span><button id="smaller" aria-label="Zoom out">−</button>'
             '<button id="fit" title="Fit page width">100%</button>'
             '<button id="larger" aria-label="Zoom in">+</button></div>' if fonts else '')
    title=(f'<h1 class="sr">{name}</h1>' if fonts else
           f'<div class="title"><div class="kicker">{kicker} <span></span> <time datetime="2026-12-16">16 December 2026</time></div>'
           f'<h1>{heading}</h1><div class="author">Siyuan Ye <span>Independent Researcher</span></div></div>')
    style='<style>'+fonts+'</style>' if fonts else '<link rel="stylesheet" href="katex/katex.min.css">'
    hints=json.dumps(json.loads((SITE/'symbols.json').read_text('utf8')),ensure_ascii=False,separators=(',',':'))
    positions=json.loads((SITE/'layout-links.json').read_text('utf8'))[slug]['anchors']
    page_numbers={key:pos[0] for key,pos in positions.items()}
    return f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{name} · Siyuan Ye</title>
<meta name="author" content="Siyuan Ye">
{meta}
<link rel="canonical" href="{HOME}{slug}.html">
<link rel="icon" href="mark.svg">
{style}
<link rel="stylesheet" href="reader.css">
<script defer src="reader.js"></script>
<script id="glossary" type="application/json">{hints}</script>
<script id="pagination" type="application/json">{json.dumps(page_numbers)}</script>
<script defer src="symbols.js"></script>
</head>
<body id="top" class="{slug} {mode}">
<a href="#main" class="skip">Skip to text</a>
<header><div class="bar">
<a class="identity" href="index.html"><img src="mark.svg" width="32" height="32" alt=""><span>Market reachability</span></a>
<button id="return" hidden type="button" aria-label="Return to text" title="Return to text">↩<span> Return to text</span></button>
{actions}
<nav aria-label="Reading tools">
<a href="#toc" id="menu">Contents</a>
{switch}
<a href="{sibling}">{other}</a>
<button id="theme" type="button" aria-label="Use dark theme" title="Use dark theme" hidden>
<svg width="19" height="19" viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="12" r="9" fill="none" stroke="currentColor" stroke-width="1.6"/><path d="M12 3a9 9 0 0 0 0 18Z" fill="currentColor"/></svg></button>
<a href="{slug}.pdf" class="download" download><span>Download </span>PDF ↓</a></nav></div>
<div id="progress" aria-hidden="true"></div></header>
<div class="spread">
<nav id="toc" aria-label="Table of contents">
<div class="navtitle">Contents <a class="close" href="#main" aria-label="Close contents">×</a></div>
<small class="hint">Hover over a symbol or tap it to see its meaning.</small>
{contents}
<p>Resources</p>
<a href="{sibling}"><span>↗</span>{'Read the paper' if guide else 'Notation guide'}</a>
<a href="index.html#episodes"><span>↗</span>Chapter films</a>
<a href="index.html#experiments"><span>↗</span>Experiments</a>
<a href="index.html#cite"><span>↗</span>Cite this paper</a>
</nav>
<main id="main"><article>
{title}
{body}
</article>
<footer><a href="index.html">← Research homepage</a><a href="#top">Back to top ↑</a></footer>
</main></div>
</body></html>"""
