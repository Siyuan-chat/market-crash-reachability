"""Build a strictly enumerated project subtree. No synthesis or remote fetch."""
import hashlib
import json
from html import escape
from pathlib import Path
from urllib.parse import urlsplit
import re
import shutil
import sys

from latex2mathml.converter import convert
from markdown_it import MarkdownIt
from experiments import blocks, CURVE_COUNT
from reading import build_reading
from article import build_reader

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
VIDEO = ROOT / 'video'
DIST = ROOT / 'build/pages'
SERIES = VIDEO / 'series'
FILM = 'When-Can-Markets-Crash-Without-News.mp4'
REPO = 'https://github.com/Siyuan-chat/market-crash-reachability'
sys.path.insert(0, str(SERIES))
from verify_series import validate, references, PAPER, SITE, read, sha

OVERVIEW = VIDEO / 'overview180'
CHAPTERS = [0, 16, 43, 70, 102, 140, 160, 174]

PAPER_NUMBERS = read(HERE/'article-index.json')['numbers']
PAPER_KINDS = {
    'app': 'Appendix', 'cor': 'Corollary', 'def': 'Definition', 'eq': 'Equation',
    'sec': 'Section', 'tab': 'Table', 'thm': 'Theorem',
}

def paper_link(key, title=None):
    number = PAPER_NUMBERS[key]
    if title is None:
        title = f'{PAPER_KINDS[key.split(":")[0]]} {number}'
    return link('paper.html#' + key, title)

def overview(page):
    # The series and the interactive price curves still use the original report.
    report = read(VIDEO/'verification.json')
    hashes = (ROOT/'SHA256SUMS').read_text('utf8').splitlines()
    for doc in ('paper.pdf','guide.pdf','source.zip'):
        assert sha(ROOT/'paper'/doc) + '  paper/' + doc in hashes
    assert sha(ROOT/'paper/paper.tex') == report['repository']['scientific_source_sha256']
    for name in (FILM,'Cover.png','English.srt','timing.json','Narration.md'):
        assert sha(VIDEO/name) == report['assets'][name]['sha256'],name

    release = read(OVERVIEW/'verification.json')
    assert release['status'] == 'PASS'
    assert release['model_report'] == sha(OVERVIEW/'model-checks.json')
    assert read(OVERVIEW/'model-checks.json')['paper_sha256'] == sha(ROOT/'paper/paper.tex')
    for name, evidence in release['files'].items():
        assert sha(OVERVIEW/name) == evidence['sha256'],name
    timing = read(OVERVIEW/'timing.json')
    assert timing['fps'] == 24 and timing['frames'] == release['video']['frames'] == 4800
    assert timing['chapters'] == release['video']['chapters']
    assert [c['start'] for c in timing['chapters']] == CHAPTERS
    assert [int(v) for v in re.findall(r'data-time="(\d+)"',page)] == CHAPTERS
    for c in timing['chapters']:
        m, s = divmod(c['start'], 60)
        assert f'<time>{m:02}:{s:02}</time>{c["title"]}</button>' in page
    assert '#film' in page and page.count('<video ')==1
    captions = (OVERVIEW/'English.srt').read_text('utf8')
    assert captions.count(' --> ') == len(timing['cues']) == release['audio']['cues'] == 54
    vtt = (OVERVIEW/'English.vtt').read_text('utf8')
    assert vtt.rstrip() == 'WEBVTT\n\n'+re.sub(r'(\d\d:\d\d:\d\d),(\d{3})',r'\1.\2',captions).rstrip()
    return report,vtt

def link(url,title):
    return f'<a href="{escape(url)}">{escape(title)}</a>'

def shell(filename,title,content):
    return f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{escape(title)} · Market reachability</title>
<link rel="canonical" href="{SITE}{filename}"><link rel="icon" href="mark.svg">
<link rel="stylesheet" href="screen.css"><link rel="stylesheet" href="reading.css"></head>
<body><a class="skip" href="#main">Skip to content</a>
<header class="wrap"><a class="identity" href="index.html"><img src="mark.svg" width="34" height="34" alt="">Market reachability</a>
<nav><a href="index.html#episodes">Films</a><a href="sources.html">Sources</a><a href="paper.html">Read paper</a></nav></header>
<main id="main" class="wrap"><article><h1>{escape(title)}</h1>{content}</article></main>
<footer class="wrap band"><a href="index.html#episodes">← All films</a><a href="#main">Back to top ↑</a></footer></body></html>"""

def route(e):
    return f'index.html?episode={e}#series'

def cite(r):
    return link(r['url'],r['short'])+('' if r['role']=='Cited in the paper' else ' · '+escape(r['role']))

def source_page(refs, labels):
    # Four connections point to unlabelled prose. Use the relevant section
    # or theorem for reading and keep each exact TeX line available separately.
    by_line = {line: key for key, line in labels.items()}
    unlabelled = {
        'ContSchaanning2017': 'sec:examples', 'SchneiderLillo2019': 'sec:model',
        'Large2007Resiliency': 'sec:finance', 'JPX2026': 'thm:paired-limits',
    }
    source=['<p>Each entry distinguishes a source’s own result from the question pursued in this paper. The film links reflect the editorial order. The TeX links locate the citations in the manuscript and supplement.</p>']
    for k,r in refs.items():
        line = r['connection_line']
        target = by_line.get(line) or unlabelled[k]
        loc=' · '.join(link(PAPER+n,n.replace('#L',' · line ')) for n in r['paper_locations'])
        eps=' · '.join(link(route(e),'EP'+e) for e in r['episode_ids'])
        source.append(f"""<section id="{k}"><h2>{escape(r['short'])}</h2>
<p>{escape(r['role'])} · {eps}</p>
<p>{escape(r['authors'])}. <i>{link(r['url'],r['title'])}.</i> {escape(r['venue'])}.</p>
<p>{escape(r['claim'])}</p><p><b>Connection to the paper</b> · {escape(r['connection'])} {paper_link(target,'Read in the paper')} · {link(PAPER+line,'TeX source')}.</p>
<p>{escape(r['evidence_location'])}</p>""")
        if loc:source.append('<p>Citations in the manuscript and supplement · '+loc+'</p>')
        source.append('</section>')
    return shell('sources.html','Where this paper fits',''.join(source))

FILM_LABELS = (
    "Earlier research", "The central question", "Dollars and shares",
    "Order and signed area", "Why p = 1 matters", "Critical turnover",
    "Two recovery clocks", "Same prices, different distances", "Two lower closes",
)


def episode(el,refs,labels):
    e=el['id']
    url=route(e)
    title=escape(el['title'])
    duration=round(el['duration_seconds'])
    display=f'{duration//60}:{duration%60:02d}'
    text=f'EP{e} · {el["section"]} · {display}'
    def asset(key):
        return 'series/'+el[key]+'?v='+el['file_hashes'][key][:8]
    media,poster,track,srt=map(asset,('mp4','poster','captions','srt'))
    detail='episode-'+e+'.html'
    paper=paper_link(el['paper_label'])
    if e=='00':paper+=paper_link('sec:intro')
    if e=='04':paper+=paper_link('thm:critical')
    if e=='07':paper+=paper_link('tab:distance')
    if e=='08':
        paper+=paper_link('eq:open-coverage-bracket')
        paper+=paper_link('thm:paired-limits')+paper_link('thm:two')
    proof=link(PAPER+labels[el['paper_label']],'LaTeX source')
    download=f'<a download href="{media}">Download MP4</a>'
    transcript=link(detail,'Transcript')
    query='?'+el['experiment_query'] if 'experiment_query' in el else ''
    experiment=query+'#'+el['experiment_anchor']
    explore=link(('index.html' if query else '')+experiment,
                 {'00':'Prior work','03':'Replay B · 2¢ sequential'}.get(e,'Explore'))
    anchor=el['derivation_anchor']
    deriv=link('derivations.html#'+anchor,'Derivation') if anchor.startswith('t') else link('sources.html' if e=='00' else '#robustness','Source guide' if e=='00' else 'Derivation')
    sources=' · '.join(cite(refs[k]) for k in el['source_refs'])
    cites=link('sources.html#'+el['source_refs'][0],'Source notes')
    evidence=paper_link(el['evidence_labels'][0],'Paper evidence')
    extra=link('#limits','Rolling bands') if e=='04' else ''
    directory=f"""<div><a data-episode="{e}" href="{url}" data-video="{media}" data-poster="{poster}"
    data-track="{track}" data-length="{duration}" data-title="{text} · {title}"
    title="{text} · {title}"><em>EP{e}</em>{FILM_LABELS[int(e)]}</a>
<noscript><p>{title}</p><div class="links">{link(media,'Play MP4')}{download}{transcript}{link(track,'Captions')}{paper}{proof}</div></noscript></div>"""
    key=convert(el['key_equation'],display='block')
    assert '<math ' in key and '<merror' not in key
    notes=f"""<aside id="notes-{e}" class="filmnotes" hidden>
<h3>Earlier work</h3><p>{escape(el['earlier_work'])}</p>
<p class="sources">{sources}</p>
<h3>In this paper</h3><p>{escape(el['in_this_paper'])} {evidence}</p>
<div class="links">{transcript}{deriv}{cites}{paper}{proof}{explore}{extra}{download}<a href="{track}" download>VTT</a><a href="{srt}" download>SRT</a></div></aside>"""
    article=[f'<p class="eyebrow">{text}</p><div class="links">{link(url,"Play episode")}{paper}{proof}{download}{link(track,"Captions")}{link("index.html"+experiment,"Explore")}</div>']
    timing=read(SERIES/el['timing'])
    for j,shot in enumerate(el['shots']):
        sec=timing['starts'][j]/24
        speech=' '.join(c['text'] for c in timing['cues'] if c['scene']==j)
        articles=' · '.join(cite(refs[k])+' · '+link('sources.html#'+k,'Source note') for k in shot['source_refs'])
        label=f'{int(sec)//60:02}:{int(sec)%60:02}'
        article.append(f"""<h2 id="scene-{j+1}"><a class="cue" href="index.html?episode={e}&amp;at={sec:.3f}#series">{label}</a>{escape(shot['heading'])}</h2>
<p>{escape(speech)}</p>""")
        if articles:article.append('<p>'+articles+'</p>')
    article.append('<h2>In this paper</h2><p>'+escape(el['in_this_paper'])+'</p>')
    for k in el['evidence_labels']:
        source=link(PAPER+labels[k],labels[k].replace('#L',' · line '))
        article.append(f'<p>{paper_link(k)} · {source}</p>')
    keybox=f'<div class="film-key" id="key-{e}" hidden>{key}<p>{escape(el["key_result"])}</p></div>'
    return directory,notes,keybox,shell(detail,el['title'],''.join(article))

def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    page=(HERE/'index.html').read_text('utf8')
    report,vtt=overview(page)
    eps=validate()
    refs,labels=references()
    md=(ROOT/'README.md').read_text('utf8')
    bib=md.split('~~~bibtex\n')[1].split('\n~~~')[0]
    assert 'Ye2026MarketCrash' in bib and 'main/paper/paper.pdf' in bib
    prior=md.split('## Where this paper fits\n')[1].split('[Explore the sources')[0].strip()
    for k in eps[0]['source_refs']:
        r=refs[k]
        assert f"[{r['short'].replace('&','and')}]({r['url']})" in prior
    pages={'sources.html':source_page(refs,labels),'english.vtt':vtt,'paper.bib':bib+'\n'}
    raw=[OVERVIEW/FILM,OVERVIEW/'Cover.png',ROOT/'paper/paper.pdf',ROOT/'paper/guide.pdf',ROOT/'paper/source.zip',
         *(HERE/p for p in ['app.js','screen.css','mark.svg','experiments.css','experiments.js','share.png'])]
    files={p.name:p for p in raw}
    files.update({name+'.txt':VIDEO/name for name in ('threshold.py','contrast.py')})
    directory=[]
    notes=[]
    keys=[]
    for ep in eps:
        e=ep['id']
        card,info,keybox,pages['episode-'+e+'.html']=episode(ep,refs,labels)
        directory.append(card)
        notes.append(info)
        keys.append(keybox)
        for k in ('mp4','poster','captions','srt'):
            files['series/'+ep[k]]=SERIES/ep[k]
    def expand(m):
        k,v=m.groups()
        if k=='math':return '<div class="display">'+convert(v,display='block')+'</div>'
        if k.isdigit():
            assert any(ep['id']==k for ep in eps)
            return link(route(k),v)
        assert k in labels,k
        return paper_link(k,v)
    page=re.sub(r'\[\[([^|]+)\|(.+?)\]\]',expand,page)
    captions={'english.vtt':vtt,**{k:p.read_text('utf8') for k,p in files.items() if k.endswith('.vtt')}}
    offline=json.dumps(captions,ensure_ascii=False).replace('<',r'\u003c')
    patches=dict(revision=sha(OVERVIEW/FILM)[:8],keys='\n'.join(keys),offline=offline,**blocks(report),repo=REPO,bib=escape(bib),prior=MarkdownIt().render(prior),
                 directory='\n'.join(directory),notes='\n'.join(notes))
    for k,v in patches.items():
        assert '{{'+k+'}}' in page,k
        page=page.replace('{{'+k+'}}',v)
    assert '{{' not in page and '[[math|' not in page
    pages['index.html']=page
    DIST.mkdir(exist_ok=True,parents=True)
    for name,p in files.items():
        target=DIST/name
        assert p.is_file() and not p.is_symlink() and target.resolve().is_relative_to(DIST.resolve())
        target.parent.mkdir(parents=True,exist_ok=True)
        if not target.exists() or sha(target)!=sha(p):shutil.copyfile(p,target)
        assert sha(target)==sha(p)
    for name,data in pages.items():
        (DIST/name).write_text(data,encoding='utf8',newline='\n')
    build_reading(ROOT,DIST)
    expected=set(files)|set(pages)|{'transcript.html','derivations.html','reading.css'}|build_reader(DIST)
    actual={p.relative_to(DIST).as_posix() for p in DIST.rglob('*') if not p.is_dir()}
    assert expected==actual,(expected-actual,actual-expected)
    for name in ('transcript.html','derivations.html'):
        text=(DIST/name).read_text('utf8')
        assert [int(t) for t in re.findall(r'href="(?:\./|index.html)\?t=(\d+)(?:&amp;cut=200)?#film"',text)]==CHAPTERS,name
        if name=='derivations.html':assert '<math ' in text and '<merror' not in text
    documents={name:(DIST/name).read_text('utf8') for name in expected if name.endswith('.html')}
    targets={name:set(re.findall(r'\bid="([^"]+)"',doc)) for name,doc in documents.items()}
    for name,html in documents.items():
        for url in re.findall(r'(?:href|poster|src)="([^"]+)"',html):
            loc=urlsplit(url)
            if loc.scheme:
                assert loc.scheme=='https'
                if url.startswith(REPO+'/blob/main/'):assert (ROOT/loc.path.split('/blob/main/')[1]).is_file(),url
                continue
            path=loc.path or name
            assert path in expected,(name,url)
            if loc.fragment and path.endswith('.html'):
                assert loc.fragment in targets[path],(name,url)
    print(f'PASS {len(expected)} files, {CURVE_COUNT} model price paths, {len(CHAPTERS)} overview chapters, '
          f'{len(eps)} episodes, {len(refs)} sources, {2*len(CHAPTERS)} reading links, captions and checksums')

if __name__=='__main__':
    main()
