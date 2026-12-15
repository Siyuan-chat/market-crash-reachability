"""Convert the final typesetting into selectable web text, vector rules and live links.

Run once before site/build.py. No PDF viewer, plug-in or raster page is used.
Latin Modern subsets keep the manuscript's outlines. Glyph positions are explicit
so that browser line breaking cannot displace equations, captions or footnotes.
"""
from collections import defaultdict
from base64 import b64encode
from html import escape
from io import BytesIO
from pathlib import Path
from xml.etree import ElementTree as ET
import hashlib
import json
import re

import pymupdf
from fontTools.fontBuilder import FontBuilder
from fontTools.pens.t2CharStringPen import T2CharStringPen
from fontTools.pens.transformPen import TransformPen
from fontTools.svgLib.path import parse_path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
OUT = ROOT / 'build' / 'typesetting'
LIGATURES = dict(zip(('ff','fi','fl','ffi','ffl'), 'ﬀﬁﬂﬃﬄ'))
NS = '{http://www.w3.org/1999/xlink}'
COPYRIGHT = ('Document subsets of Latin Modern. Copyright 2003–2009 B. Jackowski and J. M. Nowacki '
             '(on behalf of TeX Users Groups). GUST Font License. https://tug.org/fonts/licenses/GUST-FONT-LICENSE.txt')
UPM = 1000


def fmt(x):
    return ('%.4f' % x).rstrip('0').rstrip('.') if x else '0'


def subset(family, outlines):
    """Generate a document-only WOFF for one embedded Latin Modern face."""
    fb = FontBuilder(UPM, isTTF=False)
    codes = {ord(c): 'u%04X' % ord(c) for c in outlines}
    codes[32] = 'space'
    glyphs = ['.notdef'] + list(codes.values())
    fb.setupGlyphOrder(glyphs)
    fb.setupCharacterMap(codes)
    charstrings = {}
    metrics = {}
    for c, name in [('', '.notdef'), (' ', 'space')]+[(c, codes[ord(c)]) for c in outlines]:
        d, width = outlines.get(c, ('', 300))
        pen = T2CharStringPen(width, None)
        if d:
            parse_path(d, TransformPen(pen, (UPM,0,0,UPM,0,0)))
        charstrings[name] = pen.getCharString()
        metrics[name] = (width, 0)
    fb.setupHorizontalMetrics(metrics)
    fb.setupHorizontalHeader(ascent=850, descent=-250)
    fb.setupNameTable({'familyName':family,'styleName':'Regular','fullName':family,
                       'psName':family,'copyright':COPYRIGHT,'licenseDescription':'GUST Font License',
                       'licenseInfoURL':'https://tug.org/fonts/licenses/GUST-FONT-LICENSE.txt'})
    fb.setupOS2(sTypoAscender=850,sTypoDescender=-250,usWinAscent=950,usWinDescent=300)
    fb.setupPost()
    fb.setupCFF(family, {'FullName':family, 'FamilyName':family,'Weight':'Regular',
                         'Notice': COPYRIGHT.replace('–','-')}, charstrings, {})
    fb.font.flavor='woff'
    fb.font.recalcTimestamp=False
    fb.font['head'].created=fb.font['head'].modified=3870000000
    dest=BytesIO()
    fb.save(dest)
    return b64encode(dest.getvalue()).decode()


def tokens(page):
    """Join split Unicode components of one TeX ligature back to its glyph."""
    out=[]
    for span in page.get_texttrace():
        for i,(u, gid, (x,y), rect) in enumerate(span['chars']):
            if gid<0:
                out[-1][0]+=chr(u)
            else:
                # Text headings such as Abstract also start with a bold A.
                # The bold ledger vector is a separate math run.
                isolated = len(span['chars']) == 1
                differential = (u == ord('d') and i == len(span['chars'])-1
                                and (not i or not chr(span['chars'][i-1][0]).isalpha()))
                out.append([chr(u),span['font'],x,y,rect[2]-rect[0],isolated,differential])
    return iter(out)


def style(face, char, isolated, differential):
    if face.startswith('LMMathItalic') and (char.isalpha() or char == '∂'):
        return 'i'
    if differential and face.startswith('LMRoman') and 'Regular' in face:
        return 'diff'
    if face.startswith('LMMathSymbols') and char.isalpha():
        return 'cal'
    if face.startswith('LMSans') and char in 'CL':
        return 'sf'
    if face.startswith('EUFM') and char=='D':
        return 'fr'
    if face.startswith('MSBM') and char=='R':
        return 'bb'
    if char in 'ΦΨΓΘΛ∆Δ':
        return 'gr'
    if isolated and 'Bold' in face and char in 'XA':
        return 'bf'
    return ''


class Pages:
    def __init__(self):
        self.fonts={}
        self.faces=defaultdict(dict)
        self.paths={}
        self.nchars=0

    def convert(self, page):
        stream=page.get_svg_image(text_as_path=True)
        svg=ET.fromstring(stream)
        glyphs={e.get('id'):e.get('d') for e in svg.findall('.//{*}path') if e.get('id')}
        trace=tokens(page)
        index=page.number+1
        stream=re.sub(r'<path id="font_[^"]+" [^>]+/>','',stream)
        stream=re.sub(r'\n+','\n',stream)
        stream=stream[stream.index('>')+1:stream.rindex('</svg>')]
        stream=re.sub(r'clip_(\d+)',rf'clip{index}_\1',stream)
        stream=stream.replace('<defs>\n</defs>','')
        pieces=[]
        run=[]
        last=None

        def flush():
            if not run:
                return
            x,y,a,size,_,_,font,color,code=run[0]
            chars=[]
            xs=[]
            end=x
            for px,_,_,_,letter,width,*_ in run:
                if px-end > .16*a:
                    chars.append(' ')
                    xs.append(fmt((end-x)*100/a))
                chars.append(letter)
                xs.append(fmt((px-x)*100/a))
                end=px+width
            content=escape(''.join(chars),quote=False)
            transform=f'translate({fmt(x)} {fmt(y)}) scale({a/100:.7f} {size/100:.7f})'
            hint=f' data-var="{code}"' if code else ''
            pieces.append(f'<text class="{font}" transform="{transform}" x="{" ".join(xs)}"{color}{hint}>{content}</text>')
            run.clear()

        end=0
        for m in re.finditer(r'<use [^>]+/>',stream):
            between=stream[end:m.start()].strip()
            if between:
                flush()
                pieces.append(between)
            end=m.end()
            attrs=dict(re.findall(r'([\w:-]+)="([^"]*)"',m[0]))
            name=attrs['xlink:href'][1:]
            d=glyphs[name]
            ch,face,x,y,width,isolated,differential=next(trace)
            self.nchars+=1
            raw=ch
            ch=LIGATURES.get(ch,re.sub(r'[\ufe00-\ufe0f]','',ch))
            if len(ch)!=1:
                raise ValueError(raw)
            a,b,c,dy,tx,ty=map(float,attrs['transform'][7:-1].split(','))
            assert abs(tx-x)<.025 and abs(ty-y)<.025
            color=f' fill="{attrs["fill"]}"' if 'fill' in attrs else ''
            hint=style(face,ch,isolated,differential)
            # Keep custom extensible delimiters and figure lettering as their original vector paths.
            vector=(b!=0 or c!=0 or not face.startswith('LM') or face.startswith('LMMathExtension')
                    or ch in '̸⃓' or (ch in self.faces[face] and self.faces[face][ch][0]!=d))
            if vector:
                flush()
                path=self.paths.setdefault(d,'shape'+str(len(self.paths)))
                symbol=f' data-var="{hint}" data-letter="{escape(ch)}"' if hint else ''
                pieces.append(f'<use xlink:href="#{path}" transform="{attrs["transform"]}"{color}{symbol}/>')
                continue
            self.faces[face].setdefault(ch,(d,max(1,round(UPM*width/a))))
            font=self.fonts.setdefault(face,'lm'+str(len(self.fonts)))
            key=(ty,a,dy,font,color)
            if run and (key!=last or hint or run[-1][-1] or tx<run[-1][0] or tx-run[-1][0]>a*1.8):
                flush()
            run.append((tx,ty,a,-dy,ch,width,font,color,hint))
            last=key
        flush()
        assert next(trace,None) is None
        pieces.append(stream[end:].strip())
        picture=''.join(pieces)
        assert 'xlink:href="#font_' not in picture
        return picture

    def resources(self):
        css=['/* '+COPYRIGHT+' */']
        for face,font in self.fonts.items():
            content=subset('ReachabilityPrint'+font,self.faces[face])
            css.append(f'@font-face{{font-family:{font};src:url(data:font/woff;base64,{content}) format("woff")}}')
            css.append(f'.sheet .{font}{{font-family:{font}}}')
        paths=''.join(f'<path id="{k}" d="{d}"/>' for d,k in self.paths.items())
        return '\n'.join(css),paths


def main():
    OUT.mkdir(exist_ok=True,parents=True)
    for slug,number in [('paper',70),('guide',10)]:
        pdf=ROOT/'paper'/(slug+'.pdf')
        pages=Pages()
        with pymupdf.open(pdf) as doc:
            assert len(doc)==number
            content=[pages.convert(page) for page in doc]
        css,paths=pages.resources()
        data=dict(sha256=hashlib.sha256(pdf.read_bytes()).hexdigest(),pages=content,css=css,paths=paths)
        (OUT/(slug+'.json')).write_text(json.dumps(data,ensure_ascii=False),encoding='utf8')
        print(slug,len(content),pages.nchars,'glyphs,',len(pages.fonts),'faces,',len(pages.paths),'outlines')


if __name__=='__main__':
    main()
