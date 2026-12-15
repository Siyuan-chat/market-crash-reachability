"""Assemble the HTML page view and attach named targets and live link regions."""
from collections import defaultdict
from html import escape
import hashlib
import json
from pathlib import Path

SITE = Path(__file__).resolve().parent
ROOT = SITE.parent
HOME = 'https://siyuan-chat.github.io/market-crash-reachability/'
WIDTH, HEIGHT = 595.276, 841.89


def pages(slug):
    locations = json.loads((SITE/'layout-links.json').read_text('utf8'))[slug]
    data = json.loads((ROOT/'build/typesetting'/(slug+'.json')).read_text('utf8'))
    if data['sha256'] != hashlib.sha256((ROOT/'paper'/(slug+'.pdf')).read_bytes()).hexdigest():
        raise ValueError('Rebuild the HTML typesetting for this manuscript.')
    marks = defaultdict(list)
    for key,(page,y) in locations['anchors'].items():
        marks[page].append(f'<span class="target" id="{key}" style="top:{y*100/HEIGHT:.5f}%"></span>')
    for page,x0,y0,x1,y1,url in locations['links']:
        if url.startswith(HOME):
            url='index.html'+url[len(HOME):]
        internal=url.startswith('#')
        label=('Go to '+url[1:] if internal else url)
        if internal:
            dest=locations['anchors'][url[1:]][0]
            label+=' on page '+str(dest)
        style=(f'left:{x0*100/WIDTH:.5f}%;top:{y0*100/HEIGHT:.5f}%;'
               f'width:{(x1-x0)*100/WIDTH:.5f}%;height:{(y1-y0)*100/HEIGHT:.5f}%')
        kind='hotspot xref' if internal else 'hotspot'
        marks[page].append(f'<a class="{kind}" href="{escape(url)}" aria-label="{escape(label)}" style="{style}"></a>')
    parts=[f'<svg width="0" height="0" aria-hidden="true" class="outlines"><defs>{data["paths"]}</defs></svg>']
    for i, picture in enumerate(data['pages'],1):
        parts.append(f'<section id="page-{i}" class="sheet" data-page="{i}" aria-label="Page {i}">'
                     f'<svg viewBox="0 0 {WIDTH} {HEIGHT}" xmlns="http://www.w3.org/2000/svg" '
                     f'xmlns:xlink="http://www.w3.org/1999/xlink" xml:space="preserve">{picture}</svg>'
                     +''.join(marks[i])+'</section>')
    return data['css'], '\n'.join(parts)
