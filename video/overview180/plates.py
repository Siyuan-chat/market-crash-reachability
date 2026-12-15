"""Rasterize genuine pdfLaTeX equations for the shared Cairo mask compositor."""
from pathlib import Path
import hashlib,json,sys,re,subprocess
import pymupdf
from PIL import Image,ImageOps
root=Path(__file__).resolve().parent
dest=root/'build'/'latex'
dest.mkdir(parents=True,exist_ok=True)
tex=root/'Equations.tex'
pdf=tex.with_suffix('.pdf')
keys=re.findall(r'^\\frameeq\{(\w+)\}',tex.read_text('ascii'),re.M)
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
if '--saved' not in sys.argv:
    with (dest/'compile.txt').open('wb') as stream:
        subprocess.run(['pdflatex','-no-shell-escape','-halt-on-error','-interaction=nonstopmode',
                         '-output-directory=build/latex',tex.name],cwd=root,stdout=stream,check=True)
    log=(dest/'Equations.log').read_text('utf8',errors='replace')
    assert not re.search('Missing character|Warning:|Overfull|Undefined control',log)
    (dest/pdf.name).replace(pdf)
info=dict(scale=10,tex_sha256=sha(tex),pdf_sha256=sha(pdf),pages={})
with pymupdf.open(pdf) as doc:
    assert len(doc)==len(set(keys))==len(keys)
    for key,page in zip(keys,doc):
        px=page.get_pixmap(matrix=pymupdf.Matrix(10,10),colorspace=pymupdf.csGRAY)
        a=ImageOps.invert(Image.frombytes('L',(px.width,px.height),px.samples))
        box=a.getbbox()
        assert box and min(box[0],box[1],px.width-box[2],px.height-box[3])>2
        f=dest/(key+'.png')
        a.crop(box).save(f)
        info['pages'][key]=dict(page=page.number+1,sha256=sha(f))
(dest/'plates.json').write_text(json.dumps(info,indent=2),encoding='ascii')
print('PASS',len(keys),'equations')
