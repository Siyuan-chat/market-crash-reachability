"""Compile the TeX plates locally, then sample their ink for the Cairo renderer."""
import argparse, hashlib, json, os, re, subprocess
from pathlib import Path
import pypdfium2 as pdf
from PIL import Image,ImageOps

ROOT=Path(__file__).resolve().parent
FOLDER=ROOT/"build"/"latex"
SCALE=12   # pixels per PDF point before reduction to video resolution

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def build(use_saved=False):
    FOLDER.mkdir(exist_ok=True,parents=True)
    tex=ROOT/"Equations.tex"
    vector=ROOT/"Equations.pdf"
    names=re.findall(r"^\\frameeq\{([A-Za-z]+)\}",tex.read_text(encoding="ascii"),flags=re.M)
    assert len(names)==len(set(names)) and names
    args=["pdflatex","-no-shell-escape","-interaction=nonstopmode","-halt-on-error",
          "-output-directory=build/latex",tex.name]
    if not use_saved:
        with (FOLDER/"pdflatex.stdout").open("wb") as out:
            subprocess.run(args,cwd=ROOT,stdout=out,stderr=subprocess.STDOUT,check=True)
        log=(FOLDER/"Equations.log").read_text(encoding="utf8",errors="replace")
        if re.search("Missing character|Warning:|Overfull|Undefined control",log):
            raise ValueError("Check build/latex/Equations.log before accepting the PDF")
        (FOLDER/"Equations.pdf").replace(vector)
        engine=log.splitlines()[0].split(" (preloaded")[0]
    else:
        engine="Supplied pdfLaTeX plates"
    report=dict(engine=engine,command=args,pdfium=str(pdf.PDFIUM_INFO),
                pypdfium2=str(pdf.PYPDFIUM_INFO),pillow=Image.__version__,scale=SCALE,
                tex_sha256=sha(tex),pdf_sha256=sha(vector),pages={})
    with pdf.PdfDocument(str(vector)) as doc:
        assert len(doc)==len(names)
        for k,key in enumerate(names):
            page=doc[k]
            bitmap=page.render(scale=SCALE,grayscale=True)
            ink=ImageOps.invert(bitmap.to_pil().convert("L"))
            box=ink.getbbox()
            assert box and min(box[0],box[1],ink.width-box[2],ink.height-box[3])>3,key
            mask=ink.crop(box)
            path=FOLDER/(key+".png")
            mask.save(path)
            report["pages"][key]=dict(page=k+1,width=mask.width,height=mask.height,sha256=sha(path))
            bitmap.close()
            page.close()
    (FOLDER/"plates.json").write_text(json.dumps(report,indent=2)+"\n",encoding="ascii")
    print(len(names),"cropped math plates verified.",report["pdf_sha256"])

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--use-saved",action="store_true",help="Reuse Equations.pdf without a TeX installation")
    build(p.parse_args().use_saved)
