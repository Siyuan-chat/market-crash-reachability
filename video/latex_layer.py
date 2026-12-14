"""Composite real pdfLaTeX glyphs onto the Manim/Cairo camera."""
from pathlib import Path
from functools import lru_cache
import hashlib, json
import cairo
import numpy as np
from PIL import Image
from canvas import WHITE, MUTE

ROOT=Path(__file__).resolve().parent
FOLDER=ROOT/"build"/"latex"

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

@lru_cache(None)
def catalog():
    meta=json.loads((FOLDER/"plates.json").read_text(encoding="ascii"))
    assert sha(ROOT/"Equations.tex")==meta["tex_sha256"]
    assert sha(ROOT/"Equations.pdf")==meta["pdf_sha256"]
    return meta

@lru_cache(None)
def plate(key,em,width,height):
    meta=catalog()
    row=meta["pages"][key]
    path=FOLDER/(key+".png")
    assert sha(path)==row["sha256"],key
    with Image.open(path) as im:
        factor=min(em/(12*meta["scale"]*72/72.27),width/im.width,height/im.height)
        size=tuple(max(1,round(u*factor)) for u in im.size)
        a=np.array(im.resize(size,Image.Resampling.LANCZOS),dtype="uint8")
    stride=cairo.ImageSurface.format_stride_for_width(cairo.FORMAT_A8,size[0])
    pixels=np.zeros((size[1],stride),dtype=np.uint8)
    pixels[:,:size[0]]=a
    surf=cairo.ImageSurface.create_for_data(pixels,cairo.FORMAT_A8,*size,stride)
    return surf,pixels,size,round(factor*(12*meta["scale"]*72/72.27),2)

def eq(c,x,y,key,size=53,col=WHITE,a=1,limit=1620,*,height=124,align="center"):
    # Adjacent chapters may crossfade their graphics, but only one set
    # of formulae can occupy the same space during that transition.
    if c.group_alpha<=.5 or a<.002:return
    a*=(2*c.group_alpha-1)/c.group_alpha
    surf,buf,(w,h),em=plate(key,size,limit,height)
    l=round(x-{"left":0,"right":w,"center":w/2}[align])
    t=round(y-h/2)
    box=(l,t,l+w,t+h)
    if l<2 or t<10 or l+w>1918 or t+h>=913:
        raise ValueError((key,box))
    if a>.002:
        for name,(L,T,R,B) in c.formula_boxes:
            if min(l+w,R)>max(l,L) and min(t+h,B)>max(t,T):
                raise ValueError(("overlapping math",key,name,box,(L,T,R,B)))
        c.formula_boxes.append((key,box))
    if a*c.group_alpha>.95:
        c.plates_used[key]=dict(box=list(box),em=em)
    c.color(col,a)
    c.c.mask_surface(surf,l,t)
    return box

def math_header(c,title,key):
    c.header(title)
    eq(c,1810,106,key,31,MUTE,limit=491,height=68,align="right")
