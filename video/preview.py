"""A short replay of the model with overlapping executions."""
from PIL import Image, ImageSequence
from film import *

def mini(c,n):
    t=float(np.interp(n,[0,32,39,44,79,88,97,100],[0,3.45,3.52,4.1,7.55,8.3,10.2,12.6]))
    c.begin()
    local(c,Beat(2,t))
    if n<40: line="Nine orders. Reverse their timing."
    elif n<90: line="Shaded area measures net purchases. Blue tracks price."
    else: line="Small trades   ·   signed area estimates log loss."
    c.text(960,975,line,47,WHITE,"center",HEAVY)
    assert not c.overflow
    return c.image().resize((832,468),Image.Resampling.LANCZOS)

if __name__=="__main__":
    c=Canvas()
    images=[mini(c,100*k/120) for k in range(121)]
    grid=Image.new("RGB",(832,468*8))
    for row,k in enumerate([0,18,38,49,70,84,102,120]):
        grid.paste(images[k],(0,row*468))
    palette=grid.quantize(colors=192,method=Image.Quantize.MEDIANCUT,dither=Image.Dither.NONE)
    pal=palette.getpalette()
    pal[-3:]=[0,0,0]
    palette.putpalette(pal)
    frames=[im.quantize(palette=palette,dither=Image.Dither.NONE) for im in images]
    frames[0].save(ROOT/"Preview.gif",save_all=True,append_images=frames[1:],loop=0,
                   duration=[70]*120+[1200],disposal=1,optimize=True)
    with Image.open(ROOT/"Preview.gif") as g:
        elapsed=0
        for frame in ImageSequence.Iterator(g):
            elapsed+=frame.info["duration"]
        g.convert("RGB").save(ROOT/"build"/"short"/"preview_end.png")
        assert elapsed==9600 and g.info["loop"]==0
        print(g.n_frames,"frames",elapsed,"ms",(ROOT/"Preview.gif").stat().st_size,"bytes")
