"""Inspect any requested seconds on a sheet of source frames."""
from PIL import Image
from scenes import *

if __name__=='__main__':
    name=sys.argv[1]
    assert name.isalnum()
    times=list(map(float,sys.argv[2:]))
    assert times and all(0<=t<180 for t in times)
    sheet=Image.new("RGB",(1440,270*math.ceil(len(times)/3)))
    c=Stage()
    for j,t in enumerate(times):
        draw(c,min(4319,round(t*24)),validate=True)
        assert not c.overflow
        sheet.paste(c.image().resize((480,270),Image.Resampling.LANCZOS),(j%3*480,j//3*270))
    sheet.save(BUILD/(name+'.jpg'),quality=95,subsampling=0)
    print('PASS',name,len(times),'frames')
