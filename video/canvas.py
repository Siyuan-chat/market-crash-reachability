"""Manim CE vector camera, with a direct Cairo pass for type and data labels.

All positions are in a 1920 by 1080 frame. Cairo surfaces are native BGRA on
little-endian hosts. Export those bytes directly to the encoder.
"""
import math, functools
from contextlib import contextmanager
from pathlib import Path
import cairo
from manim import Camera, VMobject, Line, Dot, MoveAlongPath, linear, smooth, config
import numpy as np
from PIL import Image

ROOT=Path(__file__).resolve().parent
W,H=1920,1080
BG="#000000"
WHITE="#F6F8F9"
CYAN="#58E2CB"
GOLD="#FFB765"
PINK="#FF859A"
BLUE="#84B9FF"
VIOLET="#C1A4FF"
MUTE="#AEB6BF"
LIGHT="#DDE3EA"
GRID="#34383C"
INK=BG
COL=[BLUE,CYAN,GOLD]
PI=math.pi
SANS="Segoe UI"
HEAVY="Segoe UI Semibold"
MONO=SANS
ease=lambda u: float(smooth(max(0.,min(1.,u))))
clamp=lambda u:max(0.,min(1.,u))
lerp=lambda x,y,u:x+(y-x)*u

@functools.lru_cache(None)
def rgb(c):
    return tuple(int(c[i:i+2],16)/255 for i in (1,3,5))

class Canvas:
    def __init__(self):
        config.background_color=BG
        self.cam=Camera(pixel_width=W,pixel_height=H,frame_width=W,frame_height=H)
        self.c=c=self.cam.get_cairo_context(self.cam.pixel_array)
        c.identity_matrix()
        c.set_line_cap(cairo.LINE_CAP_ROUND)
        c.set_line_join(cairo.LINE_JOIN_ROUND)
        c.set_antialias(cairo.ANTIALIAS_BEST)
        self.color(BG)
        c.paint()
        self.bg=self.cam.pixel_array.copy()
        self.fonts=set()
        self.curves={}
        self.routes={}
        self.overflow=set()
        self.plates_used={}
        self.group_alpha=1.0

    def begin(self):
        self.formula_boxes=[]
        self.c.get_target().flush()
        self.cam.pixel_array[:]=self.bg
        self.c.get_target().mark_dirty()

    def frame(self):
        self.c.get_target().flush()
        return self.cam.pixel_array

    def image(self):
        return Image.frombytes("RGB",(W,H),self.frame(),"raw","BGRX")

    def color(self,col,a=1):
        self.c.set_source_rgba(*rgb(col),clamp(a))

    @contextmanager
    def clip(self,x,y,w,h):
        self.c.save()
        self.c.rectangle(x,y,max(w,0),max(h,0))
        self.c.clip()
        yield
        self.c.restore()

    @contextmanager
    def fade(self,a):
        previous=self.group_alpha
        self.group_alpha=previous*clamp(a)
        try:
            if a>=.99999:
                yield
            else:
                self.c.push_group()
                try:
                    yield
                finally:
                    self.c.pop_group_to_source()
                    self.c.paint_with_alpha(clamp(a))
        finally:
            self.group_alpha=previous

    def rect(self,x,y,w,h,col,a=1):
        self.color(col,a)
        self.c.rectangle(x,y,w,h)
        self.c.fill()

    def line(self,x,y,X,Y,col=GRID,w=2,a=1,dash=()):
        c=self.c
        self.color(col,a)
        c.set_line_width(w)
        if dash: c.set_dash(dash)
        c.move_to(x,y)
        c.line_to(X,Y)
        c.stroke()
        if dash: c.set_dash([])

    def poly(self,ps,col,w=3,a=1,fill=False):
        c=self.c
        it=iter(ps)
        c.move_to(*next(it))
        for pt in it: c.line_to(*pt)
        self.color(col,a)
        if fill:
            c.close_path()
            c.fill()
        else:
            c.set_line_width(w)
            c.stroke()

    def disk(self,x,y,r,col,a=1,outline=0):
        c=self.c
        c.new_path()
        c.arc(x,y,r,0,2*PI)
        self.color(col,a)
        if outline:
            c.set_line_width(outline)
            c.stroke()
        else:
            c.fill()

    def glow(self,x,y,r,col,a=.3):
        g=cairo.RadialGradient(x,y,0,x,y,r)
        for t,b in [(0,1),(.28,.46),(1,0)]:
            g.add_color_stop_rgba(t,*rgb(col),a*b)
        self.c.set_source(g)
        self.c.rectangle(x-r,y-r,2*r,2*r)
        self.c.fill()

    def bead(self,x,y,col,r=7,a=1):
        self.glow(x,y,r*2.8,col,.22*a)
        self.disk(x,y,r+2,BG,a)
        self.disk(x,y,r,col,a)
        self.disk(x,y,r*.36,WHITE,.94*a)

    def text(self,x,y,txt,size=32,col=WHITE,align="left",font=SANS,bold=False,italic=False,a=1,limit=None):
        if not txt or a<.0005: return
        c=self.c
        self.fonts.add(font)
        assert font in {SANS,HEAVY}
        c.select_font_face(font,cairo.FONT_SLANT_ITALIC if italic else cairo.FONT_SLANT_NORMAL,
                           cairo.FONT_WEIGHT_BOLD if bold else cairo.FONT_WEIGHT_NORMAL)
        c.set_font_size(size)
        ext=c.text_extents(txt)
        if limit and ext.width>limit:
            c.set_font_size(size*limit/ext.width)
            ext=c.text_extents(txt)
        u=x-{"left":0,"right":1,"center":.5}[align]*ext.x_advance
        if u+ext.x_bearing<-1 or u+ext.width+ext.x_bearing>1921:
            self.overflow.add((txt[:28],round(u)))
        self.color(col,a)
        c.move_to(u,y+size*.33)
        c.show_text(txt)
        c.new_path()

    def arrow(self,x,y,X,Y,col,w=4,a=1,tip=15):
        t=math.atan2(Y-y,X-x)
        dx,dy=math.cos(t),math.sin(t)
        self.line(x,y,X-.7*tip*dx,Y-.7*tip*dy,col,w,a)
        self.poly([(X,Y),(X-tip*dx+.52*tip*dy,Y-tip*dy-.52*tip*dx),
                   (X-tip*dx-.52*tip*dy,Y-tip*dy+.52*tip*dx)],col,a=a,fill=True)

    def move(self,start,end,frac):
        """A Manim MoveAlongPath evaluated from the transfer clock."""
        key=(tuple(start),tuple(end))
        if key not in self.routes:
            dot=Dot()
            path=Line([*start,0],[*end,0],buff=0)
            self.routes[key]=MoveAlongPath(dot,path,rate_func=linear,suspend_mobject_updating=False)
        move=self.routes[key]
        move.interpolate(clamp(frac))
        return move.mobject.get_center()[:2]

    def trace(self,key,x,y,col,w=4,a=1,reveal=1):
        """Build a sampled Manim path once. Draw any partial path without smoothing data."""
        if reveal<=0 or a<=0: return
        if key not in self.curves:
            vm=VMobject().set_points_as_corners(np.column_stack((x,y,np.zeros(len(x)))))
            self.cam.set_cairo_context_path(self.c,vm)
            self.curves[key]=vm,self.c.copy_path()
            self.c.new_path()
        vm,path=self.curves[key]
        if reveal>=1:
            self.c.append_path(path)
        else:
            segment=VMobject().pointwise_become_partial(vm,0,reveal)
            self.cam.set_cairo_context_path(self.c,segment)
        self.color(col,a)
        self.c.set_line_width(w)
        self.c.stroke()

    def chart(self,rect,xlim,ylim,ticks,xticks=(),base=None):
        x,y,w,h=rect
        px=lambda v:x+w*(v-xlim[0])/(xlim[1]-xlim[0])
        py=lambda v:y+h*(ylim[1]-v)/(ylim[1]-ylim[0])
        for v,label in ticks:
            self.line(x,py(v),x+w,py(v),MUTE if v==base else GRID,2 if v==base else 1.4,.78 if v==base else .68,(8,9) if v==base else ())
            self.text(x-20,py(v),label,27,LIGHT if v==base else MUTE,"right",MONO)
        for v,label in xticks:
            self.line(px(v),y,px(v),y+h,GRID,1.3,.47)
            self.text(px(v),y+h+36,label,26,MUTE,"center",MONO)
        self.line(x,y,x,y+h,GRID,2)
        return px,py

    def header(self,heading,detail="",col=MUTE):
        self.text(105,102,heading,68,WHITE,font=HEAVY,limit=1220)
        self.text(1810,109,detail,30,col,"right",limit=490)

    def caption(self,lines,a=1):
        for j,line in enumerate(lines):
            self.text(960,969+(j-(len(lines)-1)/2)*56,line,44,WHITE,"center",a=a,limit=1730)

    def legend(self,x,y,items,step=175,size=28):
        for j,(title,col) in enumerate(items):
            self.disk(x+step*j,y,6,col)
            self.text(x+step*j+18,y,title,size,col)
