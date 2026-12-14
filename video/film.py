"""Mathematical film. Chapter time is in seconds, paired flow in dollars.

Only rendered labels round. Every price marker comes from model.py or
global_paths.py. The illustration at ten times the original leg size uses
the same exact update as the small example, never its local approximation.
"""
import math, json
import cairo
from functools import lru_cache
import numpy as np
from canvas import *
from script import FPS, timeline, wrap
from model import triangle, distance as residual, Z, DELTA, BP, EDGES
import global_paths

TIMING=timeline()
N=100
B_IDX=1
BIG=10*Z
TRI=[triangle(r,Z,N) for r in (False,True)]
LARGE=[triangle(r,BIG,N) for r in (False,True)]
SMALLER=triangle(False,Z/2,N)
BOUNDS=residual()
HALF=global_paths.halving()
NINE=global_paths.severe()
BAND=global_paths.rolling()
LET="ABC"
ORDER=[("Forward",CYAN),("Reverse",GOLD)]
PALETTE=[CYAN,BLUE,GOLD,PINK,VIOLET,"#7CE8AE","#F68DC9","#B8D8FF","#F4DE84","#8BB1FF"]

def fmt(value,digits=2,signed=False):
    if abs(value)<.5*10**-digits: value=0.
    raw=f"{value:+.{digits}f}" if signed else f"{value:.{digits}f}"
    return raw.replace("-","−")


class Beat:
    def __init__(self,i,t):
        self.i=i
        self.t=t
        self.duration=(TIMING[i]["end"]-TIMING[i]["start"])/FPS
        self.sec=t+TIMING[i]["start"]/FPS
    def ramp(self,start,end,soft=False):
        p=clamp((self.t-start)/(end-start))
        return ease(p) if soft else p
    def on(self,t,w=.48):
        return self.ramp(t,t+w,True)
    def span(self,t,end,w=.48):
        return min(self.on(t,w),1-self.on(end,w))


def node(c,x,y,r,label,col):
    c.disk(x,y,r,BG)
    c.disk(x,y,r,col,1,3.5)
    if label in ("x","y"):eq(c,x,y,"target" if label=="x" else "comp",r*1.18,col)
    else:c.text(x,y-2,label,r*1.12,col,"center",HEAVY)


def send(c,p1,p2,progress,col,weight=4):
    c.arrow(*p1,*p2,col,weight,1,19)
    x,y=c.move(p1,p2,progress)
    c.bead(x,y,col,10)


def first_trade(c,b):
    d=LARGE[0]
    z=d["z"]
    r=math.exp(-z)
    q=-math.expm1(-z)
    kept=q*r
    start,high,last=d["price"][[0,N,2*N],1]
    assert abs(last-(1+kept-q))<1e-14
    t=b.t
    c.header("Price impact and recovery","Fixed fundamentals   ·   20¢ per trade")
    # The same two transfers drive the moving arrows, the balance and the price.
    f=b.ramp(.8,4.68,True)
    g=b.ramp(10.14,14.6,True)
    step=f+g
    j=round(step*N)
    left,right=166,1026
    cx=(left+right)/2
    y=lambda value:671-(value-1)*2090
    px=lambda value:left+value*(right-left)/2
    local_time=flow_curves.timed_leg(z,N)
    def clock(m):return math.acos(1-2*clamp(m))/math.pi
    c.text(left,224,"Price of B over time",38,WHITE,font=HEAVY)
    c.text(right,224,fmt(d["price"][j,1]),52,WHITE,"right",HEAVY,a=(1-b.on(4.6)+b.on(10.1))*(1-b.on(14.6)))
    c.line(left-25,y(1),right+43,y(1),MUTE,2,.85,(9,11))
    c.text(left-26,y(1)-39,"1.00",36,MUTE,"center")
    for side,(frac,col) in enumerate([(f,CYAN),(g,GOLD)]):
        if not frac: continue
        ix=slice(side*N,side*N+N+1)
        xx,yy=px(side+local_time),y(d["price"][ix,1])
        c.trace(("first",side),xx,yy,col,8,1,frac)
    if f==1:
        c.bead(cx,y(high),CYAN,10)
        c.text(cx,y(high)-51,fmt(high),48,CYAN,"center",HEAVY,a=b.on(4.5))
        c.line(cx,y(high)+19,cx,y(1),GRID,1.6,.75,(6,7))
    if 4.8<b.t<10.3:
        hold=getattr(b,"stopped",0)
        a=b.span(4.8,9.86,.4)*(1-hold)
        mid(c,810,425,"Trading paused",40,CYAN,hold)
        eq(c,806,520,"still",35,WHITE,hold,444)
        c.arrow(cx+102,y(high)+37,cx+102,y(1)-42,GOLD,4,a,21)
        c.text(cx+126,y(1.09),"Pull toward 1",33,GOLD,a=a)
        eq(c,cx-32,757,"impact",37,CYAN,a,795)
    c.bead(px(clock(f)+clock(g)),y(d["price"][j,1]),CYAN if g==0 else GOLD,12)
    if g==1:
        c.text(right+2,y(last)+52,fmt(last),48,GOLD,"center",HEAVY,a=b.on(14.56))
        c.line(right+30,y(1),right+30,y(last),GOLD,3,b.on(14.7))
        c.line(right+20,y(last),right+40,y(last),GOLD,3,b.on(14.7))
        c.text(right-47,y(last)+7,fmt((last-1)*100,1,True)+"%",43,GOLD,"right",HEAVY,a=b.on(20.9))
    c.text((left+cx)/2,850,"Buy B",36,CYAN,"center",HEAVY)
    c.text((cx+right)/2,850,"Sell B",36,GOLD,"center",HEAVY,a=b.on(9.7))
    base=1480
    alpha=1-b.on(14.8,.28)
    if alpha:
        with c.fade(alpha):
            for ix,x in enumerate([1210,1480,1750]):
                col=[LIGHT,CYAN,LIGHT][ix]
                node(c,x,329,50,LET[ix],col)
            send(c,(1276,329),(1412,329),f,CYAN)
            if t>=9.9: send(c,(1548,329),(1682,329),g,GOLD)
            c.text(1344,242,"20¢",35,CYAN,"center",HEAVY)
            c.text(1616,242,"20¢",35,GOLD,"center",HEAVY,a=b.on(9.9))
            c.text(base,487,"B’s dollar balance",35,MUTE,"center")
            amount=d["X"][j,1]*100
            c.text(base,570,(fmt(amount,0,True) if amount>.5 else "0")+"¢",74,WHITE,"center",HEAVY)
            if t>=5:
                a=b.on(5)
                c.text(base,692,"Price change",33,LIGHT,"center",a=a)
                c.text(1450,765,"trade impact",42,CYAN,"right",HEAVY,a=a)
                c.text(1480,765,"+",36,LIGHT,"center",a=a)
                c.text(1511,765,"pull toward 1",42,GOLD,font=HEAVY,a=a)
                eq(c,base,838,"gap",39,MUTE,a,660)
    if b.t>=15.1:
        with c.fade(b.on(15.1,.3)):
            c.text(1190,230,"Impact of the purchase",39,LIGHT,font=HEAVY)
            scale=542/q
            remaining=q*math.exp(-z*b.ramp(15.9,19.3,True))
            x0=1192
            end=x0+remaining*scale
            c.text(x0,339,"Initial impact",32,MUTE)
            c.text(1740,339,fmt(q,2,True),39,CYAN,"right",HEAVY)
            c.line(x0,396,x0+q*scale,396,CYAN,20,.38)
            c.text(x0,477,"After the sale",32,MUTE)
            c.text(1740,477,fmt(remaining,2,True),39,CYAN,"right",HEAVY)
            c.line(x0,536,x0+q*scale,536,GRID,20,.8)
            c.line(x0,536,end,536,CYAN,20)
            eq(c,1480,627,"retained",37,MUTE,b.on(17.2)*(1-b.on(20.5)),670)
            a=b.on(20.5)
            if a:
                c.text(x0,625,"Sell impact",32,MUTE,a=a)
                c.text(1740,625,fmt(-q,2,True),39,GOLD,"right",HEAVY,a=a)
                c.line(x0,682,x0+q*scale,682,GOLD,20,a)
                c.line(end,555,end,707,WHITE,2.3,a,(5,8))
                eq(c,1480,798,"terminal",54,WHITE,b.on(22),697)


def strip(c,x,y,w,d,step,col):
    dx=w/9
    for n,(seller,buyer) in enumerate(d["edges"]):
        xx=x+dx*(n+.5)
        frac=np.interp(step,d["t"],d["orders"][:,n])/d["z"]
        a=1 if frac>.015 else .65
        c.text(xx,y,LET[seller]+"→"+LET[buyer],29,col if frac>.015 else MUTE,"center",HEAVY,a=a)
        c.line(xx-dx*.39,y+36,xx+dx*.39,y+36,GRID,2)
        if frac>0:
            c.line(xx-dx*.39,y+36,xx-dx*.39+dx*.78*frac,y+36,col,4)


CACHE=ROOT/"build"/"short"/"3d"

@lru_cache(None)
def tracking():
    return json.loads((CACHE/"render.json").read_text(encoding="utf8"))["tracks"]

@lru_cache(6)
def layer(k):
    return cairo.ImageSurface.create_from_png(str(CACHE/f"{k:04d}.png"))

def columns(c,name,index,x,y,scale=1,a=1):
    track=tracking()[name]
    index=min(track["count"]-1,max(0,int(index)))
    png=layer(track["first"]+index)
    c.c.save()
    c.c.translate(x,y)
    c.c.scale(scale,scale)
    c.c.set_source_surface(png,0,0)
    c.c.get_source().set_filter(cairo.FILTER_BEST)
    c.c.paint_with_alpha(a)
    c.c.restore()
    return track["times"][index]



from latex_layer import eq, math_header
import bounds, paired_cycles, flow_curves

def mid(c,x,y,s,z=36,col=LIGHT,a=1,limit=1510):
    c.text(x,y,s,z,col,"center",HEAVY if z>40 else SANS,a=a,limit=limit)

def stage(b,points):
    return float(np.interp(b.t,*zip(*points)))

def title(c,b,cover=False):
    mid(c,960,184,"When Can Markets",114,WHITE)
    mid(c,960,324,"Crash Without News?",122,CYAN)
    # Ten actual curves on a common time axis. Earlier cuts are compressed
    # in physical time, so use the displacement-based Blender replay clock.
    times=np.array(tracking()["Halving"]["times"])
    f=1 if cover else b.ramp(.03,4.65)
    xx=np.linspace(170,1750,len(times))
    yy=lambda s:814-115*s
    c.line(148,yy(1),1772,yy(1),MUTE,2,.55,(7,10))
    for i,x in enumerate(np.array(HALF["prices"]).T):
        y=yy(np.interp(times,HALF["t"],x))
        col=[CYAN,BLUE,GOLD][i%3]
        c.trace(("poster",i),xx,y,col,4.5,.94,f)
        if f>0:c.bead(170+f*1580,np.interp(170+1580*f,xx,y),col,7)
    if cover:mid(c,960,943,"A bound for N assets    ·    A construction for ten",41,LIGHT)

def paired(c,b):
    # Hold the key terms of the exact price law as the two transfers finish.
    # On the pause, both activity and the computed price stay fixed.
    t=stage(b,[(0,0),(3.9,4.85),(7.6,9.55),(10.77,9.55),(12.43,15.2),
               (13.85,21.1),(14.53,23.1),(16,24)])
    q=Beat(b.i,t)
    q.stopped=b.span(7.62,10.38,.34)
    first_trade(c,q)


def flow_map(c,x,y,r,d,t,col):
    # Coincident C0 transfers. The visible arrow intensity is proportional
    # to instantaneous dollar rate. Each bead follows its own order CDF.
    pts=np.array([[x,y-r],[x+.866*r,y+.5*r],[x-.866*r,y+.5*r]])
    i=round((len(d["t"])-1)*t)
    for seller,buyer in sorted(set(d["edges"])):
        vec=pts[buyer]-pts[seller]
        offset=.31*r*vec/np.linalg.norm(vec)
        a=pts[seller]+offset
        b=pts[buyer]-offset
        w=[j for j,e in enumerate(d["edges"]) if e==(seller,buyer)]
        value=sum(d["rates"][i,w])/d["rates"].max()
        c.arrow(*a,*b,col,2.5+4*value,.28+.69*value,16)
        for j in w:
            f=d["orders"][i,j]/d["z"]
            if .001<f<.999:c.bead(*c.move(a,b,f),col,9,clamp(8*min(f,1-f)))
    for j,p in enumerate(pts):node(c,*p,.234*r,LET[j],col if j==1 else LIGHT)

def ribbons(c,b,d,x,frac,minor):
    # Both graphs use B's activity A as abscissa. Only the actual ledger
    # is filled. The displayed price path is the separately integrated ODE.
    A=d["A"][:,1]
    w=733
    X=d["X"][:,1]
    y=d["y"][:,1]
    xx=x+w*A/A[-1]
    scale=122/d["z"]
    y1,y2=420,688
    c.line(x,y1,x+w,y1,MUTE,2,.8)
    c.line(x,y2,x+w,y2,MUTE,2,.8,(6,7))
    c.text(x-16,y1,"0",29,MUTE,"right")
    c.text(x-16,y2,"1",29,MUTE,"right")
    eq(c,x,y1-125,"ledgerLabel",31,LIGHT,align="left")
    eq(c,x,y2-126,"priceLabel",31,LIGHT,align="left")
    c.text(x+w,y1-125,"Activity   →",26,MUTE,"right")
    now=x+w*frac
    cut=np.flatnonzero(np.diff(np.signbit(X)))+1
    with c.clip(x-4,296,now-x+5,519):
        for ids in np.split(np.arange(len(X)),cut):
            if len(ids)<2:continue
            side=CYAN if X[ids].max()>1e-10 else GOLD
            # Add the interpolated roots at the two sign changes.
            i,j=ids[0],ids[-1]
            def root(k):
                m,n=sorted((k-1,k),key=lambda a:X[a])
                return float(np.interp(0,[X[m],X[n]],[xx[m],xx[n]]))
            l=root(i) if i else xx[0]
            r=root(j+1) if j<len(X)-1 else xx[-1]
            c.poly([(l,y1),*zip(xx[ids],y1-X[ids]*scale),(r,y1)],side,a=.34,fill=True)
            peak=ids[np.argmax(abs(X[ids]))]
            if abs(X[peak])*scale>35:
                mid(c,xx[peak],y1-X[peak]*scale*.46,"+" if X[peak]>0 else "−",33,side)
        c.trace(("curved",x,minor),xx,y1-X*scale,LIGHT,4.1)
        c.trace(("px",x,minor),xx,y2-y*scale,BLUE,5.6)
    c.line(now,y1-97,now,y2+111,MUTE,1.6,.54,(6,9))
    for base,array,col in [(y1,X,WHITE),(y2,y,BLUE)]:
        c.bead(now,base-scale*np.interp(now,xx,array),col,8)

def local(c,b):
    # The preview also calls this scene with a 20-second clock.
    b=Beat(b.i,stage(b,[(0,0),(4.23,3.4),(8.56,3.58),(9.19,4.12),
                        (13.75,7.39),(14.83,8.6),(15.46,9.1),(20,13)]))
    swap=b.on(3.6,.51)
    tiny=b.on(8.61,.48)
    if tiny<1:
        with c.fade(1-tiny):
            c.header("From trade order to price loss","Overlapping orders   ·   model replay")
    if tiny:
        eq(c,960,91,"area",48,WHITE,tiny,1760,height=113)
    for j,(name,col) in enumerate(ORDER):
        d=flow_curves.overlap(bool(j),BIG)
        x=510+900*j
        if swap<1:
            with c.fade(1-swap):
                mid(c,x,217,name+"   ·   20¢ per order",36,col)
                u=b.ramp(.07,3.38)
                flow_map(c,x,480,157,d,u,col)
                strip(c,x-385,631,770,d,9*u,col)
                times=d["t"]/d["t"][-1]
                for i,color in enumerate([MUTE,BLUE,GOLD]):
                    c.line(x-358,763,x+358,763,GRID,1.1) if i==0 else None
                    c.trace(("prices",i,j),x-358+times*716,763-342*d["y"][:,i],color,4.8 if i==1 else 2.8,1,u)
                if u<1:
                    mid(c,x,860,"Model prices   ·   A, B, C",29,MUTE)
                else:
                    k=b.on(3.390,.088)
                    with c.fade(k):
                        c.rect(x-385,680,770,225,BG)
                        mid(c,x,708,"Asset                   Dollars                 Price change",28,MUTE)
                        for i in range(3):
                            y=751+50*i
                            mid(c,x-251,y,LET[i],33,BLUE if i==1 else LIGHT)
                            mid(c,x-24,y,fmt(100*d["X"][-1,i],0)+"¢",34,WHITE)
                            mid(c,x+220,y,fmt(100*d["y"][-1,i],2,True)+"%",33,col)
        if swap:
            for minor,alpha in [(0,1-tiny),(1,tiny)]:
                if alpha<=0:continue
                v=flow_curves.overlap(bool(j),Z if minor else BIG)
                with c.fade(alpha*swap):
                    mid(c,x,209,name+("   ·   overlapping 2¢ orders" if minor else "   ·   20¢ per order"),39,col)
                    ribbons(c,b,v,x-366,b.ramp(3.85,7.32),minor)
                    if not minor:
                        amt=(v["price"][-1,1]-1)*100
                        mid(c,x,842,"Price change    "+fmt(amt,1,True)+"%",35,BLUE,b.on(6.95))
                    else:
                        mid(c,x,842,"Area estimate    "+fmt(v["area"][-1,1]*BP,1,True)+" bp     ·     Log loss    "+fmt(v["bp"][-1,1],1,True)+" bp",32,LIGHT)
    c.line(960,206,960,864,GRID,2)

def share_amounts(z):
    """Integrate dX/P on the two legs of the initial trade in B."""
    return math.log(2*math.exp(z)-1)/2, math.expm1(z)/(2-math.exp(-z))

def holdings(c,b):
    c.header("Equal dollars, different share counts","Asset B   ·   from the benchmark")
    buy,sell=share_amounts(BIG)
    mid(c,501,237,"B’s dollar balance returns to zero",40,LIGHT)
    mid(c,1398,237,"A round trip in shares",42,LIGHT)
    c.line(941,200,941,854,GRID,2)
    for i,(amount,col,name) in enumerate([(buy,CYAN,"Bought"),(sell,GOLD,"Sold")]):
        y=365+161*i
        f=b.ramp(.14+1.05*i,1.08+1.05*i,True)
        c.text(175,y,name+" for "+fmt(BIG*100,0)+"¢",35,col)
        c.text(832,y,fmt(amount,4)+" shares",35,WHITE,"right",HEAVY,a=f)
        c.line(176,y+57,830,y+57,GRID,12)
        c.line(176,y+57,176+654*f*amount/BIG,y+57,col,12)
    eq(c,497,707,"dollarVsShares",43,WHITE,b.on(1.85),786,height=116)
    mid(c,497,822,"Net shares    "+fmt(buy-sell,4,True),42,GOLD,b.on(2.18))
    mid(c,1393,366,"Restore the initial holdings",36,WHITE,b.on(2.7))
    eq(c,1393,480,"roundCost",55,CYAN,b.on(3),795)
    mid(c,1393,585,"Net execution cost is nonnegative.",35,LIGHT,b.on(3.75))
    eq(c,1393,708,"decay",45,GOLD,b.on(4.1),780,height=133)
    mid(c,1393,822,"Dissipation   ·   no external cash flows",31,MUTE,b.on(4.29))

def tent(c,b):
    b=Beat(b.i,stage(b,[(0,0),(2.2,4.1),(5,8),(8.95,13),(13,18),(16,21.65),(17,22)]))
    c.header("From signed area to critical turnover","Proof   ·   unit paired turnover" if b.t<13 else "Proof   ·   small targets")
    switch=b.on(12.78,.39)
    if switch<1:
        with c.fade(1-switch):
            # Half the node activity is b_i. Normalize the axes by b_i.
            d=flow_curves.overlap(False,1/9)
            u=d["A"][:,1]
            v=d["X"][:,1]
            h=u[-1]/2
            px=lambda s:180+399*s/h
            py=lambda s:664-357*s/h
            c.line(162,py(0),997,py(0),MUTE,2)
            c.line(180,py(-h*.42),180,py(h*1.08),MUTE,2)
            mid(c,180,228,"Net purchases",30,MUTE)
            eq(c,888,836,"activity",31,MUTE)
            a=b.ramp(.55,3.75,True)
            e=b.ramp(4.1,7.55,True)
            f=b.on(7.36)
            c.poly([(px(0),py(0)),(px(h),py(h)),(px(2*h),py(0))],CYAN,a=.1*f,fill=True)
            for k,p,col in [(0,a,CYAN),(2,e,GOLD)]:
                i=lerp(k,1,p)
                c.line(px(k*h),py(0),px(i*h),py(p*h),col,4,1,(11,8))
                c.bead(px(i*h),py(p*h),col,9)
            c.line(px(h),py(h),px(h),py(0),MUTE,2,f,(6,8))
            eq(c,px(h),py(h)-54,"halfActivity",42,CYAN,f)
            eq(c,px(2*h),py(0)+53,"totalActivity",39,LIGHT)
            c.trace("tentpath",px(u),py(v),WHITE,5,1,b.ramp(.22,3.43))
            mid(c,1406,230,"Ledger and its upper bound",38,LIGHT)
            eq(c,1406,335,"leftTent",50,CYAN,b.on(.22))
            eq(c,1406,433,"rightTent",50,GOLD,b.on(4))
            eq(c,1406,550,"tentArea",51,WHITE,b.on(6.2),height=112)
            eq(c,1406,670,"meanShare",42,LIGHT,b.on(8),830,height=89)
            mid(c,1406,742,"Best minimum area",30,MUTE,b.on(9.38))
            eq(c,1406,830,"capacity",57,CYAN,b.on(9.6),height=116)
    if not switch:return
    with c.fade(switch):
        u=b.ramp(13.2,17.75)
        v=b.ramp(18.05,20.8)
        px,py=c.chart((175,316,760,402),(1,4),(1,2.08),[(1,"1×"),(1.5,"1.5×"),(2,"2×")],[(1,"1×"),(2,"2×"),(3,"3×"),(4,"4×")])
        mid(c,560,230,"Relative critical turnover",36,WHITE)
        mid(c,560,825,"Relative loss target",31,MUTE)
        for m,col,f in [(2,CYAN,u),(3,GOLD,v),(4,PINK,b.ramp(18.8,21.6))]:
            x=np.linspace(1,4,201)
            c.trace(("law",m),px(x),py(x**(1/m)),col,5,1,f)
            if f:c.bead(px(1+3*f),py((1+3*f)**(1/m)),col,8)
        mid(c,1390,229,"Positive area capacity",37,CYAN)
        eq(c,1390,330,"leading",48,WHITE,limit=794)
        eq(c,1390,445,"critical",53,CYAN,b.on(14.2),height=135)
        mid(c,1390,573,"Two assets   ·   half coverage",35,LIGHT,b.on(17.8))
        eq(c,1390,664,"cubic",44,GOLD,b.on(18.2))
        eq(c,1390,753,"quartic",44,PINK,b.on(18.9))
        mid(c,1390,843,"Small targets   ·   no bands   ·   powers only",28,MUTE)

def aggregate(c,b):
    b=Beat(b.i,stage(b,[(0,0),(4,4.2),(8,10.25),(12,14.38),(16,20)]))
    math_header(c,"Why an aggregate floor exists","powerHeader")
    s=b.on(9.72,.52)
    if s<1:
        with c.fade(1-s):
            eq(c,960,230,"dynamics",63,WHITE)
            eq(c,960,332,"symbols",31,MUTE)
            eq(c,960,432,"chain",55,CYAN,b.on(1.35))
            q=b.on(3.56)
            eq(c,960,554,"potential",57,GOLD,q,height=118)
            if b.t>=4.3:
                eq(c,362,699,"change",60,WHITE,b.on(4.3))
                eq(c,604,715,"cancel",58,CYAN,b.on(4.6),301,height=121)
                eq(c,1173,715,"remains",57,WHITE,b.on(5.24),965,height=121)
                f=b.ramp(6.04,6.68,True)
                c.line(488,743,488+232*f,743-86*f,GOLD,5,f)
                mid(c,604,829,"Paired trades sum to zero",30,CYAN,b.on(6.36))
                mid(c,1173,829,"Recovery",34,GOLD,b.on(7.05))
    if s:
        with c.fade(s):
            # A two-coordinate sign diagram at p=0. The arrows show recovery
            # vectors for equal activity, not price histories or controls.
            ox,oy,r=223,760,438
            eq(c,510,213,"geometry",34,LIGHT)
            c.line(ox,oy,ox+553,oy,MUTE,2)
            c.line(ox,oy,ox,oy-507,MUTE,2)
            xs=np.linspace(0,np.pi/2,145)
            arc=list(zip(ox+r*np.cos(xs),oy-r*np.sin(xs)))
            c.poly([(ox,oy)]+arc,CYAN,a=.115,fill=True)
            c.poly(arc,CYAN,6)
            for h in [0,1]:
                mid(c,ox+h*r,oy+37,str(h),30,MUTE)
            mid(c,ox-34,oy-r,"1",30,MUTE)
            eq(c,ox+542,oy+42,"axisOne",35,LIGHT)
            eq(c,ox-50,oy-494,"axisTwo",35,LIGHT)
            c.line(ox,oy-r,ox+r,oy-r,MUTE,2,.62,(6,9))
            c.line(ox+r,oy,ox+r,oy-r,MUTE,2,.62,(6,9))
            c.bead(ox+r,oy-r,GOLD,8)
            eq(c,ox+r+75,oy-r-26,"benchmark",29,GOLD)
            eq(c,ox+155,oy-146,"disk",46,CYAN)
            theta=b.ramp(10.08,14.29,True)*math.pi*.5
            c.bead(ox+r*math.cos(theta),oy-r*math.sin(theta),WHITE,10)
            for j,ang in enumerate(np.linspace(.13,math.pi/2-.13,7)):
                x,y=math.cos(ang),math.sin(ang)
                f=b.ramp(14.28+.21*j,15.24+.21*j,True)
                if f:
                    c.arrow(ox+r*x,oy-r*y,ox+r*(x+.37*f*(1-x)),oy-r*(y+.37*f*(1-y)),GOLD,4,f,16)
            eq(c,1310,244,"initial",47,WHITE)
            eq(c,1310,357,"boundary",50,CYAN,b.on(10.83),916,height=104)
            eq(c,1310,476,"drift",48,LIGHT,b.on(12.11),910,height=103)
            eq(c,1310,594,"sign",50,GOLD,b.on(14.28))
            eq(c,1310,744,"barrier",79,CYAN,b.on(16.33))
            mid(c,1310,836,"A continuous path cannot cross the boundary.",31,MUTE,b.on(17.36))

def common(c,b):
    math_header(c,"A ceiling on the loss shared by N assets","fullHeader")
    px,py=c.chart((214,278,709,464),(0,1.56),(0,10.4),[(0,"0"),(1,"1"),(5,"5"),(10,"10")],[],1)
    eq(c,568,211,"ten",35,LIGHT)
    delta=bounds.ceiling(10,0)
    data=np.linspace(0,1.56,280)
    test=-math.log(.30)
    end=stage(b,[(0,0),(1.35,0),(8.13,delta),(10.34,test),(15,test)])
    c.rect(px(delta),py(1),px(1.56)-px(delta),py(0)-py(1),PINK,.23*b.on(8.54))
    c.line(px(0),py(1),px(1.56),py(1),CYAN,3,b.on(5.04))
    c.trace("necessary",px(data),py(bounds.budget_curve(data)),GOLD,6,1,end/1.56)
    c.bead(px(end),py(bounds.budget_curve(end)),GOLD,9)
    eq(c,638,405,"upper",47,GOLD,b.on(3)*(1-b.on(9.42)))
    eq(c,405,py(1)-36,"floor",30,CYAN,b.on(5.15))
    c.line(px(delta),py(0),px(delta),py(1),WHITE,2.5,b.on(8.12))
    c.bead(px(delta),py(1),WHITE,10,b.on(8.12))
    mid(c,px(delta),790,fmt(delta,2),33,WHITE,b.on(8.17))
    eq(c,553,844,"lossLabel",31,MUTE)
    f=b.on(10.05)
    c.line(px(test),py(.9)-13,px(test),py(.9)-152,PINK,3,f)
    mid(c,px(test)-55,py(.9)-303,"All ten down 70%?",37,PINK,f)
    eq(c,px(test)-55,py(.9)-214,"seventy",43,PINK,f,526)
    eq(c,1386,234,"condition",50,WHITE)
    eq(c,1386,348,"powers",47,LIGHT,b.on(2.08))
    eq(c,1386,464,"squeeze",60,CYAN,b.on(5.15))
    eq(c,1386,571,"takeLog",47,LIGHT,b.on(7.43))
    eq(c,1386,688,"ceiling",64,GOLD,b.on(9.49),855,height=137)
    eq(c,1386,833,"remainingPrice",37,WHITE,b.on(11.63),837,height=85)

@lru_cache(None)
def partition():
    return bounds.weight_partition()

def radial(c,b):
    b=Beat(b.i,stage(b,[(0,0),(5,5.3),(9,9.9),(13,14.25),(18,19.2),(21.6,23.7),(23.5,27.1),(25,29)]))
    math_header(c,"Constructing a common loss","radiusHeader")
    s=b.on(13.73,.45)
    finish=b.on(23.68,.47)
    if s<1:
        with c.fade(1-s):
            # Same Blender frames as the reconstruction. Display the measured
            # radius of the ten interpolated heights, on the replay clock.
            idx=round(stage(b,[(0,0),(2,0),(5,10),(7.7,29),(13.7,181)]))
            idx=min(idx,181)
            times=tracking()["Halving"]["times"]
            x=np.array([np.interp(times[idx],HALF["t"],col) for col in np.asarray(HALF["prices"]).T])
            r=np.linalg.norm(x)
            mid(c,551,225,"Price vector   ·   numerical replay",34,MUTE)
            columns(c,"Halving",idx,86,314,.676)
            c.line(110,710,1035,710,GRID,2)
            mid(c,548,798,"Radius    "+fmt(r)+"      /      "+fmt(math.sqrt(10)),38,CYAN)
            eq(c,1435,278,"norm",56,CYAN,height=102)
            eq(c,1435,397,"radial",48,WHITE,b.on(1.66),791,height=103)
            eq(c,1435,519,"direction",47,LIGHT,b.on(4.51),height=104)
            eq(c,1435,643,"radiusLaw",49,GOLD,b.on(5.44),height=103)
            eq(c,1435,753,"gross",31,MUTE,b.on(7))
            eq(c,1435,824,"permutation",32,WHITE,b.on(10.2))
    if s and finish<1:
        with c.fade(s*(1-finish)):
            w=partition()
            mid(c,555,215,"Recovery difference    ·    before smoothing",34,LIGHT)
            px,py=c.chart((151,307,842,379),(0,40),(0,7),[(0,"0"),(3,"3"),(6,"6")],[(0,"0"),(10,"10"),(20,"20"),(30,"30"),(40,"40")])
            c.trace("weight",px(w["t"]),py(w["w"]),WHITE,4)
            for j,(a,z) in enumerate(zip(w["cuts"][:-1],w["cuts"][1:])):
                f=b.on(14.7+.32*j,.38)
                col=[CYAN,BLUE,GOLD][j%3]
                sel=(w["t"]>=a)&(w["t"]<=z)
                xx,yy=w["t"][sel],w["w"][sel]
                c.poly([(px(a),py(0)),*zip(px(xx),py(yy)),(px(z),py(0))],col,a=.43*f,fill=True)
                c.line(px(z),py(0),px(z),py(yy[-1]),col,2.3,f)
            eq(c,556,817,"weight",42,CYAN)
            eq(c,1420,242,"psi",47,WHITE)
            eq(c,1420,355,"equalCut",42,CYAN,b.on(14.65),815,height=105)
            mid(c,1420,452,"Smooth and adjust the cuts",33,MUTE,b.on(16.94))
            eq(c,1420,555,"radialLedger",42,LIGHT,b.on(17.71),854,height=97)
            eq(c,1420,687,"sumZero",44,WHITE,b.on(19.12),862,height=96)
            eq(c,1420,810,"allZero",51,GOLD,b.on(20.81))
    if finish:
        with c.fade(finish):
            eq(c,536,229,"replayHalf",34,MUTE,height=76)
            columns(c,"Halving",round(180+10*b.ramp(23.9,26.83)),63,321,.67)
            eq(c,544,785,"priceHalf",44,CYAN,b.on(26.55))
            mid(c,1418,240,"Analytical construction",36,GOLD)
            eq(c,1418,354,"halfRadius",48,WHITE,height=103)
            eq(c,1418,478,"symmetric",43,CYAN,b.on(24.23),815,height=94)
            eq(c,1418,587,"resource",38,MUTE,b.on(24.91))
            mid(c,1418,710,"Maximum common log loss",31,LIGHT,b.on(25.4))
            eq(c,1418,810,"bracket",50,GOLD,b.on(25.54),817,height=107)

def partial(c,b):
    b=Beat(b.i,b.t*10/9)
    math_header(c,"Losses on nine assets","nineHeader")
    k=round(b.ramp(.46,6.94)*106)
    eq(c,570,239,"replayNine",34,MUTE)
    columns(c,"Nine",k,94,310,.68)
    mid(c,510,775,"Nine targets",35,CYAN)
    mid(c,954,775,"Tenth",34,GOLD)
    low=NINE["terminal"][0]
    eq(c,585,842,"tinyPrice",30,WHITE,b.on(6.91))
    mid(c,1430,230,"Analytical construction",36,LIGHT)
    eq(c,1430,343,"targets",45,CYAN,b.on(.52))
    eq(c,1430,453,"lastWeight",50,GOLD,b.on(1.61))
    mid(c,1430,555,"Tune the tenth balance to zero.",32,LIGHT,b.on(3))
    eq(c,1430,659,"normLimits",47,WHITE,b.on(4.71))
    eq(c,1430,763,"limit",54,CYAN,b.on(5.82))
    mid(c,1430,847,"Mean and ninth log loss grow without bound.",29,MUTE,b.on(7.1))

@lru_cache(None)
def pair():
    return paired_cycles.solve()

def cycle_detail(c,b,d):
    start,top,end=d["ends"][1:4]
    k=round(stage(b,[(4.7,start),(5.52,start),(8.45,top),(9,top),(11.73,end),(15,end)]))
    # The graph plots the two inverse speeds, not a stylized price cycle.
    # Their difference integrates to the net purchase over the same interval.
    px,py=c.chart((211,309,757,366),(1,1.12),(.83,1.62),
                  [(.9,"0.9"),(1,"1.0"),(1.2,"1.2"),(1.4,"1.4"),(1.6,"1.6")],
                  [(1,"1"),(1.05,"1.05"),(1.10,"1.10")])
    z=d["z"]-d["z"][start]
    mid(c,574,222,"Dollars per unit price change",35,WHITE)
    g=np.linspace(1,1.12,401)
    for sign,col,st in [(1,CYAN,4.9),(-1,GOLD,6.15)]:
        v=g/(1-sign*2*g*(g-1))
        c.trace(("speed",sign),px(g),py(v),col,5,1,b.ramp(st,st+2.1))
    f=b.ramp(7.85,10.86,True)
    h=d["x"][start]
    e=d["eps"]
    span=np.linspace(h,h+e*f,51)
    for sign,col in [(1,CYAN),(-1,GOLD)]:
        body=span/(1-sign*2*span*(span-1))
        c.bead(px(span[-1]),py(body[-1]),col,7,b.on(7.85))
    c.poly([*zip(px(span),py(span/(1-2*span*(span-1)))),
            *zip(px(span[::-1]),py((span/(1+2*span*(span-1)))[::-1]))],CYAN,a=.38*f,fill=True)
    eq(c,585,775,"targetLabel",29,MUTE)
    eq(c,569,848,"excursion",40,WHITE,b.on(9.14))
    eq(c,1429,228,"flow",48,WHITE,height=100)
    mid(c,1429,328,"Buy and sale amounts over the same interval",31,MUTE,b.on(5.13))
    for j,(word,amount,col) in enumerate([("Buy",d["b"],CYAN),("Sell",d["d"],GOLD)]):
        yy=415+153*j
        done=z[k] if not j else z[k]-d["b"]
        paid=min(amount,max(0,done))
        strength=b.on(5.3 if not j else 8.72)
        c.text(1101,yy,word,37,col,font=HEAVY,a=strength)
        eq(c,1453,yy,"buyDensity" if not j else "sellDensity",39,col,strength,382,height=79)
        c.text(1794,yy,fmt(100*paid,2)+"¢",35,WHITE,"right",HEAVY,a=strength)
        c.line(1111,yy+57,1786,yy+57,GRID,13,strength)
        if paid>0:c.line(1111,yy+57,1111+675*paid/d["b"],yy+57,col,13,strength)
    x=1111+675*d["d"]/d["b"]
    f=b.on(11.5)
    c.line(x,485,x,515,WHITE,2,f,(4,7))
    c.line(x,631,x,686,WHITE,2,f,(4,7))
    c.line(x,683,1786,683,WHITE,4,f)
    eq(c,1436,785,"surplus",45,CYAN,f)

def cycles(c,b):
    b=Beat(b.i,stage(b,[(0,0),(4,4.95),(7.24,11.92),(9,15.15),(12.6,19.89),(14.8,23.98),(16,25)]))
    math_header(c,"Constructing two lower closes","pairHeader")
    d=pair()
    ends=d["ends"]
    s=b.on(4.64,.44)
    t=b.on(14.62,.45)
    if s<1:
        with c.fade(1-s):
            px,py=c.chart((224,286,807,446),(0,1),(.68,1.32),[(.75,"75%"),(1,"100%"),(1.25,"125%")],[],1)
            f=b.ramp(.25,2.5)
            c.rect(px(0),py(1.25),807*f,py(.75)-py(1.25),CYAN,.10)
            for v in [.75,1.25]:c.line(px(0),py(v),px(f),py(v),CYAN,3,.8)
            j=round(b.ramp(1.75,4.01,True)*ends[1])
            for key,col in [("x",CYAN),("y",GOLD)]:
                p=d[key][:ends[1]+1]
                c.trace(("rise",key),np.linspace(px(0),px(1),len(p)),py(p),col,6,1,j/ends[1])
                c.bead(px(j/ends[1]),py(p[j]),col,10)
            mid(c,625,221,"Day 1   ·   initial purchase",35,WHITE)
            mid(c,625,810,"Equal dollars on the two legs",32,MUTE)
            node(c,1220,431,62,"y",GOLD)
            node(c,1670,431,62,"x",CYAN)
            send(c,(1305,431),(1584,431),j/ends[1],LIGHT,4)
            mid(c,1220,550,"Compensator",32,GOLD)
            mid(c,1670,550,"Target",32,CYAN)
            eq(c,1448,294,"band",40,WHITE)
            eq(c,1448,690,"initialMove",48,CYAN,b.on(2.54))
            eq(c,1448,798,"firstBuy",47,WHITE,b.on(3.28))
    if s and t<1:
        with c.fade(s*(1-t)):cycle_detail(c,b,d)
    if not t:return
    with c.fade(t):
        # All turning points are retained. Give each closing sale room on
        # the horizontal axis. This is a stage axis, not a uniform time axis.
        k=round(stage(b,[(14.6,0),(15.35,ends[1]),(19.45,ends[-3]),(20,ends[-3]),
                         (21.68,ends[-2]),(22.1,ends[-2]),(23.83,ends[-1]),(25,ends[-1])]))
        xx=np.interp(np.arange(len(d["x"])),[0,ends[1],ends[-3],ends[-2],ends[-1]],[195,260,771,930,1090])
        py=lambda x:567-360*(x-.5)
        ledger=lambda x:796-209*x
        mid(c,382,204,"Target",31,CYAN)
        mid(c,689,204,"Compensator",31,GOLD)
        c.line(930,241,930,806,MUTE,2,.67,(5,9))
        for i,val in enumerate([1.25,1,.75,9/16]):
            c.line(195,py(val),1090,py(val),GRID,2)
            if i<2:c.text(171,py(val),["1.25","1"][i],28,MUTE,"right")
            else:eq(c,157,py(val),"threeQuarters" if i==2 else "ninths",27,MUTE,height=51)
        for lo,hi,base in [(195,930,1),(930,1090,.75)]:
            c.rect(lo,py(1.25*base),hi-lo,180*base,CYAN,.082)
            c.line(lo,py(.75*base),hi,py(.75*base),CYAN,2.6,.71)
        mid(c,325,605,"Net purchases",29,LIGHT)
        for amount in [0,d["Dstar"]]:
            c.text(172,ledger(amount),fmt(100*amount,1)+"¢" if amount else "0",26,MUTE,"right")
            c.line(195,ledger(amount),1090,ledger(amount),GRID,2)
        for key,fn,col in [("x",py,CYAN),("y",py,GOLD),("X",ledger,WHITE)]:
            values=fn(d[key])
            with c.clip(189,238,xx[k]-189,581):
                c.trace(("cycles",key),xx,values,col,3.7)
            c.bead(xx[k],values[k],col,8)
        mid(c,565,849,"Day 1",31,LIGHT)
        mid(c,1013,849,"Day 2",31,LIGHT)
        count=max(0,min(d["L"],(k//ends[1]-1)//2))
        mid(c,1492,236,"Cycle   "+str(count)+" / "+str(d["L"]),39,CYAN)
        eq(c,1492,341,"net",41,WHITE)
        eq(c,1492,445,"balance",47,GOLD,b.on(15.95),691)
        eq(c,1492,536,"amplitude",34,MUTE,b.on(17.16),680)
        for j,i in enumerate([-2,-1]):
            eq(c,1492,633+85*j,"firstClose" if not j else "secondClose",36,LIGHT,b.on(21.36+2.1*j),693,height=73)
        eq(c,1492,834,"pairCost",41,CYAN,b.on(23.64,.21))

def breadth(c,b):
    b=Beat(b.i,stage(b,[(0,0),(3.24,3.8),(4,5.1),(6.9,13.25),(7.45,14.44),(8.95,18.69),(9.5,19.14),(14,24)]))
    d=pair()
    s=b.on(3.84,.38)
    w=b.on(13.65,.42)
    v=b.on(18.69,.41)
    if v<.5:math_header(c,"How many can close at both limits?","breadthHeader")
    else:c.header("Five double lower closes","Separate path   ·   interval verification")
    if s<1 or (w and v<1):
        with c.fade(max(1-s,w*(1-v))):
            for j in range(5):
                f=1 if w else b.on(.07+.48*j,.54)
                x=225+160*j
                c.line(x,347,x,596,GRID,3,f)
                if f:
                    node(c,x,340,38,"x",CYAN)
                    node(c,x,599,38,"y",GOLD)
                    c.bead(x,397+140*(1-f),CYAN,7,f)
            mid(c,547,215,"Five disjoint pairs",38,LIGHT)
            mid(c,550,752,"Each pair gives one double lower close.",33,LIGHT)
            mid(c,550,826,"All ten dollar balances close.",30,MUTE)
            eq(c,1411,253,"breadthLabel",36,WHITE)
            eq(c,1411,384,"matching",53,CYAN,height=120)
            eq(c,1411,504,"cost",46,LIGHT)
            if not w:
                mid(c,1411,664,"One pair can trade independently",32,MUTE)
                mid(c,1411,721,"of all the others.",32,MUTE)
            else:
                eq(c,1411,631,"general",55,WHITE,b.on(13.91))
                eq(c,1411,753,"count",66,GOLD,b.on(14.41))
                mid(c,1411,845,"Six through nine remain open.",31,MUTE,b.on(15.32))
    if s and w<1:
        with c.fade(s*(1-w)):
            py=lambda p:772-(p-.5)*624
            eq(c,561,213,"premise",34,LIGHT,height=69)
            for price,label in [(1.25,"125%"),(1,"100%"),(.75,"75%"),(.5625,"56%")]:
                c.text(182,py(price),label,28,MUTE,"right")
                c.line(204,py(price),986,py(price),GRID,1.7)
            for j,(base,f) in enumerate([(1,1),(.75,b.ramp(5.44,7.02,True))]):
                x=205+j*390
                c.rect(x,py(base*1.25),390*f,312*base,CYAN,.105)
                for p in [base*.75,base*1.25]:c.line(x,py(p),x+390*f,py(p),CYAN,3.2)
            c.bead(595,py(.75),GOLD,10,b.on(4.32))
            c.line(205,py(1),986,py(1),GOLD,2.6,.96,(6,8))
            mid(c,796,py(.9375)+41,"93.75%",30,CYAN,b.on(6.97))
            mid(c,399,836,"Day 1",32,WHITE)
            mid(c,786,836,"Day 2",32,WHITE)
            mid(c,1424,248,"Day 2 ceiling",37,LIGHT)
            eq(c,1424,378,"next",47,GOLD,b.on(4.76))
            eq(c,1424,501,"secondBand",47,WHITE,b.on(6.91),height=104)
            eq(c,1424,623,"positive",43,CYAN,b.on(8.74),809)
            eq(c,1424,735,"reduce",32,LIGHT,b.on(10.21))
            eq(c,1424,839,"exclusion",50,GOLD,b.on(11.68))
    if v:
        with c.fade(v):
            idx=round(b.ramp(19.0,22.71)*310)
            columns(c,"Bands",idx,66,305,.676)
            mid(c,540,225,"Five pairs   ·   nine excursions per pair",33,LIGHT)
            mid(c,328,797,"Five targets",31,CYAN)
            mid(c,799,797,"Five compensators",31,GOLD)
            mid(c,1436,242,"Geometric price index",35,WHITE)
            eq(c,1436,360,"index",50,LIGHT)
            eq(c,1436,470,"squareIndex",46,CYAN,b.on(19.83),height=99)
            eq(c,1436,586,"indexBound",57,GOLD,b.on(20.8))
            eq(c,1436,704,"decline",43,WHITE,b.on(21))
            eq(c,1436,822,"computedG",33,MUTE,b.on(22.23))

def final(c,b):
    c.header("Distance to the crisis set","Sequential orders   ·   2¢ per trade")
    b=Beat(b.i,stage(b,[(0,0),(6.37,4.7),(10,6.5),(13.5,9.7),(15.2,12.1),(18,15)]))
    s=b.on(4.75,.41)
    if s<1:
        with c.fade(1-s):
            eq(c,960,212,"distanceDef",47,WHITE,limit=1050,height=100)
            mid(c,960,284,"Target   ·   at least 2 log bp per asset, with all ledgers closed",29,LIGHT)
            mid(c,268,335,"Trades done",32,MUTE)
            mid(c,1520,335,"Feasible upper bound",30,CYAN)
            mid(c,666,335,"Lower bound",30,GOLD)
            for j,i in enumerate([0,3,5,7,8]):
                y=427+97*j
                f=b.on(.24+.68*j,.44)
                lo,hi=BOUNDS[i]["lower"],BOUNDS[i]["upper"]
                x=lambda q:451+q*6400
                mid(c,268,y,str(i),38,LIGHT,f)
                c.line(x(0),y,x(.18),y,GRID,2,f)
                c.line(x(lo),y,x(hi),y,WHITE,4,f)
                for q,dx,col in [(lo,-75,GOLD),(hi,75,CYAN)]:
                    c.bead(x(q),y,col,8,f)
                    val=math.floor(q*1000+1e-9)/10 if dx<0 else q*100
                    mid(c,x(q)+dx,y,fmt(val,1)+"¢",31,col,f)
    if not s:return
    with c.fade(s):
        d=TRI[0]
        f=b.ramp(9.69,12.03,True)
        n=8*N+round(N*f)
        mid(c,960,228,"Eight transfers   ·   one order at a time" if f<1 else "All balances closed   ·   target met",38,LIGHT)
        for i,x in [(1,508),(2,1412)]:
            node(c,x,406,68,LET[i],CYAN if i==1 else GOLD)
            amount=100*d["X"][n,i]
            mid(c,x,546,(fmt(amount,1,True) if abs(amount)>.049 else "0")+"¢",49,WHITE)
        send(c,(605,406),(1314,406),f,GOLD,4)
        mid(c,960,335,"One feasible transfer",32,MUTE)
        if f<1:
            eq(c,960,695,"distance",51,WHITE,height=118)
            eq(c,960,825,"exact",49,CYAN,b.on(6.64))
        else:
            mid(c,960,690,"Terminal losses    "+ "      ".join(LET[j]+"   "+fmt(d["bp"][-1,j],1)+" bp" for j in range(3)),39,LIGHT)
            over=flow_curves.overlap(False,Z)["bp"][-1,1]
            mid(c,960,778,"B with overlapping orders    "+fmt(over,1)+" bp",30,MUTE)
            mid(c,960,853,"Distance after eight trades    2¢     →     0¢",44,CYAN,b.on(12.11))

def outlook(c,b):
    """Three questions and their answers, with no extrapolation beyond the model."""
    mid(c,960,145,"A theory of crash reachability",78,WHITE)
    mid(c,960,251,"Given the price dynamics and trading rules",37,MUTE)
    for i,(question,answer,col) in enumerate([
        ("Can a crash happen?", "Reachable loss", CYAN),
        ("How much trading does it take?", "Critical turnover", GOLD),
        ("How far is the market from it today?", "Remaining distance", BLUE)]):
        a=b.on(.08+3*i,.48)
        y=420+164*i
        c.line(176,y+80,1744,y+80,GRID,2,a)
        c.bead(201,y,col,10,a)
        c.text(251,y,question,53,WHITE,"left",HEAVY,a=a,limit=964)
        c.text(1732,y,answer,41,col,"right",HEAVY,a=b.on(.8+3*i,.5),limit=482)
