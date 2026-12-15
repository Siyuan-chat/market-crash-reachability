"""Original three-act film. All time arguments are seconds on a 24 fps clock."""
from numbers180 import *
import threshold
from canvas import Canvas, cairo, HEAVY, SANS, BG, rgb
import latex_layer as layers
layers.ROOT=ROOT
layers.FOLDER=BUILD/'latex'
eq=layers.eq
M='#64E9C6'; G='#FFC16E'; WHT='#F3F7FA'; TEXT='#C6D2D9'; SOFT='#99AEBB'
B='#8ABBFF'; P='#FF9286'; LINE='#273438'; FILL='#0A191B'; COLORS=[B,M,G]
SCORE=json.loads((ROOT/'timing.json').read_text('utf8'))
CAPTIONS=(ROOT/'English.srt').read_text('utf8').strip().split('\n\n')
assert len(CAPTIONS)==len(SCORE['cues'])
def sat(x):return min(1.,max(0.,x))
def step(x):
    x=sat(x)
    return x*x*(3-2*x)
def smooth(t,a,b):return step((t-a)/(b-a))
def linear(t,a,b):return sat((t-a)/(b-a))
def on(t,a,d=.55):return smooth(t,a,a+d)
def fmt(x,n=2,plus=False):
    if abs(x)<.5*10**(-n):x=0
    return (f'{x:+.{n}f}' if plus and x!=0 else f'{x:.{n}f}').replace('-','−')

class Stage(Canvas):
    def begin(self):
        super().begin()
        self.labels=[]
    def text(self,x,y,txt,size=32,col=WHT,align='left',font=SANS,bold=False,italic=False,a=1,limit=None):
        if not txt or a<.0005:return
        super().text(x,y,txt,size,col,align,font,bold,italic,a,limit)
        if a*self.group_alpha>.45:
            e=self.c.text_extents(txt)
            x=x+e.x_bearing-e.x_advance*{'left':0,'center':.5,'right':1}[align]
            y+=size*.33+e.y_bearing
            self.labels.append((txt,(x,y,x+e.width,y+e.height)))
    def check_layout(self):
        boxes=self.labels+self.formula_boxes
        for j,(name,(x,y,r,b)) in enumerate(boxes):
            assert min(x,y,1920-r,1080-b)>1,(name,x,y,r,b)
            for other,(l,t,u,v) in boxes[:j]:
                if min(u,r)-max(l,x)>2 and min(v,b)-max(t,y)>2:
                    raise ValueError(('labels overlap',other,name,x,y,l,t))
    def label(self,x,y,s,size=34,col=WHT,align='left',lim=None,a=1,strong=False):
        self.text(x,y,s,size,col,align,HEAVY if strong else SANS,a=a,limit=lim)
    def mid(self,x,y,s,size=34,col=WHT,lim=None,a=1,strong=False):
        self.label(x,y,s,size,col,'center',lim,a,strong)
    def headline(self,t,heading,tag='',color=SOFT):
        act=0 if t<70 else 1 if t<140 else 2
        if act==2:t=self.clock
        lead=['I      THE TRADING CLOCK','II      THE GEOMETRIC BOUND','III      TRADING CONSTRAINTS'][act]
        self.label(105,71,lead,25,[M,M,G][act],strong=True)
        for i,(a,b) in enumerate([(0,70),(70,140),(140,200)]):
            x=1515+i*104
            self.line(x,71,x+85,71,LINE,4)
            if t>a:self.line(x,71,x+85*linear(t,a,b),71,[M,M,G][i],4)
        self.label(101,157,heading,65,WHT,lim=1290,strong=True)
        if tag:self.label(1810,161,tag,29,color,'right',421)
    def dot(self,x,y,col,r=9):
        self.glow(x,y,46,col,.20)
        self.disk(x,y,r+3,BG)
        self.disk(x,y,r,col)
        self.disk(x,y,r*.38,WHT)
    def stroke(self,x,y,color,width=5,portion=1,dash=(),alpha=1):
        n=max(1,min(len(x),round((len(x)-1)*portion)+1))
        if n<=1:return
        if dash:self.c.set_dash(dash)
        self.poly(zip(x[:n],y[:n]),color,width,alpha)
        self.c.set_dash([])
    def curve(self,name,x,y,color,f=1,width=5):
        self.trace(name,x,y,color,width,1,f)
        i=round(f*(len(x)-1))
        self.dot(x[i],y[i],color,8)
    def grad(self,x,y,w,h,col,alpha=1):
        g=cairo.LinearGradient(0,y,0,y+h)
        for at,a in [(0,.91),(1,.19)]:g.add_color_stop_rgba(at,*rgb(col),alpha*a)
        self.c.set_source(g)
        self.c.rectangle(x,y,w,h); self.c.fill()
        self.line(x,y,x+w,y,col,3,alpha)

def endpoint(c,t,mode='open'):
    # These are two separate target levels, never an interpolated market path.
    intro=mode=='open'
    if intro:
        c.label(100,111,'When Can Markets Crash',86,WHT,strong=True)
        c.label(100,212,'Without News?',96,M,strong=True)
        c.label(1810,120,'Ten assets   /   Fixed fundamentals',31,TEXT,'right')
        c.label(1810,185,'No price bands',31,SOFT,'right')
    else:
        c.headline(t,'Can all ten prices fall this far?','Analytical bound' if mode=='exclude' else 'Construction',G if mode=='exclude' else M)
    h=393 if intro else 456
    base=800
    x0=230; pitch=95
    high=on(t,4.85) if intro else float(mode=='half')
    low=on(t,10.25) if intro else float(mode=='exclude')
    for level,col,bright in [(1,TEXT,1),(.5,M,1),(.3,G,low)]:
        yy=base-level*h
        c.line(x0-23,yy,1179,yy,col,2,.66*bright,(6,10))
        c.label(x0-44,yy,fmt(level),30,col,'right',a=bright)
    for j in range(10):
        x=x0+j*pitch
        a=on(t,.05*j,.52) if intro else 1.
        c.grad(x,base-h,67,h,B,(.22+.63*(1-high))*(.32+.68*a))
        if high>0:c.grad(x,base-h*HALF['terminal'][j],67,h*HALF['terminal'][j],M,high)
        if low>0:c.line(x,base-h*.3,x+67,base-h*.3,G,5,low)
        c.mid(x+33,839,str(j+1),23,SOFT)
    c.line(201,base,1180,base,LINE,2)
    if intro:
        c.label(1282,393,'−50%',108,M, strong=True)
        c.label(1289,496,'Reachable' if t>5.4 else 'Can it happen?',39,WHT)
        c.label(1282,645,'−70%',108,G,a=low,strong=True)
        c.label(1289,748,'Impossible for all ten',39,WHT,a=low)
        eq(c,982,284,'standard',35,TEXT,on(t,1),limit=405,height=65)
        eq(c,401,284,'net',36,TEXT,on(t,6.5),limit=594,height=66)
    else:
        ishalf=mode=='half'
        eq(c,710,250,'standard',36,SOFT)
        eq(c,1512,355,'sum',51,TEXT,limit=546,height=112)
        eq(c,1512,532,'possible' if ishalf else 'test',49,M if ishalf else G,
           on(t,102.05 if ishalf else 98.11),limit=596)
        c.mid(1512,678,'A candidate' if ishalf else 'Below the floor',49,M if ishalf else G,544,
              on(t,102.35 if ishalf else 98.49),True)
        c.mid(1512,765,'We still need a path.' if ishalf else 'All ten cannot lose 70%.',33,TEXT,570,
              on(t,102.75 if ishalf else 99))

def orbit(c,x,y,r,col,theta):
    c.disk(x,y,r,col,.15,2)
    c.disk(x,y,r*.79,col,.4,2)
    c.dot(x+r*.79*math.cos(theta),y+r*.79*math.sin(theta),col,7)
    c.disk(x,y,9,col)
def framing(c,t):
    c.headline(t,'What can trading alone do?','Earlier work and this paper')
    for i,(label,col) in enumerate([('Information',B),('Liquidity recovery',G),('Reachable losses',M)]):
        x=389+568*i
        a=on(t,[16.05,17.6,19.35][i],.65)
        with c.fade(a):
            if i<2:orbit(c,x,482,136,col,(t-16)*(.9+i*.45)-2)
            else:
                c.disk(x,482,136,M,.12,2); c.disk(x,482,108,M,.45,2)
                c.arrow(x-62,423,x+58,535,M,5,tip=25)
                c.dot(x-62,423,M,9)
            c.mid(x,698,label,45,col,strong=True)
            c.mid(x,771,['What do trades reveal?','How does depth return?','How far can prices fall?'][i],32,TEXT)
        if i<2:c.line(x+284,353,x+284,798,LINE,2,on(t,17.55+1.8*i))

def node(c,x,y,letter,color,r=49):
    c.disk(x,y,r,BG)
    c.disk(x,y,r,color,.13)
    c.disk(x,y,r,color,1,3)
    c.mid(x,y-2,letter,r*.96,color,strong=True)

def paired(c,t):
    c.headline(t,'Recovery runs on trading activity','One ledger   /   Asset B')
    ux=smooth(t,24.74,27.18);vx=smooth(t,32.35,38.48)
    j=round((ux+vx)*PER)
    X=PAIR['X'][:2*PER+1,1]
    u=np.arccos(1-2*np.linspace(0,1,PER+1))/np.pi
    xs=np.r_[211+353*u,866+472*u]
    series=lambda v:np.r_[v[:PER+1],v[PER:]]
    px=series(FIRST);xx=series(X)
    k=j if t<27.18 else j+1
    xt=211+353*linear(t,24.74,27.18)+302*linear(t,27.18,32.35)+472*linear(t,32.35,38.48)
    if t<27.18 or t>=32.35:xt=xs[k]
    for x,lab in [(388,'Buy 20¢'),(715,'Pause'),(1102,'Sell 20¢')]:
        c.mid(x,255,lab,32,M if x<500 else G if x>800 else TEXT)
    c.rect(564,296,302,478,B,.056)
    for x in [211,564,866,1338]:c.line(x,296,x,778,LINE,2)
    for yy,lb in [(315,'20¢'),(452,'0¢'),(551,'1.20'),(714,'1.00'),(770,'')]:
        c.line(211,yy,1338,yy,TEXT if yy in (452,714) else LINE,1.6,.55,(6,9))
        c.label(183,yy,lb,29,TEXT,'right')
    for vals,col in [(452-xx*685,B),(714-(px-1)*815,M)]:
        with c.clip(180,285,xt-180,519):
            c.stroke(xs,vals,col,5,k/(len(xs)-1))
        c.dot(xt,vals[k],col)
    c.label(1403,298,'B   /   Net purchases',30,SOFT)
    c.label(1399,381,fmt(X[j]*100,1,True)+'¢' if 0<X[j]<BIG else ('+20¢' if X[j]==BIG else '0¢'),65,B,strong=True)
    c.label(1403,557,'B   /   Price',30,SOFT)
    c.label(1399,635,fmt(FIRST[j]),72,M,strong=True)
    with c.fade(on(t,38.28)):
        c.label(1403,732,fmt(100*(FIRST[-1]-1),1)+'% return',37,WHT)
    if t<24.72:
        node(c,523,847,'A',B,40);node(c,918,847,'B',M,40)
        c.arrow(585,847,857,847,M,4)
        c.dot(*c.move((590,847),(840,847),smooth(t,22,24.52)),M,9)
        c.label(1022,845,'Equal dollar amounts',35,TEXT)
    elif t<38.48:
        eq(c,759,850,'freeze' if 27.2<t<29.78 else 'clock',45,WHT,height=80)
        eq(c,1551,850,'numeric',37,SOFT)
        if 34.1<t<38.28 and px[k]>1.003:
            c.arrow(xt-39,714-(px[k]-1)*815-10,xt-39,714,G,3,tip=12)
    else:
        eq(c,754,850,'solution',47,M)
        c.mid(1555,849,'Closed dollar ledger',30,TEXT)

def shares(c,t):
    c.headline(t,'Equal dollars, different share counts','Asset B   /   Same two trades')
    for j,(v,col,lab) in enumerate([(BUY,M,'Bought'),(SELL,G,'Sold')]):
        y=354+j*160
        c.label(152,y,lab,43,TEXT)
        c.label(450,y,'20¢',45,WHT,'right',strong=True)
        c.grad(533,y-21,895*v/.2,42,col,on(t,43.1+j*.5))
        c.label(1455,y,fmt(v,4)+' shares',40,col)
    eq(c,960,695,'holding',51,WHT,on(t,43.88),height=107)
    c.mid(960,836,'Starting at the benchmark, a round trip in shares cannot earn a profit.',36,TEXT,1570,on(t,44.7))


def orders(c,t):
    c.headline(t,'Same nine trades, opposite outcomes','Numerical replay   /   20¢ each')
    c.label(229,252,'Simple return   /   Overlapping orders',30,TEXT)
    for i,(a,b) in enumerate(ORDERS):
        j=8-i if t>=51.04 else i
        active=linear(t,51.08 if t>=51.04 else 47.42,53.85 if t>=51.04 else 50.9)*9
        col=G if t>=51.04 else M
        x=893+i*104
        c.mid(x,254,'ABC'[a]+' → '+'ABC'[b],24,col if j<=active<j+1 else SOFT)
        if j<=active<j+1:c.line(x-36,283,x+36,283,col,3)
    c.mid(1452,331,'Forward',30,M); c.mid(1702,331,'Reverse',30,G)
    for i in range(3):
        cy=392+167*i
        node(c,150,cy,'ABC'[i],COLORS[i],35)
        c.label(209,cy-67,'+20%',19,SOFT,'right')
        c.label(209,cy+67,'−20%',19,SOFT,'right')
        for x in np.linspace(230,1285,10):c.line(x,cy-73,x,cy+73,LINE,1.5,.78)
        c.line(225,cy,1294,cy,SOFT,1.8,.75,(4,8))
        for j,(col,source) in enumerate(zip([M,G],CURVES)):
            portion=linear(t,47.42,50.9) if not j else linear(t,51.08,53.85)
            if portion<=0:continue
            xx=230+source['t']/9*1055
            v=source['price'][:,i]-1
            yy=cy-v*344
            c.stroke(xx,yy,col,4.5,portion,(11,9) if j else ())
            k=round(portion*(len(xx)-1))
            c.dot(xx[k],yy[k],col,6.5)
            c.mid(1452+250*j,cy,fmt(v[k]*100,2,True)+'%',40,col,strong=True)
    c.label(228,851,'Start',26,SOFT)
    c.mid(756,851,'Execution time',27,SOFT)
    c.label(1288,851,'End',26,SOFT,'right')
    c.mid(1590,849,'Net dollars   0¢ on all three',30,TEXT,460,on(t,53.95))

def areas(c,t):
    c.headline(t,'The area remembers the order','Overlapping orders   /   B   /   2¢' if t<63.13 else 'Order size   /   1¢ to 2¢')
    data=LOCAL[0]
    xx=207+data['A'][:,1]*7720
    yy=541-data['X'][:,1]*9860
    for n in (-2,-1,0,1,2):
        y=541-99*n
        c.line(207,y,1134,y,TEXT if n==0 else LINE,1.5)
        c.label(181,y,fmt(n,0)+'¢',27,SOFT,'right')
    for n in (0,3,6,9,12):
        x=207+n*77.2
        c.line(x,315,x,755,LINE,1.5)
        c.mid(x,786,str(n)+'¢',26,SOFT)
    c.label(205,259,'Net purchases   X',33,TEXT)
    c.mid(672,849,'Cumulative trading activity   A',31,TEXT)
    f=linear(t,56.73,59.43)
    if t>=63.13:
        scale=.5+.5*smooth(t,63.25,66.1)
        xx=207+(xx-207)*scale
        yy=541+(yy-541)*scale
    k=round((len(xx)-1)*f)
    if k>1:
        for y,col in [(np.minimum(yy,541),M),(np.maximum(yy,541),G)]:
            ps=[(207,541),*zip(xx[:k+1],y[:k+1]),(xx[k],541)]
            c.poly(ps,col,a=.30,fill=True)
        c.stroke(xx,yy,WHT,4,f)
        c.dot(xx[k],yy[k],WHT,7)
    if t<63.13:
        eq(c,1499,342,'area',47,WHT,limit=622)
        c.mid(1499,488,'Signed area so far' if f<1 else 'Area   /   leading log loss',30,TEXT)
        c.mid(1499,567,fmt(10000*data['area'][k,1],2,True)+' bp',60,M if data['area'][k,1]>=0 else G,strong=True)
        c.mid(1499,689,'Computed log loss',30,TEXT,a=on(t,60.45))
        c.mid(1499,764,fmt(data['bp'][-1,1],2,True)+' bp',57,WHT,a=on(t,60.45),strong=True)
        eq(c,1501,857,'numeric',32,SOFT)
    else:
        u=smooth(t,63.25,66.1)
        # A dilation in both displayed axes, using the linearity of the order schedules.
        c.line(xx[-1],541,xx[-1],755,M,2,.55,(6,8))
        c.mid(1498,315,'Scale both axes',35,TEXT)
        eq(c,1498,424,'stretch',44,WHT,limit=595)
        c.mid(1498,535,fmt(1+u,1)+'×  size      '+fmt((1+u)**2,1)+'×  area',38,M,strong=True)
        eq(c,1498,674,'crit',54,M,on(t,65.37),limit=570)
        eq(c,1498,780,'cond',33,TEXT,on(t,66.35))
        c.mid(1498,850,'No binding price or session rules',27,SOFT,a=on(t,66.53))

def circle(c,t):
    x=257;y=791;l=398
    ang=np.linspace(0,np.pi/2,240)
    c.poly([(x,y),*zip(x+l*np.cos(ang),y-l*np.sin(ang))],G,a=.083,fill=True)
    for v in [.25,.5,.75,1.,1.25]:
        c.line(x+v*l,y,x+v*l,y-1.28*l,LINE,1.6)
        c.line(x,y-v*l,x+1.28*l,y-v*l,LINE,1.6)
    c.arrow(x,y,x+1.4*l,y,SOFT,2);c.arrow(x,y,x,y-1.4*l,SOFT,2)
    c.mid(x+l,y+40,'1',30,TEXT);c.label(x-26,y-l,'1',30,TEXT,'right')
    c.label(x-30,y+32,'0',26,SOFT,'right')
    c.mid(x+1.4*l,y+38,'x₁',31,TEXT);c.label(x-26,y-1.35*l,'x₂',31,TEXT,'right')
    c.stroke(x+l*np.cos(ang),y-l*np.sin(ang),M,5,on(t,70.15,1.62))
    c.mid(432,658,'Q < 1',38,G)
    c.mid(653,356,'Q > 1',38,M)
    c.mid(511,872,'Two coordinates   /   p = 0',26,SOFT)
    if t>=83.74:
        # Points on a geometric level set. These are not simulated market prices.
        for i,theta in enumerate(np.linspace(.19,1.38,6)):
            a=on(t,87.70+.17*i,.46)
            pos=np.array([np.cos(theta),np.sin(theta)])
            A=np.array([x,y])+l*pos*[1,-1]
            # Recovery velocity for equal activity rates and K=1.
            D=96*(1-pos)*[1,-1]
            c.arrow(*A,*(A+D),M,4,a,15)
        theta=.15+1.24*smooth(t,83.8,87.55)
        xp=x+l*np.cos(theta);yp=y-l*np.sin(theta)
        c.line(xp,yp,xp,y,B,2,.82,(5,6)); c.line(xp,yp,x,yp,B,2,.82,(5,6))
        c.dot(xp,yp,M,10)
        c.dot(xp,y,B,6);c.dot(x,yp,B,6)

def floor(c,t):
    c.headline(t,'A floor for the whole market','Proof   /   Power impact')
    circle(c,t)
    mc=1325
    if t<83.74:
        eq(c,mc,302,'normal',45,TEXT)
        eq(c,mc,461,'q',75,M,on(t,76.05),limit=835,height=152)
        if t<76.05:
            c.mid(mc,526,'Divide by the fixed benchmark.',40,TEXT)
            c.mid(mc,658,'Every ratio starts at one.',40,M)
        if t<80.23:
            eq(c,mc,658,'law',48,WHT,on(t,76.6),limit=908)
            c.mid(mc,789,'The power removes the price factor in each trade.',30,TEXT,921,on(t,77.63))
        else:
            eq(c,mc,650,'direct',56,WHT,limit=800)
            c.mid(mc-213,801,'+ $1',42,M)
            c.mid(mc+213,801,'− $1',42,G)
            c.arrow(mc+110,801,mc-111,801,TEXT,3)
            c.dot(*c.move((mc+108,801),(mc-108,801),smooth(t,80.37,83.28)),M)
    elif t<91.49:
        eq(c,mc,329,'recovery',44,WHT,limit=920)
        eq(c,mc,526,'force',47,TEXT,on(t,84.05),limit=936)
        eq(c,mc,681,'floor',86,M,on(t,87.81))
        c.mid(mc,822,'At the boundary, recovery points out or stays still.',32,TEXT,894,on(t,88.14))
    else:
        c.mid(mc,283,'Suppose every log loss reaches δ.',39,TEXT)
        eq(c,mc,404,'target',42,WHT)
        eq(c,mc,551,'ineq',54,WHT,on(t,91.7))
        eq(c,mc,717,'limit',69,M,on(t,92.5),height=145)
        c.mid(mc,846,'Upper bound on the common log loss',33,TEXT,a=on(t,92.7))


@lru_cache(maxsize=7)
def layer(n):
    assert 1<=n<=298
    return cairo.ImageSurface.create_from_png(str(COLUMNS/f'{n:04d}.png'))

def columns(c,n,x=683,y=222,s=.805):
    c.c.save()
    c.c.translate(x,y)
    c.c.scale(s,s)
    c.c.set_source_surface(layer(n),0,0)
    c.c.get_source().set_filter(cairo.FILTER_BILINEAR)
    c.c.paint()
    c.c.restore()
    for i in range(10):
        cent=x+(112.5+135*i)*s
        c.mid(cent,y+625*s,str(i+1),25,M if n<192 or i<9 else G)

def wheel(c,x,y,r,weights,col=M):
    c.disk(x,y,220,LINE,1,2)
    c.disk(x,y,r,col,.035)
    c.disk(x,y,r,col,.7,2)
    theta=np.arange(10)*np.pi/5-np.pi/2
    for j,(v,a) in enumerate(zip(weights,theta)):
        u,vv=np.cos(a),np.sin(a)
        xp,yp=x+r*u,y+r*vv
        color=G if v>.12 else col
        c.line(x+62*u,y+62*vv,xp,yp,color,2,.48)
        c.disk(xp,yp,3+22*math.sqrt(v),color)
        c.mid(x+256*u,y+256*vv,str(j+1),24,color)
    c.disk(x,y,64,BG)
    c.mid(x,y,fmt(r*math.sqrt(10)/220,2),43,WHT,strong=True)

def construct(c,t):
    k=int(round(np.interp(t,[104.79,110.84,113.30,117.35,127.06,127.70,129.62],[0,0,11,18,182,184,190])))
    if t<131.11:
        c.headline(t,'Constructing a common loss','Numerical replay   /   Ten assets')
        wheel(c,396,522,R[k]*220/np.sqrt(10),W[k])
        c.mid(397,841,'Radius   /   Weight by asset',28,TEXT)
        columns(c,k+1)
        eq(c,1557,254,'replay',32,SOFT,limit=491)
        if t<107.98:
            eq(c,1256,383,'radius',78,M)
            c.mid(1256,483,'Each price starts at one.',38,WHT)
        elif t<110.77:
            eq(c,1256,390,'weights',56,M,limit=952)
            c.mid(1256,492,'Ten equal weights',34,TEXT)
        elif t<117.65:
            eq(c,1263,830,'radial',45,M,limit=973,height=102)
        elif t<127.06:
            eq(c,1260,835,'weights' if t<121.47 else 'recoveryweight',41,TEXT,limit=882,height=87)
            if t>=121.47:
                # The widths use the smooth trial's actual timing parameters.
                c.mid(1268,344,'Unequal intervals, matched contributions',34,TEXT)
                for j in range(10):
                    x=753+1005*DT[j]/40
                    width=1005*(DT[j+1]-DT[j])/40
                    c.rect(x,401,width-3,25,M if j%2==0 else B,.82 if TIME[k]>=DT[j] else .25)
                c.dot(753+1005*TIME[k]/40,413,G,8)
        else:
            eq(c,1260,396,'half',55,M,on(t,129.38))
            c.mid(1260,825,'All ten prices reach 0.50',43,M,a=on(t,129.54),strong=True)
        if t<110.77:c.mid(1260,829,'Complete trading network   /   No price bands',31,SOFT)
    else:
        c.headline(t,'Why every ledger closes','Analytical construction',M)
        eq(c,959,309,'zero',55,WHT)
        for j in range(10):
            x=211+166*j
            c.grad(x-48,545,96,130,M)
            c.mid(x,488,fmt(HALF['terminal'][j]),37,M)
            c.mid(x,728,'0¢',38,WHT,a=on(t,131.4+.20*j,.50),strong=True)
        c.label(130,833,'Exact halving   /   Simultaneous trades',28,SOFT)
        eq(c,1390,833,'proof',35,TEXT)
def nine(c,t):
    c.headline(t,'What if one asset is left out?','Separate path   /   Numerical replay')
    f=smooth(t,135.96,139.22)
    frame=round(f*106)
    columns(c,192+frame,62,246,.853)
    eq(c,1541,384,'nine',44,M,limit=550)
    c.mid(1540,495,'Nine target prices',34,TEXT)
    c.mid(1540,591,'Arbitrarily close to zero',41,M,544,strong=True)
    c.mid(1540,731,'The tenth carries the rest.',31,G,565)
    c.label(152,848,'One trial   /   q = 0.01',30,SOFT)
    c.label(1770,848,'Each target ends near '+fmt(N[-1,0],3),31,TEXT,'right',a=on(t,138.6))

def bands(c,t):
    c.headline(t,'Two consecutive lower closes','Numerical replay   /   ±25%')
    d=ROLL
    end=d['ends']; k0,k1,k2=end[-3:]
    u=np.arange(len(d['x']))
    # Change display speed, never the order sizes or the two closing prices.
    xx=np.interp(u,[0,end[1],k0,k1,k2],[209,279,798,1010,1222])
    yy=719-(d['x']-.5)*612
    a=int(round(np.interp(t,[140,141.32,143.6,148.45,150.02,151.88],[0,end[1],end[1],k0,k1,k2])))
    for level,col in [(1.25,SOFT),(1.,WHT),(.75,G),(.5625,G)]:
        y=719-(level-.5)*612
        width=1222 if level!=.75 else 1010
        start=1010 if level==.5625 else 209
        if level==1.25:width=1010
        c.line(start,y,width,y,col,2,.44,(7,8))
        if level!=.5625:c.label(185,y,fmt(level),28,col,'right')
        else:c.label(988,y,'0.5625',28,G,'right')
    c.line(1010,236,1010,736,LINE,2)
    c.line(1010,719-(.9375-.5)*612,1222,719-(.9375-.5)*612,SOFT,2,.68,(7,8))
    c.mid(602,238,'Day one',29,TEXT)
    c.mid(1124,238,'Day two',29,TEXT)
    c.stroke(xx,yy,M,3.6,a/(len(xx)-1))
    c.dot(xx[a],yy[a],M,9)
    for k in (k1,k2):
        if a>=k:c.dot(xx[k],yy[k],G,9)
    # Magnify three genuine loops. The ∼1% excursion is tiny on the full band scale.
    with c.fade(on(t,141.55)):
        c.rect(219,428,651,147,FILL)
        c.line(305,365,381,428,SOFT,1.5,.75,(5,6))
        c.line(327,467,674,467,LINE,2)
        c.line(327,552,674,552,LINE,2)
        start=end[1]
        stop=end[7]
        glimpse=np.arange(start,stop+1)
        mx=327+347*(glimpse-start)/(stop-start)
        my=552-85*(d['x'][glimpse]-d['x'][start])/d['eps']
        c.stroke(mx,my,M,4,smooth(t,141.73,144.74))
        c.label(309,467,fmt(d['x'][end[2]]),24,TEXT,'right')
        c.label(309,552,fmt(d['x'][start]),24,TEXT,'right')
        c.label(701,483,'3 cycles',26,TEXT)
        c.label(701,532,'Zoomed in',25,SOFT)
        c.mid(507,669,fmt(d['J']*100,2,True)+'¢ per cycle',39,M,517,on(t,143.96),True)
    c.mid(704,803,'Target price   /   Stages shown at different speeds',29,SOFT)
    if t<148.9:
        eq(c,1532,298,'roll',37,SOFT)
        c.mid(1532,401,'Completed cycles',32,TEXT)
        count=max(0,(a-end[1])//(2*(end[1]-end[0])))
        c.mid(1532,487,f'{count} / {d["L"]}',61,M,strong=True)
        c.mid(1532,599,'Net purchases',32,TEXT)
        c.mid(1532,664,fmt(d['X'][a]*100,1)+'¢',44,WHT)
        eq(c,1532,806,'cycle',39,TEXT,limit=542)
    else:
        eq(c,1532,289,'limitdown',48,WHT)
        for j in range(5):
            x=1341+95*j
            c.line(x,425,x,542,LINE,3)
            c.dot(x,425,B,12)
            c.dot(x,542,G if a==k2 else M,14)
        c.mid(1532,634,'Five reach both limits',37,TEXT)
        eq(c,1532,736,'bracket',53,G,on(t,150.9))
        c.mid(1532,835,'Six through nine remain open.',29,SOFT,a=on(t,151.02))

def distance(c,t):
    if t<157.67:
        c.label(105,99,'III      TRADING CONSTRAINTS',28,G,strong=True)
        c.label(101,258,'How much more trading',85,WHT,strong=True)
        c.label(101,372,'would reach a crisis?',90,M,strong=True)
        c.line(177,642,1715,642,LINE,4)
        end=228+1376*smooth(t,154.21,156.42)
        c.line(229,642,end,642,M,5)
        c.dot(229,642,B,12)
        c.dot(end,642,M)
        c.line(1604,576,1604,710,G,4)
        c.mid(230,786,'Current state',34,TEXT)
        c.mid(1604,786,'Crisis set',34,G)
        eq(c,927,784,'distance',48,WHT)
        return
    c.headline(t,'Distance to crisis','Sequential orders   /   2¢ each')
    current=8*linear(t,161.49,165.82)+smooth(t,171.18,173.87)
    k=round(PER*current)
    i=k//PER
    x=[458,958,1458]
    for j in range(3):
        node(c,x[j],371,'ABC'[j],COLORS[j],60)
        c.mid(x[j],520,fmt(100*SEQ['X'][k,j],1 if k%PER else 0,True)+'¢',51,WHT,strong=True)
    if i<9:
        seller,buyer=ORDERS[i]
        sign=1 if seller<buyer else -1
        cc=M if i<8 else G
        p,q=x[seller]+sign*84,x[buyer]-sign*84
        if abs(seller-buyer)==2:
            # A quadratic arc leaves the middle asset readable.
            s=np.linspace(0,1,100)
            xx=p+(q-p)*s; yy=370-536*s*(1-s)
            c.stroke(xx,yy,cc,4);c.arrow(xx[-5],yy[-5],q,370,cc,4,tip=16)
            kk=round((k%PER)/PER*99)
            c.dot(xx[kk],yy[kk],cc)
        else:
            c.arrow(p,371,q,371,cc,4,tip=16)
            c.dot(*c.move((p,371),(q,371),k%PER/PER),cc)
    c.label(112,264,'Net dollars',29,SOFT)
    c.label(1811,264,f'{i} of 9 complete',30,TEXT,'right')
    if t<165.87:
        eq(c,960,699,'crisis',49,TEXT)
        c.mid(960,822,'Target   /   Each log loss reaches at least 2 bp and all ledgers close.',33,TEXT)
    elif t<171.05:
        eq(c,960,685,'obligation',54,WHT)
        c.mid(960,832,'Each cent transferred clears at most two cents of imbalance.',35,TEXT)
    else:
        if i==9:
            for j in range(3):
                c.mid(x[j],620,fmt(SEQ['bp'][k,j],1)+' bp',42,M,strong=True)
            c.label(109,620,'Log loss',28,SOFT)
            eq(c,960,786,'met',61,M)
        else:
            c.mid(1207,292,'2¢',35,G)
            c.mid(960,705,'Sell B to buy C.',46,TEXT)
            c.mid(960,817,'One final transfer',34,G)
def finish(c,t):
    c.label(104,98,'DISTANCE TO CRISIS',29,M,strong=True)
    c.label(109,289,'After eight transfers',45,TEXT)
    c.label(98,473,fmt(100*DIST[8]['upper'],0)+'¢',183,M,strong=True)
    c.label(1167,289,'After nine',45,TEXT,a=on(t,176.76))
    c.label(1158,473,fmt(100*DIST[9]['upper'],0)+'¢',183,WHT,a=on(t,176.96),strong=True)
    c.arrow(485,492,1017,492,LINE,5,tip=25)
    c.dot(*c.move((492,492),(1004,492),smooth(t,176.45,177.85)),G,11)
    eq(c,960,685,'settled',50,TEXT)
    c.mid(960,843,'How much trading separates the current state from a crisis?',47,WHT,1660,on(t,177.6),True)


def question(c,t):
    c.label(101,100,'II      THE GEOMETRIC BOUND',29,M,strong=True)
    c.label(96,331,'How far can',95,WHT,strong=True)
    c.label(96,454,'all prices fall',95,WHT,strong=True)
    c.label(96,577,'together?',105,M,strong=True)
    angles=np.linspace(0,np.pi/2,301)
    c.arrow(1158,760,1798,760,SOFT,2)
    c.arrow(1158,760,1158,195,SOFT,2)
    k=smooth(t,70.14,72.77)
    c.curve('quadrant',1158+471*np.cos(angles),760-471*np.sin(angles),M,k,6)
    eq(c,1425,624,'floor',58,M,on(t,71.97))
    c.mid(1440,845,'Two coordinates   /   p = 0',27,SOFT)

def exponent(c,t):
    c.headline(t,'Why p = 1 is the dividing line','Nine targets   /   Theorem 4.1',G)
    # The cue boundaries follow the local audio, not a synthetic constant speech rate.
    u=np.interp(t,[140,145.66667,150.20833,152.62,154.50,160],[0,.28,.58,.706,.84,1])
    threshold.draw(c,u,eq)

def exclusion(c,t):endpoint(c,t,'exclude')
def candidate(c,t):endpoint(c,t,'half')
SHOTS=[(0,endpoint),(16,framing),(21.67,paired),(43,shares),(47.33,orders),(56.58,areas),
       (70,question),(73.13,floor),(94.88,exclusion),(102,candidate),(104.79,construct),
       (135.96,nine),(140,exponent),(160,bands),(174,distance),(196.42,finish)]
def draw(c,n,subs=True,validate=False):
    c.begin()
    t=n/24
    c.clock=t
    j=max(i for i,(start,_) in enumerate(SHOTS) if round(start*24)<=n)
    a,fn=SHOTS[j]
    b=SHOTS[j+1][0] if j+1<len(SHOTS) else 200
    fn(c,t-20 if t>=160 else t)
    # A restrained dip at scene boundaries. Keep chapter and subtitle timing independent.
    f=min(on(t,a,.22) if a else 1,smooth(b-t,0,.20) if b<200 else 1)
    if f<1:c.rect(0,0,1920,906,BG,.87*(1-f))
    k=max(i for i,q in enumerate(SCORE['cues']) if q['frame']<=n)
    q=SCORE['cues'][k]
    if subs and q['frame']+1<=n<q['end']-1:
        c.caption(CAPTIONS[k].splitlines()[2:])
    if validate:c.check_layout()
    return c.frame()
