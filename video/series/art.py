"""Vector scenes for the nine films. All charts use model output or stated equations."""
import sys,json,math
from pathlib import Path
from functools import lru_cache
HERE=Path(__file__).resolve().parent
VIDEO=HERE.parent
B=VIDEO.parent/'build'/'series'
sys.path.insert(0,str(VIDEO))
from canvas import Canvas, CYAN, GOLD, PINK, BLUE, WHITE, MUTE, LIGHT, GRID, BG, VIOLET, HEAVY, clamp, ease, lerp
import cairo, numpy as np, model, flow_curves, global_paths, latex_layer
latex_layer.ROOT=B
latex_layer.FOLDER=B/'build'/'latex'
from latex_layer import eq
read=lambda f:json.loads(f.read_text('utf8'))
META=read(HERE/'manifest.json')
LET='ABC'
PALETTE=[BLUE,CYAN,GOLD]
def ramp(u,a=0,b=1):
    return clamp((u-a)/(b-a))
def txt(c,x,y,s,size=40,col=WHITE,w=1400,a=1,align='center'):
    c.text(x,y,s,size,col,align,limit=w,a=a)
def group(c,x,y,title,detail,col=CYAN,u=1,width=600):
    txt(c,x,y,title,51,col,width,u)
    txt(c,x,y+80,detail,34,LIGHT,width,u)
def arrow(c,a,b,col,u,r=0):
    x,y=a
    X,Y=b
    angle=math.atan2(Y-y,X-x)
    d,e=math.cos(angle)*r,math.sin(angle)*r
    c.arrow(x+d,y+e,X-d,Y-e,col,4,.67)
    pos=clamp(u)
    c.bead(lerp(x+d,X-d,pos),lerp(y+e,Y-e,pos),col,10)
def node(c,x,y,title,col=CYAN,r=56):
    c.disk(x,y,r,col,.085)
    c.disk(x,y,r,col,1,3)
    txt(c,x,y,title,r*.72,WHITE,2*r-6)
def triangle(c,x,y,u,reverse=False,z=2,r=240,show=True):
    pts=[(x-r,y+r*.6),(x,y-r*.75),(x+r,y+r*.6)]
    for j in range(3):
        c.line(*pts[j-1],*pts[j],GRID,4)
    edges=model.EDGES[::-1] if reverse else model.EDGES
    k=min(8,int(9*u))
    i,j=edges[k]
    arrow(c,pts[i],pts[j],GOLD if reverse else CYAN,9*u-k,60)
    for b,pt in enumerate(pts):node(c,*pt,LET[b],WHITE if b in (i,j) else MUTE)
    if show:txt(c,x,y+r*.60+125,f'{k+1} / 9     {LET[i]} → {LET[j]}     {z}¢',42,GOLD if reverse else CYAN)
def track(c,pts,u,col=CYAN,width=6,dashed=False):
    n=max(1,min(len(pts),round(u*(len(pts)-1))+1))
    if dashed:c.c.set_dash([17,12])
    if n>1:c.poly(pts[:n],col,width)
    if dashed:c.c.set_dash([])
    c.bead(*pts[n-1],col,9)
    return n-1
def row(c,y,k,values,colors=(CYAN,GOLD,LIGHT),xs=(640,1060,1460),a=1):
    txt(c,335,y,k,44,WHITE,340,a)
    for x,val,col in zip(xs,values,colors):txt(c,x,y,val,47,col,365,a)
def ribbon(c,y,titles,active):
    for i,s in enumerate(titles):
        x=960+(i-(len(titles)-1)/2)*177
        color=CYAN if i<active else MUTE
        txt(c,x,y,s,36,color)
        if i<=active<i+1:c.line(x-55,y+41,x+55,y+41,CYAN,5)
def schedule(c,y,u,reverse=False):
    edges=model.EDGES[::-1] if reverse else model.EDGES
    ribbon(c,y,[LET[i]+' → '+LET[j] for i,j in edges],9*u)
@lru_cache(None)
def run(back=False,z=.02):
    return model.triangle(back,z,60)
def signed(c,rev,u,left,mid,width,height,z=.02,fill=0,scale=1,labels=True):
    d=run(rev,z)
    X,A=d['X'][:,1],d['A'][:,1]
    color=GOLD if rev else CYAN
    pts=np.column_stack([left+width*A/(6*scale*z),mid-height*X/(scale*z)])
    c.line(left-16,mid,left+width+24,mid,MUTE,2)
    c.line(left,mid-height-40,left,mid+height+38,GRID,3)
    for n in range(1,7):
        x=left+width*n/6
        c.line(x,mid-height-15,x,mid+height+15,GRID,1,.65,(5,10))
    txt(c,left-34,mid,'0',30,MUTE)
    if fill>0:
        for m in range(9):
            sub=pts[m*60:m*60+61]
            if abs(sub[0,0]-sub[-1,0])<1:continue
            f=ramp(fill*9-m)
            p=sub[:1+int(f*60)]
            if len(p)>1:
                tone=CYAN if sub[:,1].mean()<mid else GOLD
                c.poly([(p[0,0],mid),*p,(p[-1,0],mid)],tone,a=.29,fill=True)
                if f>.6:txt(c,sub[30,0],mid+(.21 if tone==GOLD else -.21)*height/scale,'+' if tone==CYAN else '−',29,tone)
    k=track(c,pts,u,color,6,rev)
    if labels:
        txt(c,left-33,mid-height,f'+{100*z*scale:g}¢',29,MUTE,90,align='right')
        txt(c,left-33,mid+height,f'−{100*z*scale:g}¢',29,MUTE,90,align='right')
        txt(c,left+width*.5,mid+height+73,f'Gross activity of B     0 to {600*z*scale:g}¢',32,MUTE)
    return k
def ep3(c,j,u):
    if j==0:
        f=ramp(u,.09,.89)
        triangle(c,510,490,f)
        group(c,1320,366,'One transfer at a time','Three assets   ·   2¢ each   ·   p = K = 1',CYAN,1,790)
        txt(c,1320,579,'Net purchases of B',37,MUTE)
        x=run()['X'][round(540*f),1]*100
        txt(c,1320,678,f'{x:+.2f}¢' if x else '0¢',69,WHITE)
    elif j in (1,2):
        f=ramp(u,.03,.93) if j==1 else 1
        k=signed(c,False,f,220,506,960,196,fill=0 if j==1 else ramp(u,.12,.78))
        txt(c,700,230,'Net purchases of B',40,CYAN)
        if j==1:
            group(c,1510,330,'Buy  ↑       Sell  ↓','Idle legs leave both axes fixed.',BLUE)
            for q,v in enumerate(['A','X']):
                txt(c,1510,578+100*q,f"{'Activity' if not q else 'Balance'}     {100*run()[v][k,1]:.2f}¢",43,WHITE)
        else:
            eq(c,1510,336,'trap',48,WHITE,limit=567)
            group(c,1510,496,'z = 2¢','Positive area exceeds negative area.',CYAN,ease(u/.32),590)
            eq(c,1510,714,'terms',52,CYAN,ease((u-.65)/.17),590)
    elif j==3:
        for side,x in enumerate([170,1080]):
            txt(c,x+330,240,'Reverse   ·   B' if side else 'Forward   ·   B',42,GOLD if side else CYAN)
            f=ramp(u,.015,.39) if side else 1
            signed(c,bool(side),f,x,458,660,130,fill=f)
            eq(c,x+330,738,'areaReverse' if side else 'areaForward',48,GOLD if side else CYAN,ease((u-.25)/.1),680)
        eq(c,960,858,'small',47,WHITE,ease((u-.55)/.15))
    else:
        txt(c,960,236,'Forward order   ·   B   ·   log basis points',40,WHITE)
        for col,x,title in [(MUTE,370,'Trade size'),(CYAN,792,'Leading term'),(BLUE,1220,'Computed loss'),(MUTE,1590,'Gap')]:
            txt(c,x,360,title,36,col)
        for n,z in enumerate([.02,.01,.005]):
            d=run(False,z)
            lead=d['area'][-1,1]*10000
            real=d['bp'][-1,1]
            y=471+104*n
            a=1 if not n else ease((u-.59-.095*n)/.11)
            for m,(x,v,col) in enumerate(zip([370,792,1220,1590],[f'{100*z:g}¢',f'{lead:.2f}',f'{real:.3f}' if n else f'{real:.2f}',f'{lead-real:.3f}'],[WHITE,CYAN,BLUE,MUTE])):
                txt(c,x,y,v,50,col,340,a if m<2 else a*ease((u-.27)/.11))
            c.line(221,y+55,1699,y+55,GRID,2,a)
        eq(c,960,832,'four',41,CYAN)


@lru_cache(maxsize=10)
def png(frame):
    return cairo.ImageSurface.create_from_png(str(B/'columns'/f'{frame:04d}.png'))
def bars(c,frame,x=240,y=200,s=1):
    c.c.save()
    c.c.translate(x,y)
    c.c.scale(s,s)
    c.c.set_source_surface(png(frame),0,0)
    c.c.get_source().set_filter(cairo.FILTER_BEST)
    c.c.paint()
    c.c.restore()
def concepts(c,labels,u,loop=False):
    p=[360,960,1560]
    for n in range(2):
        a=ramp(2*u-n)
        if a>0:arrow(c,(p[n]+125,470),(p[n+1]-125,470),CYAN if not n else GOLD,a)
    for n,(x,s,col) in enumerate(zip(p,labels,[CYAN,LIGHT,GOLD])):
        node(c,x,470,str(n+1),col,94)
        txt(c,x,666,s,44,col,536)
    if loop:
        pts=[(1560,374),(1560,296),(360,296),(360,374)]
        c.poly(pts,BLUE,3,ease((u-.55)/.2))
        c.arrow(360,318,360,374,BLUE,3,ease((u-.55)/.2))
        txt(c,960,256,'Price feedback',32,BLUE,500,ease((u-.55)/.2))
def ep0(c,j,u):
    if j<4:txt(c,960,855,'Conceptual illustration',31,MUTE)
    if j==0:
        concepts(c,['Private signal','Observed trade','Revised beliefs'],ramp(u,.21,.91))
        for n in range(7):
            x=318+14*n
            c.disk(x,309+8*math.sin(n+u*8),4,CYAN)
            if u>.65:c.disk(x+1200,309+8*math.sin(n+u*8),4,GOLD,ease((u-.65)/.25))
    elif j==1:concepts(c,['Hedge orders','Market prices','Investor response'],ramp(u,.06,.82),True)
    elif j==2:
        txt(c,560,288,'Available liquidity',42)
        f=ramp(u,.14,.38)-ease((u-.39)/.47)
        for i in range(7):
            y=384+57*i
            c.rect(230,y,536+i*23,31,GRID,.55)
            c.rect(230,y,(536+i*23)*(1-(.82-.079*i)*f),31,CYAN if i<4 else BLUE)
        group(c,1360,455,'Trade' if u<.42 else 'Recovery','Liquidity affects execution cost.',GOLD,1,775)
        txt(c,1360,688,'Schematic order book',32,MUTE)
    elif j==3:
        c.line(180,694,900,694,GRID,3)
        pts=[(180+710*t,694-326*min(2*t,2-2*t)) for t in np.linspace(0,1,240)]
        track(c,pts,ramp(u,.035,.72))
        txt(c,535,765,'Initial holdings restored',34,LIGHT,680,ease((u-.52)/.17))
        txt(c,535,294,'Change in shares',42)
        txt(c,1370,378,'Impact and decay',50,GOLD)
        eq(c,1370,551,'expect',62,WHITE,ease((u-.37)/.28),695)
    else:
        f=ramp(u,.08,.74)
        triangle(c,460,480,f)
        d=run()
        txt(c,1310,305,'Fixed benchmarks   ·   2¢ transfers',37)
        for k,s in enumerate(LET):
            v=d['X'][round(f*540),k]*100
            y=439+96*k
            txt(c,1010,y,s,39,LIGHT)
            c.line(1310,y-28,1310,y+28,MUTE)
            c.rect(1310,y-13,v*61,26,PALETTE[k])
            txt(c,1620,y,(f'{v:+.2f}¢' if v else '0¢'),41,PALETTE[k])
        eq(c,1310,773,'close',49,WHITE,ease((u-.63)/.1),750)
def ep1(c,j,u):
    if j==0:
        if u<.39:
            concepts(c,['Trade','Information','Beliefs'],u/.39)
            txt(c,960,820,'Conceptual illustration',30,MUTE)
        else:
            f=ramp(u,.39,.98)
            triangle(c,486,492,f/9*.999,False,20)
            group(c,1325,376,'Sell A    →    Buy B','An equal 20¢ on each side',CYAN)
            txt(c,1325,635,'Starting prices    1    /    1    /    1',46,WHITE)
    elif j==1:
        d=flow_curves.overlap(False,.2)
        f=ramp(u,.025,.81)
        k=round(f*2160)
        schedule(c,286,f)
        for n,z in enumerate(d['orders'][k]):
            c.rect(960+(n-4)*177-56,342,112*float(z/.2),6,CYAN)
        row(c,428,'Asset',['Buys','Sales','Net buys'])
        for i,s in enumerate(LET):
            x,a=d['X'][k,i],d['A'][k,i]
            row(c,535+i*110,s,[f'{50*(a+x):.1f}¢',f'{50*(a-x):.1f}¢',f'{100*x if abs(x)>1e-9 else 0:.1f}¢'])
        txt(c,960,855,'20¢ per order   ·   Forward   ·   Normalized execution time',30,MUTE)
    elif j==2:
        f=ramp(u,.23,.79)
        for i,s in enumerate(LET):
            y=380+i*193
            txt(c,140,y,s,47,PALETTE[i])
            c.line(246,y,996,y,MUTE,2)
            for rev,col,x in [(False,CYAN,1225),(True,GOLD,1547)]:
                d=flow_curves.overlap(rev,.2)
                pts=np.column_stack([np.linspace(246,996,541),y-305*d['y'][::4,i]])
                if rev and f==0:continue
                track(c,pts,f if rev else 1,col,5,rev)
                txt(c,x,y,f"{100*d['y'][-1,i]:+.2f}%",48,col,260,ease((f-.8)/.2) if rev else 1)
        for x,s,col in [(610,'Relative to the benchmark',LIGHT),(1225,'Forward',CYAN),(1547,'Reverse',GOLD)]:
            txt(c,x,230,s,35,col)
        txt(c,960,891,'Simple returns    /    Net buys at the close    0¢ for A, B and C',31,MUTE)
    elif j==3:
        if u<.48:
            txt(c,960,285,'Same dollar balance   ·   B',42,LIGHT)
            for rev,x in [(False,535),(True,1385)]:
                d=flow_curves.overlap(rev,.2)
                value=100*d['y'][-1,1]
                y=532-value*88
                c.line(x-308,532,x+308,532,MUTE)
                c.rect(x-60,532,120,(y-532)*ease(u/.28),GOLD if rev else CYAN)
                txt(c,x,786,('Reverse' if rev else 'Forward')+f'    {value:+.2f}%',43,GOLD if rev else CYAN)
        else:
            bars(c,191,252,195)
            txt(c,960,322,'Analytical result   ·   Ten assets   ·   p = 0   ·   No bands',40)
            eq(c,960,464,'half',40,LIGHT)
            txt(c,960,836,'All ten finish at half    /    Numerical replay    K = 1/75',32,CYAN)
    else:
        concepts(c,['Fixed trading rules','Feasible paths','Reachable losses'],ramp(u,.03,.76))
        txt(c,960,808,'A probability model would also describe how traders choose paths.',35,MUTE,1550)
def ep2(c,j,u):
    z=.20
    d=run(False,z)
    h=d['price'][60,1]
    end=d['price'][120,1]
    if j<=2:
        f=ramp(u,.19,.8) if j==0 else 1
        g=(ramp(u,.06,.9) if j==1 else int(j>1))
        k=ramp(u,.01,.84) if j==2 else 0
        xlabel=['Sell A    →    Buy B','Pause','Sell B    →    Buy C']
        py=lambda x:685-(x-1)*1960
        for y in [.95,1,1.1,1.2]:
            c.line(208,py(y),1137,py(y),MUTE if y==1 else GRID)
            txt(c,137,py(y),f'{y:g}',32,LIGHT)
        txt(c,197,224,'Price of B',35,WHITE,350,align='left')
        points=[]
        for i,(x,X,progress,col) in enumerate([(221,555,f,CYAN),(555,786,g,BLUE),(786,1120,k,GOLD)]):
            if i>j:break
            ix=[slice(0,61),None,slice(60,121)][i]
            v=np.full(61,h) if i==1 else d['price'][ix,1]
            ab=(np.linspace(0,1,61) if i==1 else flow_curves.timed_leg(z,60))
            pts=np.column_stack([x+(X-x)*ab,py(v)])
            n=track(c,pts,progress,col)
            txt(c,(x+X)/2,850,xlabel[i],30,col,325)
        p=v[n]
        txt(c,1490,305,'Price ratio',34,MUTE)
        txt(c,1490,397,f'{p:.4f}',65,WHITE)
        eq(c,1490,536,['buy','still','sell'][j],46,CYAN,limit=596)
        if j==1:
            txt(c,1490,686,'Elapsed time',33,LIGHT)
            c.line(1260,754,1720,754,GRID,5)
            c.bead(1260+460*g,754,BLUE,12)
        else:
            txt(c,1490,690,'Recovery pulls '+('down' if p>1 else 'up' if p<1 else 'toward 1'),37,GOLD,570)
            txt(c,1490,765,f'{n*z*100/60:.1f}¢   /   20¢ traded',34,LIGHT)
            if abs(py(p)-685)>30:
                c.arrow(pts[n,0]+26,py(p),pts[n,0]+26,685,GOLD,3,.9)
    elif j==3:
        group(c,511,349,'Dollar balance    0¢','20¢ purchased    /    20¢ sold',CYAN)
        eq(c,511,546,'value',48,WHITE,limit=675)
        txt(c,511,696,f'{100*(end-1):.1f}%'.replace('-','−'),71,GOLD)
        c.line(941,254,941,785,GRID)
        a=ease((u-.22)/.21)
        eq(c,1375,325,'holding',48,WHITE,a,728)
        bought=.5*math.log(2*math.exp(z)-1)
        sold=math.expm1(z)/(2-math.exp(-z))
        for m,(val,col,label) in enumerate([(bought,CYAN,'Bought'),(sold,GOLD,'Sold')]):
            txt(c,1380,486+156*m,f'{label}    {val:.4f} shares',38,col,730,a)
            c.rect(1090,545+156*m,2900*val*a,16,col)
        txt(c,1380,805,f'Net shares    {bought-sold:.4f}'.replace('-','−'),35,WHITE,700,a)
    else:
        group(c,960,294,'What if the holdings also return?','Start at the benchmark. Allow no external cash flows.',BLUE,1,1480)
        eq(c,960,569,'roundCost',74,CYAN,ease((u-.18)/.2))
        txt(c,960,772,'The net execution cost is nonnegative.',46,LIGHT,1590,ease((u-.5)/.2))


def ep4(c,j,u):
    if j==0:
        if u<.39:
            concepts(c,['Capital constraint','Forced sales','Shared holdings'],u/.39)
            txt(c,960,832,'Conceptual illustration   ·   Fire-sale transmission',33,MUTE)
        else:
            bars(c,1,265,245,.955)
            for n,d,col in [(1,.5,CYAN),(2,.7,GOLD)]:
                y=245+.955*(582-(1-d)*164)
                c.line(260,y,1630,y,col,3,ease((u-.28*n)/.15),(14,10))
                txt(c,1744,y,f'−{100*d:g}%',30,col,150,ease((u-.28*n)/.15))
            txt(c,960,336,'Ten prices   ·   p = 0   ·   No price bands',43)
            txt(c,960,437,'Each sale funds an equal purchase. Dashed lines mark targets.',33,MUTE)
    elif j==1:
        for n in range(10):
            x=260+158*n
            c.rect(x,290,65,128,CYAN,.8)
            f=ease((u-.16-.016*n)/.27)
            c.rect(x-31*f,290,127*f,128,BLUE,f)
        eq(c,960,531,'sum',48,WHITE)
        eq(c,960,676,'cancel',52,WHITE,ease((u-.28)/.2))
        eq(c,960,826,'cancelled',49,CYAN,ease((u-.59)/.17))
    elif j==2:
        x0,y0=206,746
        px=lambda d:x0+846*d
        py=lambda q:y0-201*q
        c.line(x0,237,x0,y0,MUTE)
        c.line(x0,y0,px(1),y0,MUTE)
        pts=[(px(d),py(10*(1-d)**2)) for d in np.linspace(.5,1,251)]
        track(c,pts,ramp(u,0,.78),GOLD)
        for d in [0,.5,.7,1]:txt(c,px(d),802,f'{100*d:g}%',30,LIGHT)
        c.line(x0,py(1),px(1),py(1),CYAN,3)
        txt(c,400,py(1)-48,'Floor    Q = 1',38,CYAN)
        txt(c,307,276,'Q ceiling',35,GOLD)
        txt(c,613,862,'Common decline',32,MUTE)
        c.line(px(.7),py(.9),px(.7),y0,PINK,3,ease((u-.52)/.2),(12,8))
        c.bead(px(.7),py(.9),PINK,10,ease((u-.55)/.18))
        eq(c,1455,384,'force',48,CYAN,limit=726)
        eq(c,1455,558,'ceiling',49,WHITE,ease((u-.21)/.16),704)
        eq(c,1455,737,'excluded',48,PINK,ease((u-.55)/.15),710)
    elif j==3:
        bars(c,1+round(190*ramp(u,.025,.86)),134,180,.69)
        eq(c,1428,340,'radial',44,CYAN,limit=730)
        txt(c,1437,477,'Rotate the largest weight.',37,WHITE,710)
        txt(c,1437,558,'Equalize accumulated recovery.',37,WHITE,710,ease((u-.25)/.17))
        txt(c,634,656,'Numerical replay     K = 1/75     M = 6,000',32,MUTE)
        c.line(260,711,1660,711)
        txt(c,559,812,'Analytical construction',39,GOLD)
        eq(c,1250,809,'half',43,WHITE,limit=780)
    else:
        bars(c,192+round(106*ramp(u,.01,.74)),100,219,.722)
        eq(c,1468,324,'limit',50,CYAN,limit=645)
        group(c,1468,486,'9 of 10','Positive along every path',CYAN,1,680)
        txt(c,618,713,'Numerical replay    q = 0.01    K = 0.002',33,LIGHT)
        txt(c,559,815,'Analytical construction',36,GOLD)
        eq(c,1257,811,'nine',43,WHITE,limit=736)

def network(c,x,y,edges,n,positive):
    pts=[(x-120,y+83),(x+120,y+83),(x,y-114),(x+148,y-119)]
    if n==2:pts=[(x-120,y),(x+120,y)]
    for i,k in edges:
        a,b=pts[i],pts[k]
        angle=math.atan2(b[1]-a[1],b[0]-a[0])
        X,Y=39*math.cos(angle),39*math.sin(angle)
        c.line(a[0]+X,a[1]+Y,b[0]-X,b[1]-Y,LIGHT,5)
    for i in range(n):
        col=CYAN if positive else GOLD
        node(c,*pts[i],LET[i] if i<3 else 'D',col,39)
def ep5(c,j,u):
    if j<2:
        if j==0:
            triangle(c,452,486,.9999 if u>.62 else ramp(u,0,.62),z=2)
            group(c,1320,394,'Double each transfer','2¢ per trade    →    4¢ per trade',CYAN,1,788)
            txt(c,1320,636,'Paired turnover    18¢    →    36¢',40,GOLD,829,ease((u-.4)/.21))
        else:
            factor=1+ease((u-.03)/.48)
            signed(c,False,1,213,511,911,209,z=.02*factor,fill=1,scale=2/factor)
            txt(c,638,228,'Net purchases of B',38,LIGHT)
            scale=f'{factor:.2f}' if factor>=2 or factor<1.995 else '<2.00'
            group(c,1476,345,scale+'×  turnover',f'{factor**2:.2f}×  signed area',CYAN,1,670)
            eq(c,1470,598,'scale',43,WHITE,ease((u-.25)/.23),647)
            txt(c,1470,750,'Loss is quadratic to leading order.',35,MUTE,676,ease((u-.56)/.2))
    elif j==2:
        pair=[(0,1)]
        chain=pair+[(1,2)]
        tri=chain+[(2,0)]
        for n,(name,edges,size,yes) in enumerate([('Pair',pair,2,False),('Chain',chain,3,True),('Triangle',tri,3,True),('Isolated asset',tri,4,False)]):
            x=300+437*n
            txt(c,x,277,name,38)
            network(c,x,482,edges,size,yes)
            txt(c,x,697,'Positive' if yes else 'Zero',42,CYAN if yes else GOLD,357,ease((u-.11-.133*n)/.17))
        txt(c,960,834,'Positive area for every asset exactly when each component has at least three vertices.',38,LIGHT,1660,ease((u-.47)/.24))
    elif j==3:
        if u<.34:
            group(c,444,449,'Order size','Empirical input',BLUE)
            arrow(c,(754,480),(1166,480),MUTE,ramp(u,0,.29))
            group(c,1476,449,'Price impact','Measured response',GOLD)
            txt(c,960,790,'Further reading   ·   Empirical relationship   ·   Conceptual illustration',31,MUTE)
        else:
            x=lambda q:223+702*q/4
            y=lambda v:763-211*v
            c.line(x(0),y(0),x(4.3),y(0),MUTE)
            c.line(x(0),y(0),x(0),y(2.27),MUTE)
            txt(c,581,237,'Relative minimum turnover',37)
            pts=[(x(q),y(math.sqrt(q))) for q in np.linspace(0,4,401)]
            track(c,pts,ramp(u,.34,.9))
            for q in [1,4]:
                c.line(x(q),y(0),x(q),y(math.sqrt(q)),GRID,2,1,(9,9))
                txt(c,x(q),y(0)+42,f'{q}×',30,MUTE)
                txt(c,x(q),y(math.sqrt(q))-49,f'{math.sqrt(q):g}×',40,CYAN)
            txt(c,572,867,'Relative loss target',33,LIGHT)
            eq(c,1421,441,'capacity',53,CYAN,limit=765)
            txt(c,1421,572,'Small targets   ·   Positive area capacity',35,CYAN,781)
            txt(c,1421,661,'No binding intermediate price equalities',34,WHITE,800)
            txt(c,1421,715,'or session rules',34,WHITE,800)
    else:
        c.line(171,510,897,510,GRID)
        for n,(col,sgn) in enumerate([(CYAN,1),(GOLD,-1)]):
            pts=[(213+632*t,510-sgn*362*min(t,1-t)) for t in np.linspace(0,1,241)]
            track(c,pts,ramp(u,0,.54),col,6,bool(n))
            txt(c,525,510-sgn*80,'+' if not n else '−',55,col)
        txt(c,522,766,'One pair   ·   Gross activity',32,MUTE)
        txt(c,531,263,'Opposite areas on one clock',34,LIGHT)
        eq(c,1344,389,'cubic',48,CYAN,limit=790)
        eq(c,1344,554,'quartic',48,GOLD,ease((u-.35)/.22),790)
        txt(c,1344,713,'Turnover needed for a small loss',36,LIGHT,775)


def unequal(eps):
    # Exact leg propagator of paper/verify_manuscript.py, check_heterogeneous_calendar.
    r=np.array([2.,.5])
    b=np.mean(np.exp(-r))
    y=np.zeros(2)
    t=0.
    for j,m in enumerate([-eps,(1+b)*eps,-b*eps]):
        y*=np.exp(-r*(j-t))
        rate=r+.7*abs(m)/.25
        y=y*np.exp(-rate*.25)+np.array([m,-m])/.25*(-np.expm1(-rate*.25))/rate
        t=j+.25
    return 2*(1+b)*eps,-np.log1p(y*np.exp(-r*(3.5-t)))
def ep6(c,j,u):
    if j in (0,1):
        if j==0 and u<.39:
            concepts(c,['Trade','Recovery','Execution cost'],u/.39)
            txt(c,960,814,'Conceptual illustration   ·   Liquidity after a trade',34,MUTE)
            return
        h=run(False,.2)['price'][60,1]-1
        txt(c,584,254,'Price above the benchmark',41)
        px=lambda t:210+t*280
        py=lambda v:756-v*2000
        c.line(px(0),py(0),px(3),py(0),MUTE)
        c.line(px(0),py(0),px(0),302,MUTE)
        for y in [0,.1,.2]:
            txt(c,137,py(y),f'{y:.1f}',30,MUTE)
            c.line(px(0),py(y),px(3),py(y),GRID,2)
        if not j:
            pts=[(px(3*t),py(-math.expm1(-.2*t))) for t in np.linspace(0,1,222)]
            track(c,pts,ramp(u,.4,.85))
            group(c,1438,407,'A 20¢ purchase','Starting at the benchmark',CYAN)
            eq(c,1438,668,'buy',51,LIGHT)
            txt(c,615,822,'Purchase progress',34,MUTE)
        else:
            f=ramp(u,.02,.88)
            for r,col in [(0,CYAN),(1,GOLD)]:
                pts=[(px(t),py(h*math.exp(-r*t))) for t in np.linspace(0,3,225)]
                track(c,pts,f,col,6,bool(r))
            txt(c,630,832,'Time during pause    0 to 3',34,LIGHT)
            for k,key in enumerate(['pause','decay']):
                txt(c,1460,343+k*236,['Activity alone','Calendar rate    1'][k],35,MUTE)
                eq(c,1460,445+236*k,key,51,[CYAN,GOLD][k])
            eq(c,1460,817,'hybrid',39,WHITE,limit=730)
    elif j==2:
        triangle(c,481,501,ramp(u,.14,.89),z=2,show=False)
        txt(c,482,787,'Nine equal transfers per triangle',35,LIGHT)
        txt(c,482,850,'Constant rate   ·   Unit total per block',33,MUTE)
        txt(c,1363,862,'Calendar term at second order',34,LIGHT,784)
        group(c,1363,324,'One common rate','Every vertex belongs to a triangle.',CYAN,1,792)
        eq(c,1363,562,'clock',45,WHITE,ease((u-.35)/.16),813)
        eq(c,1363,758,'triangle',47,CYAN,ease((u-.61)/.16),827)
    elif j==3:
        for k in range(3):
            x=285+k*286
            pts=run(False,1/9)
            ab=pts['A'][:,k]
            v=pts['X'][:,k]
            c.line(x-122,448,x+122,448,GRID)
            track(c,np.column_stack([x-120+360*ab,448-1000*v]),ramp(u,.02,.52),PALETTE[k],4)
            txt(c,x,665,LET[k]+'    +1/81',34,PALETTE[k])
        txt(c,575,250,'Signed areas   ·   One triangle',37)
        eq(c,1448,411,'robust',54,CYAN,ease((u-.12)/.24),724)
        txt(c,1448,564,'Small targets   ·   Full coverage',36,WHITE)
        txt(c,1448,656,'Common finite calendar rate',33,MUTE)
        txt(c,960,813,'Join the closed triangle patterns   ·   Positive horizon, inventory and rate caps',32,LIGHT,1610)
    else:
        eq(c,960,270,'unequal',43,LIGHT)
        txt(c,960,374,'Loss divided by turnover   ·   Two-asset example',41,WHITE)
        for x,s in zip([460,956,1447],['Turnover','Asset 1','Asset 2']):txt(c,x,470,s,34,MUTE)
        for k,e in enumerate([1e-5,1e-6,1e-7]):
            M,L=unequal(e)
            assert min(L)>0
            a=ease((u-.04-.158*k)/.14)
            for x,s,col in zip([460,956,1447],[f'{M:.3g}',*(f'{t/M:.6f}' for t in L)],[WHITE,CYAN,GOLD]):
                txt(c,x,555+k*82,s,40,col,400,a)
        eq(c,960,827,'higher',43,LIGHT,ease((u-.46)/.2))
def ep7(c,j,u):
    d=run()
    if not j:
        if u<.39:
            concepts(c,['Given trade','Execution cost','Risk'],u/.39)
            txt(c,960,828,'Conceptual illustration   ·   Optimal execution',32,MUTE)
        else:
            group(c,960,305,'Three assets   ·   Two conditions','At least two log basis points of loss on every asset',CYAN,1,1500)
            eq(c,960,541,'target',60,WHITE)
            for i,s in enumerate(LET):node(c,670+i*290,741,s,PALETTE[i])
    elif j==1:
        p=min(480,round(480*ramp(u,.015,.33)))
        schedule(c,275,p/540)
        txt(c,960,394,'Net purchases   ·   2¢ per transfer',36,LIGHT)
        c.line(265,610,1655,610,MUTE)
        for k,s in enumerate(LET):
            x=472+488*k
            val=d['X'][p,k]*100
            c.rect(x-48,610,96,-val*66,PALETTE[k],.87)
            txt(c,x,827,s+'     '+(f'{val:+.2f}¢' if val else '0¢'),43,PALETTE[k])
    elif j==2:
        group(c,960,314,'Total absolute imbalance    4¢','One cent transferred can remove at most two cents of imbalance.',CYAN,1,1570)
        eq(c,960,574,'closure',60,LIGHT,ease((u-.14)/.22))
        eq(c,960,777,'lower',65,GOLD,ease((u-.59)/.16))
    elif j==3:
        f=ramp(u,.075,.54)
        node(c,478,362,'B')
        node(c,1446,362,'C',GOLD)
        arrow(c,(478,362),(1446,362),CYAN,f,70)
        txt(c,960,282,'One paired transfer   ·   2¢',35,LIGHT)
        row(c,527,'Asset',['A','B','C'])
        k=480+round(f*60)
        row(c,638,'Balance',[f'{x*100:+.2f}¢' if x else '0¢' for x in d['X'][k]])
        row(c,752,'Log loss',[f'{x:.2f} bp' for x in d['bp'][k]])
        txt(c,960,861,'All three losses exceed the target.',38,CYAN,1410,ease((u-.57)/.19))
    else:
        dist=model.distance()
        c.line(970,270,970,805,GRID,2)
        for k,name,x,key in [(8,'After eight',522,'both'),(9,'After nine',1400,'zeros')]:
            a=ease((u-.65)/.16) if k==9 else 1
            txt(c,x,317,name,54,WHITE,614,a)
            eq(c,x,498,key,57,CYAN,a,765)
            for l,(field,title) in enumerate([('lower','Lower bound'),('upper','Feasible upper bound')]):
                txt(c,x,657+92*l,title+f"     {dist[k][field]*100:g}¢",36,[GOLD,BLUE][l],745,a)
@lru_cache(None)
def second_session():
    path=global_paths.rolling()
    cycle=path['amounts'][-5:]
    assert np.allclose(cycle,[1/25]*5,atol=0,rtol=0)
    sale=path['day2_amount']
    return sale/(sale+sum(cycle)),cycle

def ep8(c,j,u):
    if not j:
        if u<.39:
            concepts(c,['Tokyo exchange','Price limits','Empirical study'],u/.39)
            txt(c,960,833,'Further reading   ·   Conceptual illustration',34,MUTE)
        else:
            for v,col in [(1.25,GOLD),(1,LIGHT),(.75,CYAN)]:
                y=536-(v-1)*812
                c.line(216,y,1090,y,col,4)
                txt(c,121,y,f'{100*v:g}%',34,col)
            txt(c,642,472,'Previous close',35,LIGHT)
            txt(c,649,824,'Hypothetical rolling limits',34,MUTE)
            group(c,1446,435,'Ten assets','Complete graph   ·   p = 0   ·   K = 2',CYAN,1,705)
            txt(c,1446,678,'Two sessions of 20 time units',33,LIGHT,696)
    elif j==1:
        split,cycle=second_session()
        # Hold the two closing levels long enough to read them, then follow the five actual legs.
        time2=split*ramp(u,.435,.61)+(1-split)*ramp(u,.63,.963)
        frame=299+round(166*ramp(u,.013,.333)+144*time2)
        bars(c,frame,115,219,.76)
        txt(c,397,739,'Five targets',37,CYAN)
        txt(c,942,739,'Five compensators',36,GOLD)
        if u<.63:
            group(c,1495,331,'Five pairs','Nine excursions per pair',CYAN)
            eq(c,1495,562,'days',41,WHITE,ease((u-.2)/.18),612)
            txt(c,1495,710,'75%    →    56.25%',44,CYAN,614,ease((u-.45)/.12))
        else:
            txt(c,1495,256,'Compensator cycle',40,GOLD,580)
            pts=[(1495+184*math.sin(2*math.pi*k/5),532-180*math.cos(2*math.pi*k/5)) for k in range(5)]
            progress=5*ramp(u,.63,.963)
            for k,(x,y) in enumerate(pts):
                arrow(c,(x,y),pts[(k+1)%5],GOLD if k<=progress else GRID,progress-k,47)
                node(c,x,y,'Y'+str(k+1),GOLD,41)
            txt(c,1495,535,f'{100*cycle[0]:.0f}¢ per leg',33,WHITE,191)
            txt(c,1495,788,'Five transfers in sequence',34,LIGHT,555)
        txt(c,960,860,'Floating-point replay of the interval-checked example',31,MUTE)
    elif j==2:
        y=lambda v:816-(v-.50)*1040
        for val,col,word in [(1,LIGHT,'Benchmark'),(.9375,GOLD,'New ceiling'),(.75,BLUE,'First floor'),(.5625,CYAN,'Next floor')]:
            c.line(368,y(val),931,y(val),col,3)
            txt(c,192,y(val),word,29,col,305)
            txt(c,1046,y(val),f'{val:g}',32,col)
        c.rect(368,y(.9375),563,y(.5625)-y(.9375),GOLD,.085*ease((u-.16)/.22))
        eq(c,1508,359,'bandcap',42,GOLD,ease((u-.09)/.26),656)
        txt(c,1508,555,'All ten below the benchmark',35,WHITE,665,ease((u-.29)/.16))
        txt(c,1508,694,'Q cannot decrease.',45,CYAN,620,ease((u-.5)/.16))
        txt(c,960,871,'Hypothetical first close at the floor for all ten assets',32,MUTE)
    elif j==3:
        eq(c,960,319,'bracket',67,WHITE)
        for k in range(6):
            x=256+281*k
            col=CYAN if not k else PINK if k==5 else GOLD
            y=542
            node(c,x,y,str(5+k),col,69)
            txt(c,x,702,'Reached' if not k else 'Excluded' if k==5 else 'Open',34,col,269,ease((u-.045*k)/.15))
        txt(c,960,830,'Same assets at both lower closes   ·   Finite resources, no additional fixed budget',34,LIGHT,1725)
    else:
        for k,(x,y) in enumerate([('Construction','Which paths reach the target?'),('Bound','Which losses are impossible?'),('Distance','How much trading remains?')]):
            a=ease((u-.156*k)/.13)
            txt(c,507,306+158*k,x,51,[CYAN,GOLD,BLUE][k],561,a)
            txt(c,1216,306+158*k,y,44,WHITE,896,a)
            c.line(232,380+158*k,1688,380+158*k,GRID,2,a)
        txt(c,960,802,'What determines the path traders choose?',42,LIGHT,1540,ease((u-.54)/.2))


# Measured shot boundaries, not a shared speed multiplier.
TAGS=[
['Romer (1993)','Gennotte & Leland (1990)','Obizhaeva & Wang (2013)','Gatheral (2010)','This paper   ·   §1 and Appendix A'],
['Romer (1993)   ·   Information','Nine transfers   ·   Overlapping','Numerical replay   ·   p = K = 1','A separate construction   ·   §4','This paper   ·   §1'],
['Numerical replay   ·   p = K = 1','Activity-driven recovery','Numerical replay   ·   p = K = 1','Earlier work   ·   Gatheral (2010)   ·   Round-trip costs','Share holdings restored   ·   §2'],
['Numerical replay   ·   §3','Sequential orders   ·   p = K = 1','Analytical result   ·   §3','Ordered flows   ·   Agrachev & Gamkrelidze (1979)','Numerical replay   ·   p = K = 1'],
['Fire sales   ·   Cont & Schaanning (2017)','Analytical result   ·   p = 0','Analytical result   ·   No price bands','Numerical replay   ·   K = 1/75','Separate construction   ·   §4'],
['One closed path   ·   §3','Analytical result   ·   §3','Full coverage   ·   Second order','Order size and impact   ·   Bucci et al. (2019)','Half coverage   ·   §5'],
['Obizhaeva & Wang (2013)','Two clocks   ·   §6','Constant paired rate   ·   §6','Analytical result   ·   §6','Numerical replay   ·   Two assets'],
['Execution cost and risk   ·   Almgren & Chriss (2001)','Sequential orders   ·   p = K = 1','Analytical lower bound   ·   §7','Numerical replay   ·   §7','Distance certificate   ·   §7'],
['Tokyo evidence   ·   Kim & Rhee (1997)','Interval-checked example   ·   Theorem S2.1','Analytical result   ·   Corollary B.7','Open question   ·   §S4','This paper   ·   §8']]
FINAL=['§1    /    Start with the question','§1    /    Explore the nine transfers','§2    /    Dollars and shares','§3    /    Try both orders','§4    /    Explore the bound and rolling limits','§5    /    Test a trading network','§6    /    Compare the two clocks','§7    /    Step through the transfers','§8    /    Explore the open questions']
def tag(i,j,u):
    if j==0 and i in (1,4,6,7,8) and u>=.39:
        return {1:'Fixed benchmarks   ·   Paired transfers',4:'Paired transfers   ·   §4',6:'Activity-driven model   ·   §6',7:'Remaining turnover   ·   §7',8:'Hypothetical ±25% bands   ·   §4'}[i]
    if (i,j)==(3,3) and u>.45:return 'Signed area in this model   ·   §3'
    if (i,j)==(5,3) and u>.34:return 'Loss target and minimum turnover   ·   §5'
    return TAGS[i][j]
def draw(c,i,j,u):
    c.begin()
    entry=META[i]
    txt(c,103,77,'EP'+entry['id']+'     /     '+entry['section']+'     /     '+entry['section_title'],31,CYAN,850,align='left')
    if (i,j)==(2,3) or ((i,j)==(3,3) and u<=.45):
        txt(c,1817,48,f'This model   ·   §{i}',34,CYAN,780,align='right')
        note='Round-trip costs   ·   Gatheral (2010)' if i==2 else 'Method   ·   Agrachev & Gamkrelidze (1979)'
        txt(c,1817,94,note,31,LIGHT,835,align='right')
    else:
        txt(c,1817,77,tag(i,j,u),32,LIGHT,850,align='right')
    title=entry['title'] if not j else entry['shots'][j]['heading']
    txt(c,103,156,title,62,WHITE,1690,align='left')
    for k in range(5):
        x=105+345*k
        c.line(x,976,x+322,976,GRID,3)
        if k<=j:c.line(x,976,x+322*(u if k==j else 1),976,CYAN,4)
    globals()['ep'+str(i)](c,j,u)
    if j==4:txt(c,960,916,FINAL[i],33,CYAN,1650,ease((u-.58)/.15))
    if c.overflow:raise ValueError((i,j,u,c.overflow))
    return c.frame()
