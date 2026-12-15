"""The same exact flows, curved schedules, quadratures and rolling examples as the paper project."""
import sys, math, hashlib, json
from pathlib import Path
from functools import lru_cache
import numpy as np
ROOT=Path(__file__).resolve().parent
VIDEO=ROOT.parent
REPO=VIDEO.parent
BUILD=ROOT/'build'
sys.path.insert(0,str(VIDEO))
import model, global_paths, paired_cycles, flow_curves, bounds

def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

proof=json.loads((VIDEO/'verification.json').read_text('utf8'))
assert digest(REPO/'paper/paper.tex')==proof['repository']['scientific_source_sha256']
COLUMNS=REPO/'build'/'series'/'columns'
assert digest(VIDEO/'Ten-assets.blend')==proof['assets']['Ten-assets.blend']['sha256']
z=model.Z
BIG=10*z
ORDERS=model.EDGES
CURVES=[flow_curves.overlap(r,BIG) for r in (False,True)]
LOCAL=[flow_curves.overlap(r,z) for r in (False,True)]
PER=300
PAIR=model.triangle(z=BIG,samples=PER)
SEQ=model.triangle(samples=PER)
DIST=model.distance()
HALF=global_paths.halving()
NINE=global_paths.severe()
ROLL=paired_cycles.solve()
LIMIT=bounds.ceiling(10,0)
Q70=float(bounds.budget_curve(-math.log(.30),10,0))
Q50=float(bounds.budget_curve(-math.log(.50),10,0))
FIRST=PAIR['price'][:2*PER+1,1]
BUY=.5*math.log(2*math.exp(BIG)-1)
SELL=math.expm1(BIG)/(2-math.exp(-BIG))

def radial_clock(d,n):
    # Same motion clock as market3d.tracks. Read the exact source sample
    # selected for each rendered Blender layer, including the plateau cuts.
    p=np.array(d['prices'])
    t=np.array(d['t'])
    disp=np.r_[0.,np.cumsum(abs(np.diff(p,axis=0)).max(axis=1))]
    times=np.interp(np.linspace(0,1,n),.34*t/t[-1]+.66*disp/disp[-1],t)
    samples=np.stack([np.interp(times,t,x) for x in p.T],axis=1)
    return times,samples

TIME,H=radial_clock(HALF,191)
NINE_TIME,N=radial_clock(NINE,107)
R=np.linalg.norm(H,axis=1)
W=(H/R[:,None])**2
DT=np.r_[0.,HALF['cuts'],HALF['T']]
def extensions():
    from scipy.integrate import quad
    from threshold import _bound
    import contrast
    result=[]
    for p in (.5,1.,1.5):
        for delta in (0.,math.log(2),1.,2.,4.,6.):
            v=_bound(p,delta)
            numeric=quad(lambda s:s**(-p),math.exp(-delta),1.,epsabs=1e-12,epsrel=1e-12)[0]
            assert math.isclose(v,numeric,rel_tol=1e-11,abs_tol=1e-12)
            result.append(dict(p=p,delta=delta,lower=v,quadrature=numeric))
    assert abs(_bound(1.,2*math.log(2))-_bound(1.,math.log(2))-math.log(2))<1e-13
    return dict(sale_bounds=result,same_price_states=contrast.verify())

def report():
    assert np.allclose(FIRST[-1],1-(-math.expm1(-BIG))**2,rtol=0,atol=1e-14)
    assert PAIR['X'][2*PER,1]==0 and BUY<SELL
    for d,s in [(CURVES,1),(LOCAL,1)]:
        for j,v in enumerate(d):
            assert abs(v['X'][-1]).max()<1e-13
            assert ((-1)**j*v['bp'][-1]>0).all()
        assert abs(d[0]['area'][-1]+d[1]['area'][-1]).max()<1e-11
    assert Q70<1<Q50 and math.log(2)<LIMIT<-math.log(.3)
    assert np.max(abs(H[-1]-.5))<1e-10 and HALF['ledger_max']<1e-10
    assert len(HALF['cuts'])==9 and np.all(W>=0) and np.allclose(W.sum(1),1)
    assert NINE['ledger_max']<1e-9 and min(N[-1])>0
    assert ROLL['L']==88 and abs(ROLL['X'][-1])<1e-11
    assert np.allclose(ROLL['x'][ROLL['ends'][-2:]],[.75,.5625],rtol=0,atol=1e-12)
    assert np.allclose(SEQ['X'][8*PER],[0,z,-z]) and not SEQ['X'][-1].any()
    assert DIST[8]['lower_raw']==DIST[8]['upper']==z and DIST[9]['upper']==0
    assert min(SEQ['loss'][-1])>=model.DELTA
    return dict(extensions=extensions(),pdf_sha256=digest(REPO/'paper/paper.pdf'),paper_sha256=digest(REPO/'paper/paper.tex'),scene=digest(VIDEO/'Ten-assets.blend'),
       ledger_B=dict(buy=BIG,sell=BIG,peak=FIRST[PER],end=FIRST[-1],shares_bought=BUY,shares_sold=SELL),
       overlap=[dict(amount=d['z'],returns=(d['price'][-1]-1).tolist(),log_bp=d['bp'][-1].tolist(),
                      signed_area=d['area'][-1].tolist(),net=d['X'][-1].tolist()) for d in CURVES+LOCAL],
       bound=dict(N=10,p=0,log_limit=LIMIT,Q70=Q70,Q50=Q50),
       radial=[{k:v[k] for k in ['M','K','T','terminal','ledger_max','cuts','evidence']} for v in [HALF,NINE]],
       rolling=dict(K=2,p=0,cycles=ROLL['L'],per_cycle=ROLL['J'],closes=ROLL['x'][ROLL['ends'][-2:]].tolist(),
                    net=ROLL['X'][ROLL['ends'][-2:]].tolist()),
       sequential=dict(after_eight=SEQ['X'][8*PER].tolist(),log_bp=SEQ['bp'][-1].tolist(),
                       bounds=[[x['lower_raw'],x['upper']] for x in DIST]))
if __name__=='__main__':
    data=report()
    for name in ('flow_curves','paired_cycles','bounds'):
        getattr(globals()[name], 'check' if name!='bounds' else 'review')()
    (ROOT/'model-checks.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8',newline='\n')
    print('PASS nine-order schedules, both loss constructions, rolling cycles and all ten distances')
