"""Proof figures. Normalized units throughout. See the paper map in README.md."""
import math
import numpy as np
from scipy.optimize import brentq
import paired_cycles
import global_paths
import model

def ceiling(n,p):
    assert n>=2 and p<2
    return math.log(n)/(2-p)

def budget_curve(delta,n=10,p=0):
    return n*np.exp(-(2-p)*delta)

def weight_partition():
    """Halving construction before smoothing, equations in lines 1960–66.
    This auxiliary design is NOT an executable discontinuous price path.
    """
    rho,T=.4,40.
    def residual(b):
        H=math.sqrt(1-9*b*b)+9*b
        return (H+(math.sqrt(10)-H)*math.exp(-rho*T))/math.sqrt(10)-.5
    b=brentq(residual,.06,.07,xtol=1e-15)
    a=math.sqrt(1-9*b*b)
    H=a+9*b
    D=math.sqrt(10)-H
    def cumulative(t):
        m=-np.expm1(-rho*t)/rho
        r1=H*t+D*m
        r2=H*H*t+2*H*D*m-D*D*np.expm1(-2*rho*t)/(2*rho)
        return (a-b)*((a+b)*r2-r1)
    cuts=[0.]+[brentq(lambda t:cumulative(t)-i*cumulative(T)/10,0,T)
               for i in range(1,10)]+[T]
    t=np.unique(np.r_[np.linspace(0,T,801),cuts])
    r=H+D*np.exp(-rho*t)
    w=(a-b)*r*((a+b)*r-1)
    return dict(a=a,b=b,t=t,w=w,H=H,cuts=np.array(cuts),R=r,
                masses=np.diff(cumulative(np.array(cuts))),
                signs=[residual(.06),residual(.07)])

def review():
    """Independent numerical checks on the displayed identities, not proofs."""
    checks={}
    w=weight_partition()
    assert w["signs"][0]<-.018<0<.001<w["signs"][1]
    assert w["w"].min()>.7 and np.ptp(w["masses"])<1e-10
    assert abs(w["R"][-1]/math.sqrt(10)-.5)<1e-12
    checks["auxiliary_before_smoothing"]=dict(b=w["b"],switch_times=w["cuts"].tolist(),
        bracket_residuals=w["signs"],weight_spread=float(np.ptp(w["masses"])),
        minimum_weight=float(w["w"].min()))
    h=global_paths.halving()
    x=np.array(h["prices"])
    r=np.linalg.norm(x,axis=1)
    weights=(x/r[:,None])**2
    assert np.allclose(weights.sum(axis=1),1,atol=1e-12,rtol=0)
    assert r.min()>=1 and r.max()<=math.sqrt(10)+1e-12
    assert np.max(abs(x[-1]-.5))<1e-12 and h["ledger_max"]<1e-12
    assert h["sampled_net_max"]<=h["a0"]
    checks["float_halving"]=dict(cuts=h["cuts"],b=h["b"],radius_end=float(r[-1]),net_max=h["sampled_net_max"])
    checks["float_lower_closes"]=paired_cycles.check()
    checks["severe_targets"]=[]
    for q in (1e-2,1e-4,1e-8):
        trial=global_paths.severe(q)
        x=np.array(trial["terminal"])
        r=np.linalg.norm(x)
        assert 1<=r<=math.sqrt(10) and np.max(abs(x[:9]-q*r))<1e-13
        assert trial["ledger_max"]<1e-10 and trial["crisis"]>0
        checks["severe_targets"].append(dict(q=q,target_price=float(x[0]),
            compensator_price=float(x[-1]),mean_log_loss=trial["mean_loss"],ninth_loss=trial["coverage_loss"]))
    # Unit paired turnover, therefore sum b_i=1. Test both flanks of each tent.
    d=model.triangle(False,1/9,100)
    V=d["A"]
    b=V[-1]/2
    assert abs(b.sum()-1)<1e-13 and np.all(abs(d["X"])<=np.minimum(V,2*b-V)+1e-13)
    assert np.all(d["area"][-1]<=b*b+1e-13)
    checks["unit_triangle"]=dict(b=b.tolist(),areas=d["area"][-1].tolist(),capacity_upper=1/9)
    for n in range(2,101):
        for p in [0.,.25,1.,1.5,1.99]:
            assert abs(budget_curve(ceiling(n,p),n,p)-1)<1e-13
    checks["common_log_bound"]=dict(N=10,p=0,delta_upper=ceiling(10,0),max_price_floor=math.exp(-ceiling(10,0)),
        constructive_log_lower=math.log(2),K_for_bracket=4e-18)
    checks["two_day_breadth"]=dict(N=10,K=2,p=0,second_ceiling_if_all_first=.75*1.25,
                                    guaranteed=10//2,upper=10-1)
    print("PASS tent, aggregate bound, equal-weight design, radii and matched-pair flow",flush=True)
    return checks
if __name__=="__main__":
    review()
