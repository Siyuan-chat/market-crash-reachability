"""An additional C0 numerical illustration under the paper's normalized law.

Each of the nine orders keeps its original direction and total amount. Its
rate is a truncated, normalized Gaussian in execution time. The order centers
are reversed for the second run. This is a choice of admissible controls,
not a fit, a modification of the impact law, or the paper's sequential path.
"""
from functools import lru_cache
import numpy as np
from scipy.special import ndtr
from scipy.integrate import solve_ivp, cumulative_simpson
import model

WIDTH=.5
T=9.

@lru_cache(None)
def overlap(reverse=False,z=.20):
    directions=model.EDGES[::-1] if reverse else model.EDGES
    center=np.arange(.5,T)
    t=np.linspace(0,T,2161)
    lo=ndtr(-center/WIDTH)
    scale=ndtr((T-center)/WIDTH)-lo
    basis=np.eye(3)
    matrix=np.array([basis[j]-basis[i] for i,j in directions])
    def profile(tt):
        w=(np.asarray(tt)[...,None]-center)/WIDTH
        return z*(ndtr(w)-lo)/scale,z*np.exp(-.5*w*w)/(np.sqrt(2*np.pi)*WIDTH*scale)
    def rhs(tt,state):
        gross,rate=profile(tt)
        da=rate@abs(matrix)
        dx=rate@matrix
        return np.r_[dx-state[:3]*da,(gross@matrix)*da,state[:3]*da]
    amounts,rates=profile(t)
    X=amounts@matrix
    A=amounts@abs(matrix)
    sol=solve_ivp(rhs,(0,T),np.zeros(9),method="DOP853",t_eval=t,rtol=1e-11,atol=1e-14,max_step=.08)
    assert sol.success
    gap,area,recovery=np.split(sol.y.T,3,axis=1)
    return dict(t=t,orders=amounts,rates=rates,edges=directions,X=X,A=A,price=1+gap,
                y=gap,area=area,recovery=recovery,bp=-10000*np.log1p(gap),z=z,M=9*z,
                da=rates@abs(matrix),signed=rates@matrix)

def timed_leg(z,samples):
    # Invert the monotone normalized amount map m(t)=(1-cos(pi*t))/2.
    # At activity m*z the stored exact-flow samples still apply unchanged.
    m=np.arange(samples+1)/samples
    return np.arccos(1-2*m)/np.pi

def check():
    report=[]
    close=lambda x,y,tol:np.testing.assert_allclose(x,y,rtol=0,atol=tol)
    for z in [.2,.02,1/9]:
        f=overlap(False,z)
        for reverse in (False,True):
            q=overlap(reverse,z)
            X,A=q["X"],q["A"]
            close(q["orders"][-1],z,2e-14)
            close(X.sum(axis=1),0,1e-13)
            close(X[-1],0,1e-13)
            close(A[-1],6*z,1e-13)
            assert q["price"].min()>0 and q["rates"].min()>=0
            assert np.max(np.abs(q["signed"])-q["da"])<1e-13
            assert np.all(abs(X)<=np.minimum(A,A[-1]-A)+1e-12)
            if reverse:
                close(q["X"],-f["X"][::-1],2e-14)
                close(q["area"][-1],-f["area"][-1],2e-13)
            close(q["y"],X-q["recovery"],3e-13)
            # Independent integrating factor and area quadrature on the time grid.
            def integrate(y):
                return cumulative_simpson(y,x=q["t"],axis=0,initial=0)
            alt=np.exp(-A)*integrate(np.exp(A)*q["signed"])
            est=integrate(X*q["da"])
            close(alt,q["y"],1e-9)
            close(est,q["area"],1e-9)
            assert np.min((-1 if reverse else 1)*q["bp"][-1])>0
            report.append(dict(z=z,reverse=reverse,price=q["price"][-1].tolist(),
                area=q["area"][-1].tolist(),log_bp=q["bp"][-1].tolist(),
                max_independent_price_error=float(abs(alt-q["y"]).max()),
                max_area_error=float(abs(est-q["area"]).max())))
    u=timed_leg(.20,100)
    close((1-np.cos(np.pi*u))/2,np.arange(101)/100,1e-14)
    print("PASS smooth paired flows, weighted recovery, time reversal and signed areas")
    return dict(width=WIDTH,horizon=T,tests=report)

if __name__=="__main__":
    for row in check()["tests"][:4]:print(row)
