"""V22 regression checks; supplemental evidence, not a proof engine."""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import math
import re

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / "v21-analytical-reachability"

def source(folder):
    s = (folder / "main.tex").read_text(encoding="utf-8")
    return re.sub(r"\\input\{([^}]+)\}", lambda m: (folder/m[1]).read_text(encoding="utf-8"), s)

def check_source():
    old, new = source(OLD), source(HERE)
    labels = re.findall(r"\\label\{([^}]+)\}", new)
    assert len(labels) == len(set(labels))
    assert set(re.findall(r"\\label\{([^}]+)\}", old)) <= set(labels)
    assert set(re.findall(r"\\(?:eqref|ref)\{([^}]+)\}", new)) <= set(labels)
    for pattern in (r"\\begin\{proof\}[\s\S]*?\\end\{proof\}",
                    r"\\begin\{(?:theorem|proposition|lemma|corollary|definition|remark)\}[\s\S]*?\\end\{(?:theorem|proposition|lemma|corollary|definition|remark)\}"):
        get = lambda s: Counter(m.group(0) for m in re.finditer(pattern, s))
        assert not (get(old) - get(new)), "Original statement or proof changed"
    bib = (HERE.parent/"v20-gate4-siam-review/references.bib").read_text(encoding="utf-8") + "\n" + (HERE/"references_r1.bib").read_text(encoding="utf-8")
    keys = set(re.findall(r"^@\w+\{([^,]+),", bib, re.M))
    cites = lambda s: {k for group in re.findall(r"\\cite\{([^}]+)\}",s) for k in group.split(",")}
    assert cites(old) <= cites(new) <= keys
    assert {"thm:v22r1-finite-area","thm:v22r1-topology","prop:v22r1-barrier-divergence","cor:v22r1-holdings","cor:v22r1-critical-scaling"} <= set(labels)
    assert {"def:v22r2-capacity","thm:v22r2-compact","thm:v22r2-exact-critical","cor:v22r2-topology-capacity","prop:v22r2-component","thm:v22r2-hybrid","cor:v22r2-hybrid-triangles"} <= set(labels)
    assert r"\title{When Can Markets Crash Without News?}" in new
    assert (HERE/"paired_limits.tex").read_bytes() == (OLD/"paired_limits.tex").read_bytes()
    print("PASS source labels, citations, title, original theorem statements and proof blocks")

EDGES = [(0,1),(1,2),(2,0),(1,2),(2,0),(0,1),(2,0),(0,1),(1,2)]

TREE_EDGES = [(1,2),(2,1),(1,2),(2,1),(2,1),(1,0),(0,1),(1,0),(0,1),(1,2)]

def area_exact(edges, n=3):
    x = [Q(0)]*n
    a = [Q(0)]*n
    area = [Q(0)]*n
    for seller,buyer in edges:
        for i,sig in ((seller,-1),(buyer,1)):
            area[i] += x[i] + Q(sig,2)
            x[i] += sig
            a[i] += 1
    assert x == [0]*n
    return a,area

def check_exact():
    assert area_exact(EDGES) == ([6,6,6],[1,1,1])
    assert area_exact(EDGES[::-1]) == ([6,6,6],[-1,-1,-1])
    assert area_exact(TREE_EDGES) == ([4,10,6],[2,1,1])
    assert area_exact(TREE_EDGES[::-1]) == ([4,10,6],[-2,-1,-1])
    for n in range(3,12):
        tree = [(i+j,i+k) for i in range(n-2) for j,k in TREE_EDGES]
        a, area = area_exact(tree,n)
        assert sum(a)==20*(n-2) and min(area)>=1
    # K=4, p=0: scalar floor is a double root at x=1/2.
    for x in (Q(1,2),Q(2,3),Q(3,4),Q(1)):
        assert 1-4*x*(1-x) == (2*x-1)**2
    print("PASS exact area, chronological reversal and scalar double-root identities")

def rk4(f, state, step, n):
    for _ in range(n):
        k1=f(state)
        k2=f([x+step*y/2 for x,y in zip(state,k1)])
        k3=f([x+step*y/2 for x,y in zip(state,k2)])
        k4=f([x+step*y for x,y in zip(state,k3)])
        state=[x+step*(a+2*b+2*c+d)/6 for x,a,b,c,d in zip(state,k1,k2,k3,k4)]
    return state

def phi(x,p):
    return math.log(x) if p==2 else math.expm1((2-p)*math.log(x))/(2-p)

def run(edges,z,p,K):
    # Integrate S, X, the direct recovery integral J, Lambda and
    # an independent history-kernel evolution W'= (X-W)*Lambda'.
    states=[[1.,0.,0.,0.,0.] for _ in range(3)]
    for seller,buyer in edges:
        for i,sigma in ((seller,-1),(buyer,1)):
            def f(v):
                x,X,J,L,W=v
                R=x**(1-p)*(x-1)
                y=phi(x,p)
                coeff=K*(R/y if abs(y)>1e-10 else 1.)
                return [sigma*x**(p-1)-K*(x-1),float(sigma),K*R,coeff,(X-W)*coeff]
            states[i]=rk4(f,states[i],z/80,80)
    for x,X,J,L,W in states:
        assert x>0 and abs(X)<1e-12
        assert abs(phi(x,p)+J)<2e-10, (p,K,z,x,J)
        assert abs(J-W)<2e-10, (p,K,z,J,W)
    return [math.log(1/v[0]) for v in states], [v[2] for v in states]

def check_numerics():
    for p in (0.,.5,1.,1.5,2.,2.5):
        # On x in [1/2, 3/2], r'(w)=2-p-(1-p)/x and
        # r''(w)=(1-p)x**(p-3). Both absolute maxima are at endpoints.
        c=max(abs(2-p-(1-p)/x) for x in (.5,1.5))
        c1=.5*max(abs((1-p)*x**(p-3)) for x in (.5,1.5))
        for K in (.5,2.,4.):
            for z in (.02,.01,.005):
                A=6*z
                assert A<min(-phi(.5,p),phi(1.5,p))
                # From |w(a)| <= a, |w-X| <= K*c*a**2/2,
                # and |r(w)-w| <= c1*w**2, a proved upper bound
                # on the closed-ledger remainder is:
                bound=K*(c1+K*c/2)*A**3/3
                loss,J=run(EDGES,z,p,K)
                revloss,revJ=run(EDGES[::-1],z,p,K)
                assert min(loss)>0 and max(revloss)<0
                err=max(max(abs(x-K*z*z) for x in J),
                        max(abs(x+K*z*z) for x in revJ))
                assert err<bound+2e-10, (p,K,z,err,bound)
    # Explicit componentwise area and log-loss certificates, both patterns.
    count=0
    for p in (0.,.5,1.,1.5,2.,2.5):
        c=max(abs(2-p-(1-p)/x) for x in (.5,1.5))
        c1=.5*max(abs((1-p)*x**(p-3)) for x in (.5,1.5))
        cl=.5*max(abs((2-p)*x**(2*p-4)) for x in (.5,1.5))
        astar=min(-phi(.5,p),phi(1.5,p))
        for K in (.5,2.,4.):
            for z in (.005,.001,.0002):
                for edges in (EDGES,EDGES[::-1],TREE_EDGES,TREE_EDGES[::-1]):
                    a,area=area_exact(edges)
                    loss,J=run(edges,z,p,K)
                    center=[K*float(q)*z*z for q in area]
                    E=[K*(c1+K*c/2)*(float(q)*z)**3/3 for q in a]
                    eps=[e+cl*(K*c*(float(q)*z)**2/2)**2 for q,e in zip(a,E)]
                    assert max(a)*z<astar
                    assert all(abs(j-u)<=e+2e-10 for j,u,e in zip(J,center,E))
                    assert all(abs(l-u)<=e+2e-10 for l,u,e in zip(loss,center,eps))
                    for k in (1,2,3):
                        crisis=lambda ls:min(sum(ls)/3,sorted(ls,reverse=True)[k-1])
                        assert crisis([u-e for u,e in zip(center,eps)])-2e-10<=crisis(loss)<=crisis([u+e for u,e in zip(center,eps)])+2e-10
                    if z==.0002:
                        assert all(l*q>0 for l,q in zip(loss,area))
                    count+=1
    print(f"PASS {count} finite-activity certificate regressions, including sparse paths")
    # Exact primitive for p=0: compare midpoint quadrature to
    # analytical formulas away from the K=4 price barrier.
    for s in (.9,.75,.6):
        for K in (0,2,4):
            n=20000
            d=(1-s)/n
            m=sum((s+(j+.5)*d)/(1+K*(s+(j+.5)*d)*(s+(j+.5)*d-1)) for j in range(n))*d
            if K==0: exact=(1-s*s)/2
            elif K==2:
                P=lambda x: .25*math.log(2*(x-.5)**2+.5)+.5*math.atan(2*x-1)
                exact=P(1)-P(s)
            else:
                exact=.25*(1/(2*s-1)-1-math.log(2*s-1))
            assert abs(m-exact)<2e-7, (s,K,m,exact)
    print("PASS numerical kernel identity, area expansion, reversal signs, resource integrals")


def mixed_stats(segments, n):
    """Exact second-order data for constant-rate mixed legs."""
    x=[Q(0)]*n; a=[Q(0)]*n; p=[Q(0)]*n; q=[Q(0)]*n
    total=Q(0)
    for seg in segments:
        dt=sum(seg.values(),Q(0))
        dx=[Q(0)]*n; da=[Q(0)]*n
        for (i,j),m in seg.items():
            dx[i]-=m; dx[j]+=m; da[i]+=m; da[j]+=m
        for i in range(n):
            p[i]+=(x[i]+dx[i]/2)*da[i]
            q[i]+=(x[i]+dx[i]/2)*dt
            x[i]+=dx[i]; a[i]+=da[i]
        total+=dt
    assert x==[0]*n and total==1
    return a,p,q

def unit_segments(edges):
    return [{e:Q(1,len(edges))} for e in edges]

def grid_replace(segments,ncell):
    """Exact cell totals; replace by sorted sequential edge amounts."""
    cells=[{} for _ in range(ncell)]
    t=Q(0)
    for seg in segments:
        duration=sum(seg.values(),Q(0))
        if not duration:
            continue
        end=t+duration
        while t<end:
            j=int(t*ncell)
            stop=min(end,Q(j+1,ncell)); frac=(stop-t)/duration
            for e,m in seg.items():
                cells[j][e]=cells[j].get(e,Q(0))+frac*m
            t=stop
    assert t==1 and all(sum(c.values(),Q(0))==Q(1,ncell) for c in cells)
    return [{e:m} for c in cells for e,m in sorted(c.items()) if m]

def check_variational_geometry():
    # Verify the path-graph unequal six-leg witness in exact squares.
    d=Q(3,2); ell=Q(1); u2=Q(13,4)
    pa=ell**2; pc=u2-d**2; pb=2*ell*d-pa-pc
    assert (pa,pb,pc)==(1,1,1)
    t=Q(1,16)
    assert 2*t*t/(t+Q(1,4))==Q(1,40)
    # Test exact grid reordering on pure and simultaneous mixed histories,
    # including disconnected graphs and multiple closure cycles.
    schedules=[(unit_segments(EDGES),3),(unit_segments(TREE_EDGES),3)]
    for m in (2,3,5):
        segs=[{(i+3*k,j+3*k):Q(1,len(TREE_EDGES)*m)}
              for k in range(m) for i,j in TREE_EDGES]
        a,p,q=mixed_stats(segs,3*m)
        _,p1,_=mixed_stats(unit_segments(TREE_EDGES),3)
        assert p==[u/m**2 for _ in range(m) for u in p1]
        schedules.append((segs,3*m))
    # Superimpose a scaled triangle and a closed two-node component.
    # Each original step lasts 1/9; graph components trade simultaneously.
    segs=[]
    for t,e in enumerate(EDGES):
        f=(3,4) if t<4 else (4,3) if t<8 else None
        segs.append({e:Q(1,18),f:Q(1,18)} if f else {e:Q(1,18),(3,4):Q(1,36),(4,3):Q(1,36)})
    schedules.append((segs,5))
    _,p,_=mixed_stats(segs,5)
    assert sum(p)>0 and sum(u>0 for u in p)==4
    # Disjoint edges alone have zero mean area; a pair may have one positive.
    paired=[{(0,1):Q(1,4),(2,3):Q(1,4)},
            {(1,0):Q(1,4),(3,2):Q(1,4)}]
    _,p,_=mixed_stats(paired,4)
    assert sum(p)==0 and sum(u>0 for u in p)==2
    schedules.append((paired,4))
    checks=0
    for segs,n in schedules:
        a,p,_=mixed_stats(segs,n)
        assert sum(a)==2
        for m in (1,2,3,7,11,25,101):
            a1,p1,_=mixed_stats(grid_replace(segs,m),n)
            assert a1==a
            assert max(abs(u-v) for u,v in zip(p,p1))<=Q(1,m)
            checks+=1
    print(f"PASS {checks} exact grid-reordering checks, component scaling and sparse witness identities")

def run_hybrid(segments, M, p, K, lam, n=3):
    x=[1.]*n
    for seg in segments:
        assert len(seg)==1
        ((seller,buyer),amount),=seg.items()
        def f(values):
            out=[]
            for i,xx in enumerate(values):
                sig=-1 if i==seller else 1 if i==buyer else 0
                out.append(M*(sig*xx**(p-1)-(K*abs(sig)+lam)*(xx-1)))
            return out
        x=rk4(f,x,float(amount)/80,80)
    return [-math.log(xx) for xx in x]

def check_hybrid():
    count=0; maxratio=0.
    for edges in (EDGES,TREE_EDGES):
        segs=unit_segments(edges)
        _,area,moments=mixed_stats(segs,3)
        a=[float(v) for v in area]; q=[float(v) for v in moments]
        qmax=max(map(abs,q))
        if edges==EDGES:
            assert moments==[0,0,0]
        for p in (0.,.5,1.,1.5,2.,2.5):
            c=max(abs(2-p-(1-p)/x) for x in (.5,1.5))
            c1=.5*max(abs((1-p)*x**(p-3)) for x in (.5,1.5))
            cl=.5*max(abs((2-p)*x**(2*p-4)) for x in (.5,1.5))
            for K in (.5,2.,4.):
                safe=K*min(a)/(2*qmax) if qmax else K
                for lam in (0.,safe,2*K):
                    for M in (.01,.003,.0005):
                        assert M<min(-phi(.5,p),phi(1.5,p))
                        loss=run_hybrid(segs,M,p,K,lam)
                        center=[M*M*(K*u+lam*v) for u,v in zip(a,q)]
                        B=(c1+c*(K+lam))*(K+lam)*M**3+cl*c*c*(K+lam)**2*M**4
                        err=max(abs(l-u) for l,u in zip(loss,center))
                        assert err<=B+2e-10
                        maxratio=max(maxratio,err/B)
                        if (lam<=safe or qmax==0) and M==.0005:
                            assert min(loss)>0
                        count+=1
    print(f"PASS {count} hybrid recovery regressions; largest observed error/bound {maxratio:.6g}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_source()
    check_exact()
    check_numerics()
    check_variational_geometry()
    check_hybrid()
