"""V22 regression checks; supplemental evidence, not a proof engine."""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import math
import re

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / "v21-analytical-reachability"

def source(folder):
    def expand(name, stack=()):
        if name in stack:
            raise AssertionError("Recursive TeX input: " + name)
        s = (folder / name).read_text(encoding="utf-8")
        return re.sub(r"\\input\{([^}]+)\}", lambda m: expand(m[1], stack+(name,)), s)
    return expand("main.tex")

def approved_graph_clarifications(s):
    # These are the only approved modifications to V21 mathematical statements.
    # Check the old full blocks after applying explicit, narrowly scoped edits.
    changes = (
        (r"\label{prop:two-day-rate-lower}", "over ten-asset executions", "over complete-graph ten-asset executions"),
        (r"\label{lem:completion}", r"Let $N \geq 2$ and $a_{0} > 0$.", r"On a complete bidirectional graph, let $N \geq 2$ and $a_{0} > 0$."),
        (r"\label{lem:embed}", r"Let $x_{i}(t) > 0$ be absolutely continuous with", r"On a complete bidirectional graph, let $x_{i}(t) > 0$ be absolutely continuous with"),
        (r"\label{prop:rate-local-match}", r"Fix $N \geq 3$, a common positive $C^{2}$ response $g$, and $\kappa > 0$.", r"On a complete bidirectional graph, fix $N \geq 3$, a common positive $C^{2}$ response $g$, and $\kappa > 0$."),
    )
    for label, before, after in changes:
        i=s.index(label)
        j=s.index(r"\end{", i)
        # A statement can contain equations before the affected phrase.
        j=s.index(r"\end{lemma}" if label.startswith(r"\label{lem:") else r"\end{proposition}",i)
        block=s[i:j]
        assert block.count(before)==1, (label,before)
        s=s[:i]+block.replace(before,after,1)+s[j:]
    # R7 removes redundant commentary in the uniform-resource statement/proof.
    s = s.replace("The result is an existential classification over $K$, not a classification for every fixed $K$. ", "")
    s = s.replace("The mesh may depend on $\\delta$; no uniform switch-count bound is needed or claimed.", "The mesh may depend on $\\delta$.")
    return s

def check_source():
    old, new = approved_graph_clarifications(source(OLD)), source(HERE)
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
    assert {"def:r4-distance","prop:r4-distance","thm:r4-budget","prop:r4-resource","eq:r4-gap","eq:r4-bellman","eq:r4-lower-turnover"} <= set(labels)
    # R6: integrated core theory, complete technical evidence.
    main, appendices = new.split(r"\appendix", 1)
    assert len(re.findall(r"(?m)^\\section\{", main)) == 8
    assert len(re.findall(r"(?m)^\\section\{", appendices)) == 8
    assert len(re.findall(r"\\begin\{proof\}", new)) == 61
    assert len(re.findall(r"\\begin\{(?:theorem|proposition|lemma|corollary|definition|remark)\}", new)) == 71
    for lab in ("cor:r6-dissipation","cor:r6-degenerate","thm:v22r1-topology",
                "thm:v22r2-compact","thm:v21-critical","cor:v22r1-holdings",
                "thm:v21-paired-limits","cor:v21-breadth","thm:v22r2-hybrid",
                "cor:v22r2-hybrid-triangles","tab:r6-distance","tab:r6-capacity"):
        assert r"\label{" + lab + "}" in main
    assert {"app:r5-scope","app:r5-resources","app:r5-path","app:r5-variational","app:r5-distance","app:r5-constructions","app:r5-extensions","app:r5-evidence"} <= set(labels)
    assert all(r"\label{"+lab+"}" in main for lab in ("fig:v22-area","fig:v22-floor-resource","eq:r7-distance-bracket","sec:v22r1-topology"))
    assert r"\title{When Can Markets Crash Without News?}" in new
    # The paired theorem and breadth corollary now reside in the main text.
    assert {"sec:r3-finance","eq:r3-wealth","sec:r3-hetero-calendar","app:r3-global","app:r3-witness"} <= set(labels)
    for block in re.findall(r"\\begin\{(?:theorem|corollary|proof)\}[\s\S]*?\\end\{(?:theorem|corollary|proof)\}", (OLD/"paired_limits.tex").read_text(encoding="utf-8")):
        assert block in new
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



def check_heterogeneous_calendar():
    # Closed-form propagation for the p=1 comparison model on fixed-width legs.
    # This is a floating-point regression, not a substitute for the proof.
    count=0
    for rho1,rho2 in ((2.,.5),(1.2,.8),(1.001,1.)):
        tau=1.; width=.25; T=3.5; kappa=.7
        r1,r2=math.exp(-rho1*tau),math.exp(-rho2*tau)
        b=(r1+r2)/2
        lead=[]
        for i,rho in enumerate((rho1,rho2)):
            r=math.exp(-rho*tau)
            c=math.exp(-rho*(T-(2*tau+width)))*(-math.expm1(-rho*width))/(rho*width)
            lead.append((1 if i==0 else -1)*c*(1-r)*(r-b))
        assert max(lead)<0
        for eps in (1e-5,1e-6,1e-7):
            y=[0.,0.]
            t=0.
            for j,m in enumerate((-eps,(1+b)*eps,-b*eps)):
                start=j*tau
                for i,rho in enumerate((rho1,rho2)):
                    y[i]*=math.exp(-rho*(start-t))
                    sig=(1 if i==0 else -1)*m/width
                    lam=rho+kappa*abs(m)/width
                    y[i]=y[i]*math.exp(-lam*width)+sig*(-math.expm1(-lam*width))/lam
                t=start+width
            for i,rho in enumerate((rho1,rho2)):
                y[i]*=math.exp(-rho*(T-t))
            M=2*(1+b)*eps
            assert all(1+u>0 for u in y)
            assert max(abs(u-eps*l) for u,l in zip(y,lead))<=kappa*M*M+1e-14
            if eps<=1e-6:
                assert max(y)<0
            count+=1
    print(f"PASS {count} finite-duration heterogeneous recovery regressions")



def check_residual_budget():
    # Exact piecewise-linear tent integrals: independent trapezoid splitting.
    def positive(z):
        return max(z,Q(0))
    checks=0
    for x in map(Q,(-3,-1,0,1,3)):
        for a in (abs(x),abs(x)+1,abs(x)+4):
            for j in map(Q,(-4,-1,0,2,5)):
                h=(a+x)/2
                analytical=positive(h-j)**2-(positive(x-j)**2+positive(-j)**2)/2
                knots={Q(0),a,(a-x)/2}
                for b in (j-x,a-j):
                    if 0<=b<=a:
                        knots.add(b)
                knots=sorted(knots)
                direct=sum((right-left)*(positive(min(x+left,a-left)-j)
                         +positive(min(x+right,a-right)-j))/2
                         for left,right in zip(knots,knots[1:]))
                assert direct==analytical>=0
                checks+=1
    print(f"PASS {checks} exact residual tent-integral checks")

    # Independent closed-form propagation under g(S)=S, F=1, kappa>0.
    # Use only the previously established closed toy histories and their reversals;
    # no optimization over new paths. Split them at open- and closed-ledger prefixes.
    def propagate(y, sig, a, K):
        return y*math.exp(-K*a)+sig*(-math.expm1(-K*a))/K

    def criterion(loss,k):
        return min(sum(loss)/len(loss),sorted(loss,reverse=True)[k-1])

    checks=0
    for edges in (EDGES,EDGES[::-1],TREE_EDGES,TREE_EDGES[::-1]):
        for z in (.002,.01,.03):
            for K in (.5,2.,4.):
                y=[0.]*3; x=[0.]*3
                states=[(x[:],y[:])]
                for u,v in edges:
                    for i,sig in ((u,-1),(v,1)):
                        y[i]=propagate(y[i],sig,z,K)
                        x[i]+=sig*z
                    states.append((x[:],y[:]))
                assert max(map(abs,x))<1e-12
                final_y=y[:]; losses=[-math.log1p(w) for w in final_y]
                for cut,(x0,y0) in enumerate(states):
                    future=edges[cut:]
                    B=z*len(future)
                    if B==0:
                        continue
                    activity=[z*sum(i in e for e in future) for i in range(3)]
                    upper=[]
                    for i in range(3):
                        a=activity[i]; xi=x0[i]; ji=xi-y0[i]
                        assert abs(xi)<=a+1e-12 and a<=B+1e-12
                        lo=min(y0[i],0.)-B; hi=max(y0[i],0.)+B
                        assert lo>-1 and lo<=final_y[i]+1e-12 and final_y[i]<=hi+1e-12
                        I=-final_y[i]-ji
                        h=(xi+a)/2
                        tent=max(0.,h-ji)**2-(max(0.,xi-ji)**2+max(0.,-ji)**2)/2
                        bound=min(K*max(hi,0.)*a,K*max(0.,tent),max(0.,h-ji)*(-math.expm1(-K*a)))
                        assert I<=bound+2e-12
                        hB=(xi+B)/2
                        tentB=max(0.,hB-ji)**2-(max(0.,xi-ji)**2+max(0.,-ji)**2)/2
                        boundB=min(K*max(hi,0.)*B,K*max(0.,tentB),max(0.,hB-ji)*(-math.expm1(-K*B)))
                        Y=max(lo,-ji-boundB)
                        assert Y<=final_y[i]+2e-12 and Y<=hi+2e-12
                        upper.append(-math.log1p(Y))
                    for k in (1,2,3):
                        assert criterion(losses,k)<=criterion(upper,k)+2e-12
                    # Test lower-resource inequalities when the realized terminal
                    # criterion is positive. For p=1 the primitives are elementary.
                    for k in (1,2,3):
                        C=criterion(losses,k)
                        if C<=1e-12:
                            continue
                        delta=C/2
                        s=math.exp(-delta); req=[]
                        for i in range(3):
                            xi=x0[i]; ji=xi-y0[i]; S0=1+y0[i]
                            hi=max(y0[i],0.)+B
                            target=1+final_y[i]<=s+1e-13
                            if not target:
                                continue
                            gap=max(0.,1-s-ji)
                            rec=gap/(K*max(hi,0.)) if gap else 0.
                            sigma=min(S0,1.)
                            m=0.
                            if sigma>s:
                                d0=1+K*(s-1); d1=1+K*(sigma-1)
                                assert d0>0 and d1>0
                                m=math.log(d1/d0)/K
                            r=max(abs(xi),2*m-xi,m+rec)
                            assert activity[i]+2e-12>=r
                            req.append(r-abs(xi))
                        assert len(req)>=k
                        lower=max(max(map(abs,x0)),(sum(map(abs,x0))+sum(sorted(req)[:k]))/2)
                        assert lower<=B+2e-12
                    checks+=1
    print(f"PASS {checks} completed-prefix budget-envelope and residual-resource regressions")


def check_r6_degeneracy_and_distance():
    # Closed-form p=1 common-clock reversal; verify the quartic coefficient.
    # Floating-point regressions complement, but do not prove, the corollary.
    for K in (.5, 1., 2., 4.):
        for z in (.01, .001, .0001):
            y=(-math.expm1(-K*z))**2/K
            loss=-.5*math.log1p(-y*y)
            assert y>0 and loss>0
            assert abs(loss/z**4/(K*K/2)-1)<.09
    # R6 illustrative table, p=K=F=1, full coverage and delta=0.0002.
    z=.02; delta=.0002; target=math.exp(-delta)
    x=[0.]*3; y=[0.]*3
    states=[(x[:],y[:])]
    for a,b in EDGES:
        for i,sig in ((a,-1),(b,1)):
            x[i]+=sig*z
            y[i]=math.exp(-z)*y[i]+sig*(-math.expm1(-z))
        states.append((x[:],y[:]))
    assert max(map(abs,x))<1e-14
    actual=min(-math.log1p(w) for w in y)
    assert actual>delta
    rows=[]
    for n in (0,3,5,7,8):
        xi,yi=states[n]; B=(9-n)*z
        upper=[]; req=[]; gaps=[]
        for a,b in zip(xi,yi):
            j=a-b; gap=1-target-j; gaps.append(gap)
            lo=min(b,0.)-B; hi=max(b,0.)+B; peak=(a+B)/2
            assert lo>-1 and abs(a)<=B+1e-14
            tent=max(peak-j,0.)**2-(max(a-j,0.)**2+max(-j,0.)**2)/2
            U=min(max(hi,0.)*B,max(0.,tent),max(peak-j,0.)*(-math.expm1(-B)))
            upper.append(-math.log1p(max(lo,-j-U)))
            sigma=min(1+b,1.)
            m=math.log(sigma/target) if sigma>target else 0.
            rec=max(gap,0.)/hi if gap>0 else 0.
            req.append(max(abs(a),2*m-a,m+rec))
        lower=min(B,max(max(map(abs,xi)),sum(req)/2))
        assert min(upper)>=actual-1e-13
        assert lower<=B+1e-13
        rows.append((n,max(gaps),min(upper),lower,B))
    expected=[(.000199980001,.008132983230,.001966500011,.18),
              (.000592072540,.003260267467,.002558934502,.12),
              (.000385635281,.001075128174,.02,.08),
              (.000215354170,.000385315023,.022790892865,.04),
              (.000016376434,.000380020550,.02,.02)]
    for row,ref in zip(rows,expected):
        assert max(abs(a-b) for a,b in zip(row[1:],ref))<1e-11
    assert abs(rows[-1][3]-rows[-1][4])<1e-14

    # R7: a direct trial of each rounded-down exclusion budget.
    for n, trial in ((0,.028282),(3,.047887),(5,.028183),(7,.029319)):
        xi,yi=states[n]
        assert trial <= (9-n)*z
        if trial < max(map(abs,xi)):
            continue
        bounds=[]
        for a,b in zip(xi,yi):
            j=a-b; lo=min(b,0.)-trial; hi=max(b,0.)+trial
            peak=(a+trial)/2
            tent=max(peak-j,0.)**2-(max(a-j,0.)**2+max(-j,0.)**2)/2
            U=min(max(hi,0.)*trial,max(0.,tent),max(peak-j,0.)*(-math.expm1(-trial)))
            bounds.append(-math.log1p(max(lo,-j-U)))
        assert min(bounds)<delta
    assert abs(2*math.sqrt(-math.expm1(-delta))-.0282828570928233)<1e-14
    print("PASS R7: quartic, prefix, and improved exclusion-budget regressions")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_source()
    check_exact()
    check_numerics()
    check_variational_geometry()
    check_hybrid()
    check_heterogeneous_calendar()
    check_residual_budget()
    check_r6_degeneracy_and_distance()
