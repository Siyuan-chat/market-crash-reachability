"""Exact-rational arithmetic checks for the V21 analytical estimates.

These are supplementary checks of explicit inequalities, not a proof engine.
No numerical root or numerical ODE integration is used.
"""
from fractions import Fraction as Q
from pathlib import Path
import re

def check():
    P=lambda x:x/(1-2*x*(x-1))
    D=lambda x:x/(1+2*x*(x-1))
    rat=lambda x:D(x)/P(x)
    h=Q(11,10);u=Q(111,100)
    assert P(h)==Q(55,39) and P(h)/10==Q(11,78)<Q(1,6)
    assert Q(3,5)<rat(u)==Q(3779,6221)<rat(h)==Q(39,61)<Q(2,3)
    assert P(u)<Q(3,2) and Q(3,200)<Q(1,30) and Q(3,200)<Q(1,50)
    assert 1/rat(Q(5,6))==Q(13,23)<Q(3,5)
    assert 1/rat(Q(49,50))==Q(1201,1299)>Q(12,13)>Q(2,3)
    lo=Q(7,20)*D(h);hi=Q(3,20)*D(Q(3,4))+Q(1,5)*D(Q(9,10))
    assert lo==Q(77,244)>Q(4,13)==Q(1,6)+Q(11,78)
    assert hi<Q(2,5)
    # Integral of (1+u)*(1+2u(1+u)+4u^2(1+u)^2) over [0,1/4].
    poly=[1,3,8,14,12,4]
    assert sum(Q(c,k+1)*Q(1,4)**(k+1) for k,c in enumerate(poly))==Q(12337,30720)>Q(2,5)
    assert Q(7,4)**2>3
    assert 14**2-4*10*5<0
    assert (1+Q(39,61))/(1-Q(39,61))==Q(50,11)
    assert Q(5,4)*(Q(3,4)-Q(9,16))==Q(15,64)
    assert Q(61,11)*(Q(2,5)+Q(15,64))<4
    assert Q(4,2)/Q(9,16)==Q(32,9)<4
    assert Q(4,20)/Q(3,4)==Q(4,15)
    assert Q(15,64)/20/Q(9,16)==Q(1,48)
    assert Q(9,16)*Q(11,8)==Q(99,128)<1
    for rho,n,E,T,le,de in [(Q(2,5),11,18,40,2800,200),(Q(1),10,40,200,72400,1000)]:
        assert rho*4*n<=E
        assert 4*E+9*rho*T*E+24*rho*n<=le
        assert rho*(18*(E+4*rho)+36*rho+18*rho*4)+4*rho*rho*4<de
    print("PASS: exact rational comparisons for pair construction, resource bounds, Appendix C error constants")

def check_source():
    root=Path(__file__).resolve().parents[1]
    path=root/"submission/v21-analytical-reachability"
    source=(path/"main.tex").read_text(encoding="utf-8")
    for name in ("paired_limits.tex","resource_extensions.tex"):
        marker=r"\input{"+name+"}"
        assert source.count(marker)==1
        source=source.replace(marker,(path/name).read_text(encoding="utf-8"))
    labels=re.findall(r"\\label\{([^}]+)\}",source)
    refs=re.findall(r"\\(?:ref|eqref)\{([^}]+)\}",source)
    assert len(labels)==len(set(labels))
    assert set(refs)<=set(labels)
    assert source.count(r"\begin{proof}")==source.count(r"\end{proof}")==38
    assert {"thm:v21-paired-limits","cor:v21-breadth","thm:v21-sequential",
            "prop:v21-shareclock","thm:v21-critical"}<=set(labels)
    bib=(path.parent/"v20-gate4-siam-review/references.bib").read_text(encoding="utf-8")
    keys=set(re.findall(r"^@\w+\{([^,]+),",bib,re.M))
    cites={key for group in re.findall(r"\\cite\{([^}]+)\}",source) for key in group.split(",")}
    assert cites<=keys
    abstract=source.split(r"\begin{abstract}",1)[1].split(r"\end{abstract}",1)[0]
    assert len(re.sub(r"\$[^$]+\$","FORMULA",abstract).split())<=250
    print("PASS: V21 source labels, proof environments, citations and abstract length")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
    check_source()
