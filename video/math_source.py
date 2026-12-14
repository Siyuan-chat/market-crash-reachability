"""Single source for the pdfLaTeX equations used in the film and GIF."""
from pathlib import Path
import math, re

ROOT=Path(__file__).resolve().parent
PREAMBLE=r"""\documentclass[12pt]{article}
\usepackage{amsmath,amssymb,lmodern}
\usepackage[T1]{fontenc}
\renewcommand{\familydefault}{\sfdefault}
\SetSymbolFont{operators}{normal}{OT1}{lmss}{m}{n}
\DeclareSymbolFont{sansletters}{OT1}{lmss}{m}{sl}
\newcount\charindex
\def\assignletters#1#2{%
  \charindex=#1
  \loop
    \mathcode\charindex=\numexpr"7000+256*\symsansletters+\charindex\relax
    \advance\charindex by1
  \ifnum\charindex<#2 \repeat}
\assignletters{65}{91}
\assignletters{97}{123}
\newcommand{\dd}{\mathop{}\!\mathrm{d}}
\newcommand{\cents}{\text{\textcent}}
\pdfhorigin=0pt
\pdfvorigin=0pt
\pdfinfoomitdate=1
\pdftrailerid{}
\pagestyle{empty}
\newbox\equationbox
\newcommand{\frameeq}[2]{%
  \setbox\equationbox=\hbox{\kern4pt$\displaystyle #2$\kern4pt}%
  \pdfpagewidth=\wd\equationbox
  \pdfpageheight=\dimexpr\ht\equationbox+\dp\equationbox+8pt\relax
  \shipout\vbox{\kern4pt\box\equationbox\kern4pt}%
}
\begin{document}"""
# A line holds one slide element. @tokens come from the model.
ROWS=r"""
impact \text{Buy impact}=1-e^{-0.20}\approx @jump
still \dd A=\dd X=0 \quad\Longrightarrow\quad \dd P=0
gap \dd P=\dd X-(P-1)\,\dd A
retained \text{Retained}=e^{-0.20}\approx @keep\%
terminal 1+@left-@jump\approx @final
ledgerLabel \text{B}\enspace\cdot\enspace\text{net purchases }X
priceLabel \text{B}\enspace\cdot\enspace\text{price }P
area 1-P(T)=\int_0^T(P-1)\,\dd A\quad\Longrightarrow\quad L=\int_0^T X\,\dd A+O(M^3)\qquad p=K=1
dollarVsShares X_\mathrm{B}=0\qquad\Delta\theta_\mathrm{B}=\int\frac{\dd X_\mathrm{B}}{P_\mathrm{B}}
roundCost \Delta\theta_i=0\quad\Longrightarrow\quad X_i(T)\ge 0
decay \dd\mathcal{W}=-\kappa\sum_i\frac{(S_i-F)^2}{g(S_i)}\,\dd A_i\le 0
seventy Q\le 10(0.30)^2=@reject<1
distanceDef \mathfrak{D}_{\alpha,\delta}(t,q)=\inf\!\left\{ M_f\,:\,q_T\in\mathcal K_{\alpha,\delta}\right\}
activity \text{Activity }v
halfActivity b_i
totalActivity 2b_i
leftTent X(v)\le v
rightTent X(v)\le 2b_i-v
tentArea \int_0^{2b_i} X(v)\,\dd v\le b_i^2
meanShare \sum_i b_i=1\quad\Longrightarrow\quad \min_i b_i\le \frac{1}{N}
capacity \Gamma_1\le\frac{1}{N^2}
leading V(M)=K\Gamma M^2+O(M^3)
critical M_{\mathrm{crit}}\sim\sqrt{\frac{\delta}{K\Gamma}}
cubic \delta^{1/3}\qquad 0\le p<1
quartic \delta^{1/4}\qquad p=1
powerHeader \text{Proof}\quad\cdot\quad p<2\quad\cdot\quad x=\frac{\text{price}}{\text{fundamental}}
dynamics \dd x_i=x_i^{p-1}\,\dd u_i+K(1-x_i)\,\dd a_i
symbols \text{Signed dollars }u\qquad\cdot\qquad\text{Gross dollars }a\qquad\cdot\qquad x_i(0)=1
chain \nu=2-p\quad\Longrightarrow\quad \dd(x_i^\nu)=\nu x_i^{1-p}\,\dd x_i
potential Q=\sum_i x_i^\nu
change \dd Q=
cancel \nu\sum_i\dd u_i
remains {}+\nu K\sum_i x_i^{1-p}(1-x_i)\,\dd a_i
geometry \text{Boundary geometry}\quad\cdot\quad p=0
axisOne x_1
axisTwo x_2
benchmark (1,1)
disk Q\le 1
initial Q(0)=N
boundary \sum_i x_i^\nu\le 1\quad\Longrightarrow\quad x_i\le 1
drift \dd Q=\nu K\sum_i x_i^{1-p}(1-x_i)\,\dd a_i
sign 1-x_i\ge 0\quad\Longrightarrow\quad \dd Q\ge 0
barrier Q(t)\ge 1
fullHeader \text{Full coverage}\quad\cdot\quad p<2
ten \text{Ten assets}\quad\cdot\quad p=0
upper Ne^{-\nu\delta}
floor \text{Floor}\quad Q=1
lossLabel \text{Common log loss }\delta
condition L_i=-\log x_i\ge\delta
powers x_i\le e^{-\delta}\quad\Longrightarrow\quad x_i^\nu\le e^{-\nu\delta}
squeeze 1\le Q\le Ne^{-\nu\delta}
takeLog 0\le\log N-\nu\delta
ceiling \delta\le\frac{\log N}{2-p}
remainingPrice \max_i x_i\ge\frac{1}{\sqrt{10}}\approx @remaining\%
radiusHeader \text{Complete graph}\quad\cdot\quad N=10\quad\cdot\quad p=0
norm R^2=\sum_i x_i^2
radial x_i=R\sqrt{Y_i}\qquad\sum_i Y_i=1
direction H=\sum_i\sqrt{Y_i}\le\sqrt{10}
radiusLaw \frac{\dd R}{\dd t}=\rho(H-R)
gross \text{Equal activity rates}\quad\cdot\quad \rho=K a_0
permutation \text{Permutation preserves }H.
weight W(t)=\psi(x_{\mathrm{high}})-\psi(x_{\mathrm{low}})
psi \psi(x)=x(x-1)
equalCut \int_{t_{j-1}}^{t_j} W(t)\,\dd t\quad\text{equal in each stage}
radialLedger X_i(T)=\frac{x_i(T)^2-1}{2}+\rho\int_0^T\psi(x_i(t))\,\dd t
sumZero X_1=\cdots=X_{10}\quad\text{and}\quad\sum_i X_i=0
allZero X_i(T)=0\quad\text{for all }i
replayHalf \text{Numerical replay}\quad\cdot\quad K=\frac{1}{75}
priceHalf x_1(T)=\cdots=x_{10}(T)\approx @half
halfRadius R(T)=\frac{\sqrt{10}}{2}
symmetric Y_i(T)=\frac{1}{10}\quad\Longrightarrow\quad x_i(T)=\frac{1}{2}
resource K=4\times10^{-18}\qquad M=2\times10^{19}
bracket \log 2\le\delta^*\le\frac{1}{2}\log 10
nineHeader \text{Nine targets}\quad\cdot\quad p=0\quad\cdot\quad\text{no bands}
replayNine \text{Numerical replay}\quad\cdot\quad q=@severe
tinyPrice \text{Target price}\approx @tiny\%\text{ of its start}
targets \sqrt{Y_1}=\cdots=\sqrt{Y_9}=q
lastWeight Y_{10}=1-9q^2
normLimits 1\le R\le\sqrt{10}
limit 0<qR\le q\sqrt{10}\longrightarrow 0
targetLabel \text{Target price }x
excursion 1.10\longrightarrow1.10+\varepsilon\longrightarrow1.10
flow \frac{\dd x}{\dd z}=\pm\frac{1}{x}-2(x-1)
buyDensity \frac{x}{1-2x(x-1)}
sellDensity \frac{x}{1+2x(x-1)}
surplus \text{Net purchase}\quad +@surplus\cents
pairHeader \text{Matched pair}\quad\cdot\quad p=0\quad K=2
comp y
target x
band \text{Rolling band}\quad\pm25\%
initialMove x\colon 1\longrightarrow 1.10
firstBuy B_0\approx @first\cents
threeQuarters \frac{3}{4}
ninths \frac{9}{16}
net J(\varepsilon)=\text{buy}-\text{sell}>0
balance B_0+@cycles\,J(\varepsilon)=D_1+D_2
amplitude \varepsilon\approx @eps\quad\cdot\quad @sales\cents\ \text{in sales}
firstClose \text{Close 1}\quad\frac{3}{4}\quad\cdot\quad @closeone\cents\ \text{left}
secondClose \text{Close 2}\quad\frac{9}{16}\quad\cdot\quad @closetwo\cents\ \text{left}
pairCost X(T)=0\qquad M_{\mathrm{pair}}<4
breadthHeader \text{Complete graph}\quad\cdot\quad p=0\quad K=2
breadthLabel \text{Maximum count }k^*\quad\cdot\quad N\text{ assets}
matching m=\left\lfloor\frac{N}{2}\right\rfloor
cost M<4m
general m\le k^*\le N-1
count 5\le k^*\le 9
premise \text{Assume every first close is }\frac{3}{4}.
next (1-\ell)(1+\ell)=1-\ell^2<1
secondBand \frac{3}{4}\times1.25=\frac{15}{16}
positive x_i<1\ \text{for all }i\quad\Longrightarrow\quad\dd Q\ge 0
reduce \text{A second universal fall would reduce }Q.
exclusion k^*\le N-1
index G=(x_1\cdots x_{10})^{1/10}
squareIndex G^2<\frac{9}{16}\times1.23
indexBound G<0.84
decline \text{Index decline}>16\%
computedG \text{Numerical replay}\quad\cdot\quad G\approx @index
distance \frac{1}{2}\sum_i |X_i|\ \le\ \text{distance}\ \le\ \text{cost of completion}
exact @lower\cents\ \le\ \text{distance}\ \le\ @upper\cents
"""

def values():
    import model, paired_cycles, global_paths
    H=global_paths.halving()
    N=global_paths.severe()
    d=paired_cycles.solve()
    a=model.triangle(False,10*model.Z,100)
    distance=model.distance()[8]
    r=math.exp(-a["z"])
    q=-math.expm1(-a["z"])
    from bounds import budget_curve
    reject=float(budget_curve(-math.log(.30)))
    assert abs(reject-10*.30**2)<1e-13 and reject<1
    return dict(reject=f"{reject:.1f}",jump=f"{q:.2f}",keep=f"{100*r:.0f}",left=f"{q*r:.2f}",final=f"{a['price'][200,1]:.2f}",
        remaining=f"{100/math.sqrt(10):.1f}",half=f"{H['terminal'][0]:.2f}",severe=f"{N['q']:.2f}",
        tiny=f"{100*N['terminal'][0]:.1f}",surplus=f"{100*d['J']:.2f}",first=f"{100*d['B0']:.1f}",
        cycles=str(d["L"]),eps=f"{d['eps']:.3f}",sales=f"{100*d['Dstar']:.1f}",
        closeone=f"{100*d['X'][d['ends'][-2]]:.1f}",closetwo=f"{100*abs(d['X'][-1]):.1f}",
        index=f"{global_paths.rolling()['G']:.3f}",lower=f"{100*distance['lower']:.0f}",
        upper=f"{100*distance['upper']:.0f}")

def source():
    data=values()
    lines=[PREAMBLE]
    seen=set()
    for line in ROWS.strip().splitlines():
        key,formula=line.split(' ',1)
        assert key not in seen
        seen.add(key)
        formula=re.sub(r"@([a-z]+)",lambda m:data[m[1]],formula)
        lines.append(r"\frameeq{"+key+"}{"+formula+"}")
    return "\n".join(lines+[r"\end{document}",""])

if __name__=="__main__":
    tex=source()
    (ROOT/"Equations.tex").write_text(tex,encoding="ascii",newline="\n")
    print(tex.count(r"\frameeq{"),"equations sourced from the model and the film script")
