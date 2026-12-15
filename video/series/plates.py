"""Compile original series equations, without writing to any overview directory."""
from pathlib import Path
import sys, shutil, argparse
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
import compile_math
B=HERE.parents[1]/'build'/'series'
formulae=r"""
expect \mathbb E[C_{\rm round\ trip}]\ge 0
close X_i(T)=0\quad (i=1,\ldots,N)
buy P=2-e^{-s}
sell P=(2-e^{-0.20})e^{-s}
holding \Delta\theta_{\rm B}=\int\frac{\dd X_{\rm B}}{P_{\rm B}}
value P_T=1-(1-e^{-0.20})^2
areaForward \int X_{\rm B}\,\dd A_{\rm B}=+z^2
areaReverse \int X_{\rm B}\,\dd A_{\rm B}=-z^2
small L_{\rm B}=\int X_{\rm B}\,\dd A_{\rm B}+O(M^3)
trap \Delta I=\frac{X_{\rm in}+X_{\rm out}}{2}\,\Delta A
terms +2z^2-z^2=+z^2
four z^2=(0.02)^2=0.0004
sum Q=\sum_{i=1}^{10}x_i^2,\qquad x_i=\frac{S_i}{F}
cancel \dd Q=2\sum_i\dd u_i+2K\sum_ix_i(1-x_i)\,\dd a_i
cancelled \sum_i\dd u_i=0
force Q=1\quad\Longrightarrow\quad x_i\le1\quad\Longrightarrow\quad\dd Q\ge0
ceiling d\le1-\frac{1}{\sqrt{10}}\approx68.38\%
excluded Q\le 10(0.30)^2=0.90<1
half K=4\times10^{-18}\qquad M=2\times10^{19}
nine K=10^{-17}\qquad M=10^{20}
quartic M_{\rm crit}=\Theta(\delta^{1/4})\quad p=1
cubic M_{\rm crit}=\Theta(\delta^{1/3})\quad 0\le p<1
scale \int(2X)\,\dd(2A)=4\int X\,\dd A
capacity M_{\rm crit}\sim\sqrt{\frac{D_F}{\kappa\Gamma_\alpha}}\,\sqrt{\delta}
hybrid \dd y=\dd X-\kappa y\,\dd A-\rho y\,\dd t
decay y(t)=y(0)e^{-\rho t}
pause y(t)=y(0)
clock q_i=\frac{1}{81}\sum_{j=1}^9(9.5-j)\sigma_{ij}=0
triangle p_i=\int X_i\,\dd A_i=\frac{1}{81}
robust M_{\rm crit}=\Theta(\sqrt{\delta})
unequal \rho_1=2,\quad\rho_2=0.5,\quad\kappa=0.7
higher L_i=c_i M+O(M^2),\quad c_i>0
target L_i\ge0.0002\qquad X_i(T)=0
closure \tfrac12\sum_i |X_i|=\tfrac12(0+2+2)\cents=2\cents
lower 2\cents\le\mathfrak D
both 2\cents\le\mathfrak D\le2\cents
zeros \mathfrak D=0
days x(20)=\tfrac34\quad\longrightarrow\quad x(40)=\tfrac9{16}
bandcap 0.75\times1.25=0.9375<1
bracket 5\le k^*\le9
""".strip()
def source():
    lines=(HERE.parent/'Equations.tex').read_text('ascii').splitlines()
    keys={'still','gap','roundCost','radial','limit','distanceDef','potential','critical'}
    kept=[l for l in lines if l.startswith('\\frameeq{') and l.split('{')[1].split('}')[0] in keys]
    assert len(kept)==len(keys)
    src=lines[:lines.index(r'\begin{document}')+1]+kept
    for text in formulae.splitlines():
        k,eq=text.split(' ',1)
        src.append(r'\frameeq{'+k+'}{'+eq+'}')
    import ast
    def formula_set(name):
        tree=ast.parse((HERE.parent/(name+'.py')).read_text('utf8'))
        return ast.literal_eval(next(n.value for n in tree.body if isinstance(n,ast.Assign) and
                                getattr(n.targets[0],'id',None)=='FORMULAS'))
    for k,eq in (formula_set("threshold") | formula_set("contrast")).items():
        src.append(r'\frameeq{'+k+'}{'+eq+'}')
    return '\n'.join(src+[r'\end{document}',''])
if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--use-saved',action='store_true')
    a=cli.parse_args()
    B.mkdir(parents=True,exist_ok=True)
    compile_math.ROOT=B
    compile_math.FOLDER=B/'build'/'latex'
    (B/'Equations.tex').write_text(source(),encoding='ascii',newline='\n')
    if a.use_saved:shutil.copyfile(HERE/'Equations.pdf',B/'Equations.pdf')
    compile_math.build(a.use_saved)
    if not a.use_saved:shutil.copyfile(B/'Equations.pdf',HERE/'Equations.pdf')
