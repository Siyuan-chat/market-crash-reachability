"""From the source directory run python build.py or use the pdfLaTeX/BibTeX commands in README."""
from pathlib import Path
import os,shutil,subprocess,re
src=Path(__file__).resolve().parent
root=src.parent.parent
tex=root/'.tooling/tinytex/TinyTeX/bin/windows'
if tex.is_dir():
    os.environ['PATH']=str(tex)+os.pathsep+os.environ['PATH']
if (root/'preprint-qa/texmf').is_dir():
    os.environ['TEXMFHOME']=str(root/'preprint-qa/texmf')
target=src/'build'
target.mkdir(exist_ok=True)
for f in ['paper.tex','references.bib','mechanics.tex','supplement.tex','core_notation.tex','guide.tex','notation.tex','notation_main.tex',
          'notation_be.tex','notation_fgh.tex']:
    shutil.copy2(src/f,target/f)
(target/'figures').mkdir(exist_ok=True)
for fig in (src/'figures').glob('Fig*.pdf'):
    shutil.copy2(fig,target/'figures'/fig.name)
def call(prog,*parameters):
    print('Running',prog,flush=True)
    subprocess.run([prog,*parameters],cwd=target,check=True)
def latex():
    call('pdflatex','-interaction=nonstopmode','-no-shell-escape','-halt-on-error','-file-line-error','paper.tex')
latex()
call('bibtex','paper')
latex()
latex()
def log():return (target/'paper.log').read_text(encoding='utf8',errors='replace')
if 'Rerun to get' in log() or 'Label(s) may have changed' in log():latex()
problems=re.findall(r'^.*(?:undefined|multiply defined|Rerun to get|Fatal error|LaTeX Error|Missing character|Label\(s\) may have changed).*$',log(),re.I|re.M)
if problems:raise ValueError(problems[:12])
shutil.copy2(target/'paper.pdf',src/'paper.pdf')
print('Build OK',src/'paper.pdf')
for _ in range(3):
    call('pdflatex','-interaction=nonstopmode','-no-shell-escape','-halt-on-error','-file-line-error','guide.tex')
    report=(target/'guide.log').read_text(encoding='utf8',errors='replace')
    if not re.search('undefined|Rerun to get|may have changed|Missing character|multiply defined',report,re.I):
        break
else:
    raise ValueError("Check guide.log for unresolved references or missing glyphs.")
shutil.copy2(target/'guide.pdf',src/'guide.pdf')
print('Guide OK',src/'guide.pdf')
