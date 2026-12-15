"""Record LaTeX's actual numbering and BibTeX output for the static HTML build."""
import hashlib
import json
from pathlib import Path
import re

SITE = Path(__file__).resolve().parent
PAPER = SITE.parent / 'paper'
INDEX = SITE / 'article-index.json'


def digest():
    h = hashlib.sha256()
    for path in sorted([*PAPER.glob('*.tex'), PAPER / 'references.bib']):
        h.update(path.name.encode())
        h.update(path.read_text(encoding='utf8').encode())
    return h.hexdigest()


def refresh():
    build = PAPER / 'build'
    aux = (build / 'paper.aux').read_text(encoding='utf8')
    nums = dict(re.findall(r'\\newlabel\{([^}]+)\}\{\{([^}]*)\}\{\d+\}', aux))
    bbl = (build / 'paper.bbl').read_text(encoding='utf8').split(r'\end{thebibliography}')[0]
    bib = re.split(r'\\bibitem\{([^}]+)\}', bbl)[1:]
    refs = {k: ' '.join(s.split()) for k, s in zip(bib[::2], bib[1::2])}
    citations = dict(re.findall(r'\\bibcite\{([^}]+)\}\{(\d+)\}', aux))
    if len(nums) != 272 or len(refs) != 28 or any(citations[k] != str(i) for i, k in enumerate(refs, 1)):
        raise ValueError("Check LaTeX and BibTeX output for this edition")
    payload = dict(source=digest(), numbers=nums, bibliography=refs)
    INDEX.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + '\n', encoding='utf8', newline='\n')
    print(f'Indexed {len(nums)} cross-references and {len(refs)} publications')


if __name__ == '__main__':
    refresh()
