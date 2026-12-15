"""Verify the paper, the standalone source distribution, the Lean project and checks."""

from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / 'paper'


def main():
    sources = {'README.md', 'LICENSE', 'references.bib', 'figures/draw_figures.py'}
    for pattern in ('*.tex', '*.py', 'figures/Fig*.pdf'):
        sources.update(p.relative_to(PAPER).as_posix() for p in PAPER.glob(pattern))
    required = {'formal/Final.lean', 'formal/lakefile.toml', 'formal/lake-manifest.json',
                'formal/lean-toolchain', 'formal/axioms.txt'}
    required.update('paper/' + f for f in sources | {'paper.pdf', 'guide.pdf', 'source.zip'})
    for pattern in ('formal/Final/*.lean', 'checks/*.py'):
        required.update(p.relative_to(ROOT).as_posix() for p in ROOT.glob(pattern))
    seen = set()
    for line in (ROOT / 'SHA256SUMS').read_text(encoding='utf8').splitlines():
        digest, name = line.split('  ', 1)
        if name not in required or name in seen or sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f'Duplicate, unexpected or changed file: {name}')
        seen.add(name)
    if required != seen:
        raise ValueError(f'Missing from SHA256SUMS: {required - seen}')
    with ZipFile(PAPER / 'source.zip') as source:
        if sorted(source.namelist()) != sorted(sources):
            raise ValueError('Unexpected source archive inventory')
        for name in sources:
            if source.read(name) != (PAPER / name).read_bytes():
                raise ValueError(f'Source archive differs from paper/{name}')
    print(f'PASS {len(seen)} release files, {len(sources)} matching source files')


if __name__ == '__main__':
    main()
