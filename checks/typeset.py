"""Build the distributed paper and notation guide in isolation."""
from pathlib import Path
import json
import re
import shutil
import subprocess
import sys
import tempfile
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / "build"


def main():
    BUILD.mkdir(exist_ok=True)
    subprocess.run([sys.executable, str(ROOT / 'checks/release.py')], check=True)
    with tempfile.TemporaryDirectory(dir=BUILD) as tmp:
        work = Path(tmp)
        with ZipFile(ROOT / 'paper/source.zip') as source:
            source.extractall(work)
        proc = subprocess.run([sys.executable, 'build.py'], cwd=work,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if proc.returncode:
            raise RuntimeError(proc.stdout.decode('utf8', errors='replace')[-3200:])
        aux = (work / 'build/paper.aux').read_text(encoding='utf8')
        pages = {key: int(page) for key, page in
                 re.findall(r'\\newlabel\{([^}]+)\}\{\{[^}]*\}\{(\d+)\}', aux)}
        index = json.loads((ROOT / 'site/paper-pages.json').read_text(encoding='utf8'))
        for key, page in index.items():
            if pages.get(key) != page:
                raise ValueError(f'Site link for {key} expects {page}, found {pages.get(key)}')
        shutil.copyfile(work / 'paper.pdf', BUILD / 'rebuilt.pdf')
        shutil.copyfile(work / 'guide.pdf', BUILD / 'guide.pdf')
        print('PASS pdfLaTeX and BibTeX, build/rebuilt.pdf and build/guide.pdf')


if __name__ == '__main__':
    main()
