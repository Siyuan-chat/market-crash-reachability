"""Deterministic public-documentation checks; no network or LLM required."""
from pathlib import Path
from urllib.parse import unquote, urlsplit
from hashlib import sha256
import json
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
PRIMARY = ['README.md', 'REPRODUCE.md', 'CONTRIBUTING.md',
           'docs/REPOSITORY_STRUCTURE.md', 'docs/STATUS.md',
           'docs/RESEARCH_OVERVIEW.md', 'docs/RESULTS_AND_EVIDENCE.md',
           'docs/REPRODUCIBILITY.md', 'docs/VERSIONS.md', 'formal/README.md',
           'submission/README.md', 'submission/v14-turnover-dissipation/README.md',
           'submission/v20-gate4-siam-review/README.md', 'submission/v21-analytical-reachability/README.md', 'docs/README.md',
           'research/README.md', 'verification/README.md', 'scripts/README.md',
           'release/README.md']
REVIEW = 'submission/v20-gate4-siam-review'
V21_SOURCE = ROOT / 'submission/v21-analytical-reachability/main.tex'
V22_SOURCE = ROOT / 'submission/v22-triple-crash-criteria/main.tex'
REVIEW_FILES = ('V20_EN_SIAM_Review.pdf', 'V20_EN_SIAM_Review.docx',
                'V20_EN_SIAM_Review_Source.zip')
# Historical technical records and manuscript disclosures are checked for links,
# but current-version/workflow rules apply only to the explicit primary set.
KNOWN_DOIS = {'10.5281/zenodo.' + x for x in
              ('23444647', '23428183', '23427879', '23438609', '23427880', '23478787')}
KNOWN_DOIS.add('10.2139/ssrn.7622079')

def check():
    errors = []
    files = subprocess.check_output(['git', 'ls-files', '--cached', '--others',
                                     '--exclude-standard'], cwd=ROOT, text=True).splitlines()
    checked = 0
    for name in sorted(set(files)):
        path = ROOT / name
        if path.suffix.lower() != '.md' or not path.is_file():
            continue
        source = path.read_text(encoding='utf-8')
        # Inline links/images and reference definitions; ignore fenced code.
        source = re.sub(r'(?ms)^\s*```.*?^\s*```[^\n]*', '', source)
        # Inline-code spans are literal text, not Markdown links; a mathematical
        # expression such as `[...](...-1)` is not a filesystem target.
        source = re.sub(r'(?<!`)(`+)(?!`)(.*?)\1(?!`)', '', source,
                        flags=re.DOTALL)
        targets = re.findall(r'!?\[[^\]\n]*\]\(\s*(<[^>]+>|[^\s)]+)', source)
        targets += re.findall(r'(?m)^\s*\[[^\]]+\]:\s*(<[^>]+>|\S+)', source)
        for target in targets:
            target = target.strip('<>')
            if urlsplit(target).scheme or target.startswith('//'):
                continue
            asset = unquote(target.split('#', 1)[0].split('?', 1)[0])
            resolved = path.parent / asset if asset else path
            if not resolved.exists():
                errors.append(f'{name}: missing link target {target}')
            elif '#L' in target and resolved.is_file():
                line = re.fullmatch(r'L(\d+)(?:-L(\d+))?', target.split('#', 1)[1])
                if line:
                    last = int(line.group(2) or line.group(1))
                    if not 1 <= int(line.group(1)) <= last <= len(resolved.read_text(encoding='utf-8').splitlines()):
                        errors.append(f'{name}: invalid line anchor {target}')
            elif '#' in target and resolved.suffix.lower() == '.md':
                fragment = unquote(target.split('#', 1)[1])
                headings = re.findall(r'(?m)^#{1,6}\s+(.+?)\s*#*$', resolved.read_text(encoding='utf-8'))
                slugs = {re.sub(r'[^\w\s-]', '', h.lower()).replace(' ', '-') for h in headings}
                if fragment and fragment not in slugs:
                    errors.append(f'{name}: missing heading anchor {target}')
        checked += 1
    for name in PRIMARY:
        source = (ROOT / name).read_text(encoding='utf-8')
        for pattern in (r'(?i)current public English preprint: V13',
                        r'(?i)latest English preprint \(V13',
                        r'(?i)Unpublished draft; not the preferred citable preprint',
                        r'(?i)authoritative execution queue',
                        r'(?i)continue autonomously through this queue',
                        r'(?i)V14.{0,30}(?:is fully|entirely) Lean.formalized',
                        r"(?i)V14(?:'s)? (?:five )?additions (?:are |have been )Lean.formalized",
                        r'(?i)V14.{0,30}(?:journal.accepted|has a DOI)'):
            if re.search(pattern, source):
                errors.append(f'{name}: contradictory or operational text: {pattern}')
        for doi in re.findall(r'10\.\d{4,9}/[-._;()/:A-Za-z0-9]+', source):
            doi = doi.rstrip(').,;:')
            if doi not in KNOWN_DOIS:
                errors.append(f'{name}: unreviewed DOI {doi}')
        for command_path in re.findall(r'python\s+((?:scripts|verification|formal|research)/[\w/.-]+\.py)', source):
            if not (ROOT / command_path).is_file():
                errors.append(f'{name}: missing reproduction program {command_path}')
    readme = (ROOT / 'README.md').read_text(encoding='utf-8')
    # Historical edition downloads belong in the archive pages, not the homepage.
    for page in ('submission/README.md', 'docs/STATUS.md', 'docs/VERSIONS.md'):
        source = (ROOT / page).read_text(encoding='utf-8')
        if 'V20' not in source or 'Gate 4' not in source:
            errors.append(f'{page}: missing historical V20 English edition')
        # Preserve the V20 rendered downloads; the V21 mathematical source is separately required.
        paths = re.findall(r'\]\(([^)\s]+)\)', source)
        links = {((ROOT / page).parent / unquote(urlsplit(link).path)).resolve()
                 for link in paths if not urlsplit(link).scheme}
        if 'V21' not in source or V21_SOURCE not in links:
            errors.append(f'{page}: missing historical V21 source link')
        if 'V22-R7' not in source or V22_SOURCE not in links:
            errors.append(f'{page}: missing current V22-R7 source link')
        for filename in REVIEW_FILES:
            if (ROOT / REVIEW / filename) not in links:
                errors.append(f'{page}: missing direct link to {filename}')
    # The public homepage identifies a single current paper and routes older
    # editions to the archive. The PDF is published by the pinned build.
    for required in ('V22-R7 Final',
                     'submission/v22-triple-crash-criteria/V22_R7_Final_Full.tex',
                     'submission/v22-triple-crash-criteria/main.tex',
                     'submission/v22-triple-crash-criteria/V22_R7_Final.pdf',
                     'docs/VERSIONS.md', 'REPRODUCE.md',
                     'docs/REPOSITORY_STRUCTURE.md', 'not Lean-formalized'):
        if required not in readme:
            errors.append('README.md: missing required final-paper marker ' + required)
    for forbidden in ('translations/zh-CN/', 'translations/ja/',
                      'V20_EN_SIAM_Review.pdf', 'V20_EN_SIAM_Review.docx',
                      'V20_EN_SIAM_Review_Source.zip'):
        if forbidden in readme:
            errors.append('README.md: historical edition should be linked from the archive: ' + forbidden)
    # The tracked manuscript PDF and its build provenance must agree even
    # when a documentation-only commit follows the scientific source commit.
    record_path = ROOT / 'submission/v14-turnover-dissipation/manuscript-build.json'
    pdf_path = ROOT / 'submission/v14-turnover-dissipation/manuscript.pdf'
    try:
        record = json.loads(record_path.read_text(encoding='utf-8'))
        pdf_bytes = pdf_path.read_bytes()
        if not pdf_bytes.startswith(b'%PDF-'):
            errors.append('V14 manuscript PDF has no PDF header')
        if sha256(pdf_bytes).hexdigest() != record.get('pdf_sha256'):
            errors.append('V14-R1 PDF SHA-256 differs from manuscript-build.json')
        if len(pdf_bytes) != record.get('pdf_size'):
            errors.append('V14-R1 PDF size differs from manuscript-build.json')
        if not record.get('source_commit') or not record.get('workflow_run'):
            errors.append('V14-R1 PDF build provenance is incomplete')
        if record.get('problems'):
            errors.append('V14-R1 PDF build metadata reports problems')
    except (OSError, json.JSONDecodeError, TypeError) as exc:
        errors.append('V14-R1 PDF provenance unreadable: ' + str(exc))
    current = (ROOT / 'CITATION.cff').read_text(encoding='utf-8')
    software, separator, paper = current.partition('preferred-citation:')
    if not separator or not all(x in paper for x in (
            'V22-R7 Final', 'V22_R7_Final.pdf', '9d23b3ba6d128d8d8b2a87c6f686c7004f210cb1',
            'When Can Markets Crash Without News?')) or re.search(r'(?m)^ +doi:', paper):
        errors.append('CITATION.cff: final preprint identity mismatch')
    # Keep the original software / V13 pairing pinned to the frozen record.
    historical = ROOT / 'release/CITATION-software.cff'
    if sha256(historical.read_bytes()).hexdigest() != '7e3107bfd6668a6f1d5b124023e3b7713c70452a27063294419b9199b230c99a':
        errors.append('Historical software citation has changed')
    citation = historical.read_text(encoding='utf-8')
    for key in ('version', 'commit', 'doi'):
        field = re.search(rf'(?m)^{key}: .+$', citation).group(0)
        if field not in software.splitlines():
            errors.append('CITATION.cff: archived software identity mismatch for ' + key)
    for identity in ('1.0.0rc1+git.d6e2606', 'd6e2606590f955a6287c6945488a080e5acab004',
                     '10.5281/zenodo.23428183', '10.5281/zenodo.23444647'):
        if identity not in citation:
            errors.append('CITATION.cff: missing fixed identity ' + identity)
    for identity_pattern in (r'(?m)^doi: 10\.5281/zenodo\.23428183$',
                             r'(?m)^  doi: 10\.5281/zenodo\.23444647$'):
        if not re.search(identity_pattern, citation):
            errors.append('CITATION.cff: software/paper DOI role mismatch')
    for forbidden in ('AGENTS.md', 'formal/CODEX_EXECUTION_PLAN.md'):
        if (ROOT / forbidden).exists():
            errors.append('Obsolete tracked workflow file: ' + forbidden)
    for error in errors:
        print('FAIL:', error)
    print(f'Checked {checked} Markdown files and {len(PRIMARY)} authoritative documents; {len(errors)} error(s)')
    return bool(errors)

if __name__ == '__main__':
    raise SystemExit(check())
