"""Rebuild the preprint in an isolated directory, leaving the frozen PDF intact."""
from pathlib import Path
from hashlib import sha256
import json
import re
import shutil
import subprocess
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
BUNDLE = ROOT / "third_party/siam"
BUILD = ROOT / "build"


def main():
    BUILD.mkdir(exist_ok=True)
    manifest = json.loads((BUNDLE / "PROVENANCE.json").read_text(encoding="utf-8"))
    archive = BUNDLE / "siamonline_250211_complete.zip"
    if sha256(archive.read_bytes()).hexdigest() != manifest["complete_archive_sha256"]:
        raise RuntimeError("SIAM archive digest mismatch")
    with tempfile.TemporaryDirectory(dir=BUILD) as tmp:
        work = Path(tmp)
        shutil.copyfile(ROOT / "paper/paper.tex", work / "paper.tex")
        shutil.copytree(ROOT / "paper/figures", work / "figures")
        with zipfile.ZipFile(archive) as bundle:
            for name in ("siamonline250211.cls", "siamplain.bst"):
                payload = bundle.read(name)
                if sha256(payload).hexdigest() != manifest["members_sha256"][name]:
                    raise RuntimeError(name)
                (work / name).write_bytes(payload)

        def run(*args):
            proc = subprocess.run(args, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if proc.returncode:
                raise RuntimeError(proc.stdout.decode("utf-8", errors="replace")[-2500:])

        def compile_once():
            run("pdflatex", "-interaction=nonstopmode", "-no-shell-escape",
                "-halt-on-error", "paper.tex")
            return (work / "paper.log").read_text(encoding="utf-8", errors="replace")

        compile_once()
        run("bibtex", "paper")
        compile_once()
        log = compile_once()
        if "Label(s) may have changed" in log:
            log = compile_once()
        if re.search(r"undefined references|(?:Citation|Reference) .* undefined|"
                     r"Label\(s\) may have changed|multiply defined", log, re.I):
            raise RuntimeError("Check references and citations")
        shutil.copyfile(work / "paper.pdf", BUILD / "rebuilt.pdf")
        print("PASS pdfLaTeX and BibTeX, build/rebuilt.pdf")


if __name__ == "__main__":
    main()
