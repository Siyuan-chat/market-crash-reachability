"""Run inside 'lake env' after building Final. Check every named theorem."""
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parents[1] / "formal"
EXPECTED = {"Aggregate": 4, "Area": 34, "Distance": 13, "Endpoint": 7}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    sources = {p.relative_to(HERE) for p in HERE.rglob("*.lean")
               if ".lake" not in p.relative_to(HERE).parts}
    expected = {Path("Final.lean")} | {Path("Final", m + ".lean") for m in EXPECTED}
    if sources != expected:
        raise RuntimeError(f"Unexpected source inventory: {sources ^ expected}")
    version = subprocess.check_output(["lean", "--version"], text=True)
    pin = (HERE / "lean-toolchain").read_text().strip().split(":v")[-1]
    if "version " + pin + "," not in version:
        raise RuntimeError(version)
    names = []
    for module, count in EXPECTED.items():
        text = (HERE / "Final" / (module + ".lean")).read_text(encoding="utf8")
        if re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by)\b", text):
            raise RuntimeError(f"Review proof integrity in {module}")
        declared = re.findall(r"^theorem ([a-zA-Z0-9_]+)\b", text, re.M)
        if len(set(declared)) != count or len(declared) != count:
            raise RuntimeError(f"Theorem list changed in {module}")
        names += [f"Final.{module}.{name}" for name in declared]
    query = "import Final\n" + "".join(f"#print axioms {n}\n" for n in names)
    result = subprocess.run(["lean", "-DwarningAsError=true", "--stdin"], input=query,
                            cwd=HERE, stdout=subprocess.PIPE, encoding="utf8")
    if result.returncode:
        sys.exit(result.stdout or "Lean failed")
    found = re.findall(r"'(Final\.[^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|"
                       r"does not depend on any axioms)", result.stdout)
    if [name for name, _ in found] != names:
        sys.exit("Incomplete Lean axiom report\n" + result.stdout)
    for name, body in found:
        extra = {x.strip() for x in body.split(",") if x.strip()} - ALLOWED
        if extra:
            sys.exit(f"{name} uses {extra}")
    print(version.strip())
    print(result.stdout.strip())
    print(f"PASS {len(names)} named theorems, no additional axioms")


if __name__ == "__main__":
    main()
