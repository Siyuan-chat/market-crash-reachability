"""Check every frozen file and the correspondence between the paper and Lean."""
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def main():
    paths = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        if name in paths or sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Duplicate or changed file: {name}")
        paths.add(name)
    required = {"paper/paper.pdf", "paper/paper.tex", "formal/Final.lean",
                "formal/lakefile.toml", "formal/lake-manifest.json", "formal/lean-toolchain",
                "third_party/siam/siamonline_250211_complete.zip"}
    for folder, pattern in [("paper/figures", "*.pdf"), ("formal/Final", "*.lean"),
                            ("checks", "*.py")]:
        required.update(p.relative_to(ROOT).as_posix() for p in (ROOT / folder).glob(pattern))
    if paths != required:
        raise ValueError(f"Unexpected manifest contents: {paths ^ required}")
    print(f"PASS {len(paths)} frozen files")


if __name__ == "__main__":
    main()
