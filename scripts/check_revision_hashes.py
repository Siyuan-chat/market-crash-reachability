"""Verify the frozen distribution, named revisions and the V20 reader files.

Historical manifests stay in place. Each revision can supersede only the
paths enumerated for it. Editorial R2 covers public guides and validation
scripts. The manuscript has its own separately pinned manifest.
"""
from __future__ import annotations

from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
READER_REVISION = ROOT / "release/SHA256SUMS_V20_EDITORIAL_R2"
V21_REVISION = ROOT / "release/SHA256SUMS_V21_SOURCE_R1"
V22_REVISION = ROOT / "release/SHA256SUMS_V22_SOURCE_R1"
V22_R2_REVISION = ROOT / "release/SHA256SUMS_V22_SOURCE_R2"
V22_R3_REVISION = ROOT / "release/SHA256SUMS_V22_SOURCE_R3"
V22_R4_REVISION = ROOT / "release/SHA256SUMS_V22_SOURCE_R4"
V22_R5_REVISION = ROOT / "release/SHA256SUMS_V22_SOURCE_R5"
V22_R5_READER = ROOT / "release/SHA256SUMS_V22_R5_READER_R1"
V22_R5_READER_FILES = {"README.md", "release/README.md", "scripts/check_revision_hashes.py"}
V22_R6_REVISION = ROOT / "release/SHA256SUMS_V22_SOURCE_R6"
V22_R7_REVISION = ROOT / "release/SHA256SUMS_V22_SOURCE_R7"
V22_R7_FINAL_REVISION = ROOT / "release/SHA256SUMS_V22_R7_FINAL"
V22_R7_FINAL_READER = ROOT / "release/SHA256SUMS_V22_R7_FINAL_READER"
V22_R7_FINAL_READER_FILES = {
    "README.md",
    "docs/VERSIONS.md",
    "REPRODUCE.md",
    "release/README.md",
    "scripts/check_revision_hashes.py",
    "scripts/check_documentation.py",
}
V22_SITE = ROOT / "release/SHA256SUMS_V22_R7_SITE"
V22_SITE_FILES = {
    ".github/workflows/pages.yml",
    "CITATION.cff",
    "README.md",
    "REPRODUCE.md",
    "docs/README.md",
    "docs/REPOSITORY_STRUCTURE.md",
    "docs/REPRODUCIBILITY.md",
    "docs/RESEARCH_OVERVIEW.md",
    "docs/RESULTS_AND_EVIDENCE.md",
    "docs/STATUS.md",
    "docs/VERSIONS.md",
    "release/README.md",
    "research/README.md",
    "scripts/README.md",
    "scripts/check_documentation.py",
    "scripts/check_revision_hashes.py",
    "site/README.md",
    "site/app.js",
    "site/build.py",
    "site/index.html",
    "site/mark.svg",
    "site/screen.css",
    "submission/README.md",
    "verification/README.md",
    "video/Cover.png",
    "video/English.srt",
    "video/Equations.pdf",
    "video/Preview.gif",
    "video/When-Can-Markets-Crash-Without-News.mp4",
}
V22_R7_FINAL_FILES = {
    "README.md",
    "docs/STATUS.md",
    "docs/VERSIONS.md",
    "release/README.md",
    "submission/README.md",
    "submission/v22-triple-crash-criteria/README.md",
    "submission/v22-triple-crash-criteria/VALIDATION.md",
    "scripts/check_revision_hashes.py",
    "submission/v22-triple-crash-criteria/main.tex",
    "submission/v22-triple-crash-criteria/appendix_r5.tex",
    "submission/v22-triple-crash-criteria/resource_extensions.tex",
    "submission/v22-triple-crash-criteria/paired_limits.tex",
    "submission/v22-triple-crash-criteria/hybrid_recovery.tex",
    "submission/v22-triple-crash-criteria/V22_R7_Final_Full.tex",
    "submission/v22-triple-crash-criteria/SOURCE_AUDIT_R7_FINAL.json",
}
V22_R7_FILES = {
    "README.md",
    "docs/STATUS.md",
    "docs/VERSIONS.md",
    "release/README.md",
    "submission/README.md",
    "submission/v22-triple-crash-criteria/README.md",
    "submission/v22-triple-crash-criteria/VALIDATION.md",
    "scripts/check_revision_hashes.py",
    "scripts/check_documentation.py",
    "submission/v22-triple-crash-criteria/REVIEW_RESPONSE_R7.md",
    "submission/v22-triple-crash-criteria/SOURCE_AUDIT_R7.json",
    "submission/v22-triple-crash-criteria/V22_R7_Full.tex",
    "submission/v22-triple-crash-criteria/appendix_r5.tex",
    "submission/v22-triple-crash-criteria/check_v22.py",
    "submission/v22-triple-crash-criteria/crash_distance.tex",
    "submission/v22-triple-crash-criteria/economic_scope.tex",
    "submission/v22-triple-crash-criteria/hybrid_recovery.tex",
    "submission/v22-triple-crash-criteria/main.tex",
    "submission/v22-triple-crash-criteria/path_criterion.tex",
    "submission/v22-triple-crash-criteria/sharp_critical_turnover.tex",
    "submission/v22-triple-crash-criteria/unified_criteria.tex",
}
V22_R6_FILES = {
    "README.md",
    "docs/STATUS.md",
    "docs/VERSIONS.md",
    "release/README.md",
    "submission/README.md",
    "submission/v22-triple-crash-criteria/README.md",
    "submission/v22-triple-crash-criteria/VALIDATION.md",
    "scripts/check_revision_hashes.py",
    "scripts/check_documentation.py",
    "submission/v22-triple-crash-criteria/SOURCE_AUDIT_R6.json",
    "submission/v22-triple-crash-criteria/V22_R6_Full.tex",
    "submission/v22-triple-crash-criteria/appendix_r5.tex",
    "submission/v22-triple-crash-criteria/check_v22.py",
    "submission/v22-triple-crash-criteria/heterogeneous_calendar.tex",
    "submission/v22-triple-crash-criteria/hybrid_recovery.tex",
    "submission/v22-triple-crash-criteria/main.tex",
    "submission/v22-triple-crash-criteria/paired_limits.tex",
    "submission/v22-triple-crash-criteria/path_criterion.tex",
    "submission/v22-triple-crash-criteria/resource_criterion.tex",
    "submission/v22-triple-crash-criteria/resource_extensions.tex",
    "submission/v22-triple-crash-criteria/sharp_critical_turnover.tex",
    "submission/v22-triple-crash-criteria/unified_criteria.tex",
    "submission/v22-triple-crash-criteria/REVIEW_RESPONSE_R6.md",
}
V22_R5_FILES = {
    "README.md",
    "docs/STATUS.md",
    "docs/VERSIONS.md",
    "release/README.md",
    "submission/README.md",
    "submission/v22-triple-crash-criteria/README.md",
    "submission/v22-triple-crash-criteria/VALIDATION.md",
    "scripts/check_revision_hashes.py",
    "scripts/check_documentation.py",
    "submission/v22-triple-crash-criteria/main.tex",
    "submission/v22-triple-crash-criteria/appendix_r5.tex",
    "submission/v22-triple-crash-criteria/path_criterion.tex",
    "submission/v22-triple-crash-criteria/sharp_critical_turnover.tex",
    "submission/v22-triple-crash-criteria/crash_distance.tex",
    "submission/v22-triple-crash-criteria/structural_criterion.tex",
    "submission/v22-triple-crash-criteria/resource_criterion.tex",
    "submission/v22-triple-crash-criteria/hybrid_recovery.tex",
    "submission/v22-triple-crash-criteria/check_v22.py",
    "submission/v22-triple-crash-criteria/SOURCE_AUDIT_R5.json",
}
V22_R4_FILES = {
    "README.md",
    "docs/STATUS.md",
    "docs/VERSIONS.md",
    "release/README.md",
    "submission/README.md",
    "submission/v22-triple-crash-criteria/README.md",
    "submission/v22-triple-crash-criteria/VALIDATION.md",
    "scripts/check_revision_hashes.py",
    "scripts/check_documentation.py",
    "submission/v22-triple-crash-criteria/main.tex",
    "submission/v22-triple-crash-criteria/crash_distance.tex",
    "submission/v22-triple-crash-criteria/check_v22.py",
    "submission/v22-triple-crash-criteria/SOURCE_AUDIT_R4.json",
}
V22_R3_FILES = {
    "README.md",
    "docs/STATUS.md",
    "docs/VERSIONS.md",
    "release/README.md",
    "submission/README.md",
    "submission/v22-triple-crash-criteria/README.md",
    "submission/v22-triple-crash-criteria/REVIEW_RESPONSE_R3.md",
    "submission/v22-triple-crash-criteria/SOURCE_AUDIT_R3.json",
    "submission/v22-triple-crash-criteria/VALIDATION.md",
    "submission/v22-triple-crash-criteria/appendix_r3.tex",
    "submission/v22-triple-crash-criteria/check_v22.py",
    "submission/v22-triple-crash-criteria/economic_scope.tex",
    "submission/v22-triple-crash-criteria/heterogeneous_calendar.tex",
    "submission/v22-triple-crash-criteria/hybrid_recovery.tex",
    "submission/v22-triple-crash-criteria/main.tex",
    "submission/v22-triple-crash-criteria/paired_limits.tex",
    "submission/v22-triple-crash-criteria/references_r1.bib",
    "submission/v22-triple-crash-criteria/sharp_critical_turnover.tex",
    "submission/v22-triple-crash-criteria/unified_criteria.tex",
    "scripts/check_revision_hashes.py",
    "scripts/check_documentation.py",
}
V22_R2_FILES = {
    "README.md",
    "submission/README.md",
    "docs/VERSIONS.md",
    "docs/STATUS.md",
    "release/README.md",
    "scripts/check_revision_hashes.py",
    "scripts/check_documentation.py",
    "submission/v22-triple-crash-criteria/main.tex",
    "submission/v22-triple-crash-criteria/sharp_critical_turnover.tex",
    "submission/v22-triple-crash-criteria/hybrid_recovery.tex",
    "submission/v22-triple-crash-criteria/check_v22.py",
    "submission/v22-triple-crash-criteria/README.md",
    "submission/v22-triple-crash-criteria/VALIDATION.md",
    "submission/v22-triple-crash-criteria/SOURCE_AUDIT_R2.json",
}
# R1 pins only new V22 source and explicitly named navigation/checker paths.
V22_FILES = {
    "README.md",
    "submission/README.md",
    "docs/VERSIONS.md",
    "docs/STATUS.md",
    "release/README.md",
    "scripts/check_revision_hashes.py",
    "scripts/check_documentation.py",
    "submission/v22-triple-crash-criteria/main.tex",
    "submission/v22-triple-crash-criteria/structural_criterion.tex",
    "submission/v22-triple-crash-criteria/resource_criterion.tex",
    "submission/v22-triple-crash-criteria/path_criterion.tex",
    "submission/v22-triple-crash-criteria/unified_criteria.tex",
    "submission/v22-triple-crash-criteria/criteria_figures.tex",
    "submission/v22-triple-crash-criteria/paired_limits.tex",
    "submission/v22-triple-crash-criteria/resource_extensions.tex",
    "submission/v22-triple-crash-criteria/references_r1.bib",
    "submission/v22-triple-crash-criteria/check_v22.py",
    "submission/v22-triple-crash-criteria/README.md",
    "submission/v22-triple-crash-criteria/VALIDATION.md",
    "submission/v22-triple-crash-criteria/SOURCE_AUDIT.json",
    "submission/v22-triple-crash-criteria/SOURCE_AUDIT_R1.json",
}
# Only these public guide/checker paths and the new V21 files may be pinned.
V21_FILES = {
    "README.md", "REPRODUCE.md", "docs/RESULTS_AND_EVIDENCE.md",
    "docs/STATUS.md", "docs/VERSIONS.md", "submission/README.md",
    "release/README.md", "scripts/check_revision_hashes.py",
    "scripts/check_documentation.py", "scripts/check_v21_analytic.py",
    "submission/v21-analytical-reachability/README.md",
    "submission/v21-analytical-reachability/main.tex",
    "submission/v21-analytical-reachability/paired_limits.tex",
    "submission/v21-analytical-reachability/resource_extensions.tex",
}
READER_FILES = {
    "CONTRIBUTING.md",
    "README.md",
    "REPRODUCE.md",
    "docs/README.md",
    "docs/REPOSITORY_STRUCTURE.md",
    "docs/REPRODUCIBILITY.md",
    "docs/RESEARCH_OVERVIEW.md",
    "docs/RESULTS_AND_EVIDENCE.md",
    "docs/STATUS.md",
    "docs/VERSIONS.md",
    "release/README.md",
    "research/README.md",
    "scripts/README.md",
    "scripts/check_documentation.py",
    "scripts/check_revision_hashes.py",
    "scripts/check_v20_review.py",
    "submission/README.md",
    "verification/README.md",
}
BASE = ROOT / "release/SHA256SUMS"
REVISION = ROOT / "release/SHA256SUMS_V14_R1"

# Independently pinned CURRENT editorial updates. Do not rewrite V14-R1's
# historic overlay: it records the V14 baseline and remains immutable.
CURRENT_EDITORIAL = ROOT / "release/SHA256SUMS_V20_EDITORIAL_R1"
# The original Lean CI workflow was pinned in the V12 release manifest.
# A separate one-file manifest records this *runner-only* installation repair.
LEAN_CI_WORKFLOW = ROOT / "release/SHA256SUMS_V20_LEAN_WORKFLOW_R1"
LEAN_CI_WORKFLOW_FILES = {".github/workflows/lean.yml"}
CURRENT_EDITORIAL_FILES = {
    "README.md",
    "docs/VERSIONS.md",
    "scripts/check_documentation.py",
    "submission/README.md",
    "scripts/check_revision_hashes.py",
}

# This explicit whitelist prevents a later revision from silently masking
# changed historical certificate, data or Lean files behind an overlay.
# Current-repository navigation and documentation QA are deliberately
# allowed editorial paths; no mathematical source, certificate, archived
# figure or formal Lean proof is added to this exception list.
REVISION_FILES = {
    ".github/workflows/tests.yml",
    ".github/workflows/v14.yml",
    "README.md",
    "REPRODUCE.md",
    "CONTRIBUTING.md",
    "docs/REPOSITORY_STRUCTURE.md",
    "docs/STATUS.md",
    "docs/RESEARCH_OVERVIEW.md",
    "docs/REPRODUCIBILITY.md",
    "scripts/check_documentation.py",
    "submission/README.md",
    "data/twin_ten_asset_benchmarks.json",
    "docs/TWIN_TEN_ASSET_REVISION_V1.md",
    "docs/VERSIONS.md",
    "scripts/build_v14_resource_bound.py",
    "scripts/check_revision_hashes.py",
    "scripts/check_v14_resource_bound.py",
    "submission/v14-turnover-dissipation/README.md",
    "submission/v14-turnover-dissipation/main.tex",
    "submission/v14-turnover-dissipation/shared.tex",
    "submission/v14-turnover-dissipation/twin_conservation_figure.tex",
    "verification/twin_ten_asset_benchmarks.py",
}


def read_manifest(path: Path) -> dict[str, str]:
    entries = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line:
            continue
        parts = line.split("  ", 1)
        if len(parts) != 2 or not re.fullmatch(r"[0-9a-f]{64}", parts[0]):
            raise AssertionError(f"Invalid digest record in {path}: {line!r}")
        digest, name = parts
        if name in entries:
            raise AssertionError(f"Duplicate digest path: {name}")
        loc = (ROOT / name).resolve()
        if not loc.is_relative_to(ROOT) or not loc.is_file():
            raise AssertionError(f"Digest path absent or unsafe: {name}")
        entries[name] = digest
    return entries


# Separate pin for a mechanical entrypoint-import reduction.  The frozen
# release manifest and its original formal proof files remain unchanged.
LEAN_IMPORT_PRUNE = ROOT / "release/SHA256SUMS_LEAN_IMPORT_PRUNE"
LEAN_ENTRY = "formal/lean/MarketCrash.lean"
EXPECTED_LEAN_IMPORTS = (
    "MarketCrash.MarketCut",
    "MarketCrash.RollingRate",
    "MarketCrash.OriginalDollarTurnover",
    "MarketCrash.OriginalSecondSession",
    "MarketCrash.ThreePulseUniform",
    "MarketCrash.QuadraticRateAttainment",
    "MarketCrash.OriginalABC",
    "MarketCrash.OriginalCertificateAssembly",
)


def read_lean_import_prune() -> dict[str, str]:
    if not LEAN_IMPORT_PRUNE.exists():
        return {}
    entries = read_manifest(LEAN_IMPORT_PRUNE)
    if set(entries) != {LEAN_ENTRY}:
        raise AssertionError("Lean import overlay must contain only the aggregate entrypoint")
    expected = "".join("import " + module + "\n" for module in EXPECTED_LEAN_IMPORTS)
    actual = (ROOT / LEAN_ENTRY).read_text(encoding="utf-8")
    if actual != expected:
        raise AssertionError("Lean entrypoint must contain only the eight validated imports")
    return entries


def main() -> None:
    frozen = read_manifest(BASE)
    if REVISION.exists():
        overlay = read_manifest(REVISION)
        if set(overlay) != REVISION_FILES:
            raise AssertionError(
                f"Revision manifest paths differ: missing={sorted(REVISION_FILES - set(overlay))}, "
                f"unexpected={sorted(set(overlay) - REVISION_FILES)}"
            )
        if overlay.get("README.md") == frozen["README.md"]:
            raise AssertionError("The revision must pin a new README checksum")
        if overlay.get("docs/VERSIONS.md") == frozen["docs/VERSIONS.md"]:
            raise AssertionError("The revision must pin new version information")
    else:
        overlay = {}

    # The V20 editorial layer may override only these five already whitelisted
    # documentation/checker paths. Never allow model, data, theorem, certificate,
    # prior manuscript or proof files into this overlay.
    if not CURRENT_EDITORIAL.is_file():
        raise AssertionError("Current editorial manifest is required")
    editorial = read_manifest(CURRENT_EDITORIAL)
    if set(editorial) != CURRENT_EDITORIAL_FILES:
        raise AssertionError(
            f"Current editorial manifest paths differ: "
            f"missing={sorted(CURRENT_EDITORIAL_FILES - set(editorial))}, "
            f"unexpected={sorted(set(editorial) - CURRENT_EDITORIAL_FILES)}"
        )
    if not CURRENT_EDITORIAL_FILES <= REVISION_FILES:
        raise AssertionError("Current editorial manifest has unreviewed paths")
    lean_import_prune = read_lean_import_prune()
    # Do not alter the frozen release manifest to modernize CI. The new layer
    # may override exactly the historical workflow YAML, never a Lean proof.
    if not LEAN_CI_WORKFLOW.is_file():
        raise AssertionError("Pinned Lean CI workflow manifest is required")
    lean_ci = read_manifest(LEAN_CI_WORKFLOW)
    if set(lean_ci) != LEAN_CI_WORKFLOW_FILES:
        raise AssertionError("Lean CI overlay may pin only the lean.yml workflow")

    reviewed = read_manifest(READER_REVISION)
    if set(reviewed) != READER_FILES:
        raise AssertionError(
            f"Editorial R2 manifest paths differ: missing={sorted(READER_FILES - set(reviewed))}, "
            f"unexpected={sorted(set(reviewed) - READER_FILES)}"
        )
    v21 = read_manifest(V21_REVISION)
    if set(v21) != V21_FILES:
        raise AssertionError("V21 source manifest must contain exactly the approved paths")
    v22 = read_manifest(V22_REVISION)
    if set(v22) != V22_FILES:
        raise AssertionError("V22 source manifest must contain exactly the approved paths")
    v22_r2 = read_manifest(V22_R2_REVISION)
    if set(v22_r2) != V22_R2_FILES:
        raise AssertionError("V22 R2 source manifest must contain exactly the approved paths")
    v22_r3 = read_manifest(V22_R3_REVISION)
    if set(v22_r3) != V22_R3_FILES:
        raise AssertionError("V22 R3 source manifest must contain exactly the approved paths")
    v22_r4 = read_manifest(V22_R4_REVISION)
    if set(v22_r4) != V22_R4_FILES:
        raise AssertionError("V22 R4 source manifest must contain exactly the approved paths")
    v22_r5 = read_manifest(V22_R5_REVISION)
    if set(v22_r5) != V22_R5_FILES:
        raise AssertionError("V22 R5 source manifest must contain exactly the approved paths")
    r5_reader = read_manifest(V22_R5_READER)
    if set(r5_reader) != V22_R5_READER_FILES:
        raise AssertionError("V22 R5 reader manifest may contain only the approved documentation/checker paths")
    v22_r6 = read_manifest(V22_R6_REVISION)
    if set(v22_r6) != V22_R6_FILES:
        raise AssertionError("V22 R6 source manifest must contain exactly the approved paths")
    v22_r7 = read_manifest(V22_R7_REVISION)
    if set(v22_r7) != V22_R7_FILES:
        raise AssertionError("V22 R7 source manifest must contain exactly the approved paths")
    v22_r7_final = read_manifest(V22_R7_FINAL_REVISION)
    if set(v22_r7_final) != V22_R7_FINAL_FILES:
        raise AssertionError("R7 Final manifest must contain exactly the approved paths")
    final_reader = read_manifest(V22_R7_FINAL_READER)
    if set(final_reader) != V22_R7_FINAL_READER_FILES:
        raise AssertionError("Final reader overlay must contain exactly the approved navigation paths")
    site = read_manifest(V22_SITE)
    if set(site) != V22_SITE_FILES:
        raise AssertionError("Site manifest must contain exactly the listed publication paths")
    expected_files = {**frozen, **overlay, **lean_import_prune, **editorial, **lean_ci, **reviewed, **v21, **v22, **v22_r2, **v22_r3, **v22_r4, **v22_r5, **r5_reader, **v22_r6, **v22_r7, **v22_r7_final, **final_reader, **site}
    mistakes = []
    for name, expected in expected_files.items():
        found = sha256((ROOT / name).read_bytes()).hexdigest()
        if found != expected:
            mistakes.append((name, expected, found))
    if mistakes:
        for name, expected, found in mistakes:
            print(f"MISMATCH {name}: expected={expected}, actual={found}")
        raise AssertionError(f"{len(mistakes)} SHA-256 mismatch(es)")

    subprocess.run([sys.executable, str(ROOT / "scripts/check_v20_review.py")],
                   cwd=ROOT, check=True)
    subprocess.run([sys.executable, str(ROOT / "scripts/check_v21_analytic.py")],
                   cwd=ROOT, check=True)
    print(f"PASS: {len(expected_files)} distinct paths checked across all manifests")
    print(f"V21 source R1: {len(v21)} paths. V22 source R1: {len(v22)} paths. R2: {len(v22_r2)} paths. R3: {len(v22_r3)} paths. R4: {len(v22_r4)} paths. R5: {len(v22_r5)} paths. R6: {len(v22_r6)} paths.")
    print(f"Baseline: {len(frozen)} paths. V14-R1: {len(overlay)} paths.")
    print(f"V20 editorial R1: {len(editorial)} paths. R2: {len(reviewed)} paths.")
    print(f"Lean import records: {len(lean_import_prune)}. Lean workflow: {len(lean_ci)}.")


if __name__ == "__main__":
    main()
