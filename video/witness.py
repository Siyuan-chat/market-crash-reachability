"""Recreate the numerical labels from the first interval checker.

The checker follows the program cited in Supplement S2 of the paper.
Only its description and console banner have been updated.
It writes only beside its own file, so run an identified copy under build/.
"""
import json, hashlib, shutil, subprocess, sys
from pathlib import Path

ROOT=Path(__file__).resolve().parent
B=ROOT/"build"
B.mkdir(exist_ok=True)
SOURCE=ROOT/"support"/"certify_five_targets.py"
FIRST="c6776fc05221fdb3e591ecf4dff841d0bc303966"
SHA_FIRST="08f9673ba643328970a7a0221e232211af385882b7c79f3c6950ec56c801b959"
LABELS=ROOT/"support"/"rolling_limits.json"


def run_first(python):
    if hashlib.sha256(SOURCE.read_bytes()).hexdigest()!=SHA_FIRST:
        raise ValueError("The historical certificate checker has changed")
    path=B/SOURCE.name
    shutil.copyfile(SOURCE,path)
    cmd=[python,"-B",str(path)]
    lines=subprocess.check_output(cmd,cwd=B,encoding="utf8",errors="replace").strip().splitlines()
    cert=json.loads((B/"five_target_certificate.json").read_text(encoding="utf8"))
    limits=dict(M_lt=float(cert["max_paired_turnover_certified_upper"]),
                rate_lt=float(cert["max_gross_share_rate_certified_upper"]),
                sales_lt=max(int(cert["sales_target_certified_upper"]),int(cert["sales_compensator_certified_upper"])),
                G_lt=float(cert["geometric_index_strict_upper"]))
    return lines,cert,limits


if __name__=="__main__":
    logs,_,data=run_first(sys.executable)
    print("\n".join(logs[:-1]))
    LABELS.write_text(json.dumps(data,indent=2)+"\n",encoding="ascii",newline="\n")
