#!/usr/bin/env python3
"""Run the axiom audit and fail on non-standard axiom dependencies.

Runs `lake env lean verification/axiom_audit.lean` (after `lake build`)
and checks every `#print axioms` report: each audited theorem must either
depend on no axioms or only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).  A dependency on
`sorryAx`, `Lean.trustCompiler`, or any project-local axiom fails.

Usage: python3 verification/check_axioms.py
Exit status 0 on success, 1 on any failure.
"""

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(
    r"'(?P<name>[^']+)' (?:does not depend on any axioms|depends on axioms: \[(?P<axioms>[^\]]*)\])",
    re.DOTALL,
)


def main() -> int:
    proc = subprocess.run(
        ["lake", "env", "lean", "verification/axiom_audit.lean"],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    out = proc.stdout + proc.stderr
    print(out, end="")
    if proc.returncode != 0:
        print("FAIL: axiom audit did not run cleanly", file=sys.stderr)
        return 1
    reports = list(REPORT.finditer(out))
    if not reports:
        print("FAIL: no #print axioms reports found", file=sys.stderr)
        return 1
    errors = []
    for m in reports:
        raw = m.group("axioms")
        axioms = {a.strip() for a in raw.replace("\n", " ").split(",") if a.strip()} if raw else set()
        extra = axioms - ALLOWED
        if extra:
            errors.append(f"{m.group('name')}: non-standard axioms {sorted(extra)}")
    print(f"audited theorems: {len(reports)}")
    if errors:
        for e in errors:
            print(f"FAIL: {e}", file=sys.stderr)
        return 1
    print("OK: audited theorems depend only on Lean's standard axioms.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
