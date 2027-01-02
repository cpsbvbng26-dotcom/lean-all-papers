#!/usr/bin/env python3
"""Check the sources submitted to The Great Formalisation against the README.

great-formalisation/*.lean are the files as submitted (they import
GreatFormalisation.Core, so `lake build` here does not build them; the site
compiled them with Lean 4.37.0-rc1). This script checks, without Lean:
  * every file has exactly one row in the README table, and every row a file;
  * the theorem count in each row equals the declarations in the file;
  * no sorry/admit/axiom in code, and the file imports GreatFormalisation.Core.
Usage: python3 verification/check_great_formalisation.py [--self-test]
"""

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_counts import AXIOM_DECL, FORBIDDEN, count_declarations, strip_comments  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
ROW = re.compile(r"^\| \[`([a-z0-9-]+)`\]\(https://thegreatformalisation\.org/e/\1\) \| `great-formalisation/([a-z]+\.lean)` \| (\d+) \|$", re.M)


def problems(readme: str, files: dict) -> list:
    out = []
    rows = ROW.findall(readme)
    named = [f for _, f, _ in rows]
    if sorted(named) != sorted(files):
        out.append(f"README rows name {sorted(named)}, files are {sorted(files)}")
    for entry, f, n in rows:
        if f not in files:
            continue
        code = strip_comments(files[f])
        got = count_declarations(code)
        if got != int(n):
            out.append(f"{f}: README says {n} theorems for {entry}, the file has {got}")
        if FORBIDDEN.search(code) or AXIOM_DECL.search(code):
            out.append(f"{f}: sorry/admit/axiom in code")
        if not re.search(r"^import GreatFormalisation\.Core$", files[f], re.M):
            out.append(f"{f}: does not import GreatFormalisation.Core")
    return out


def self_test() -> int:
    readme = "| [`a-b`](https://thegreatformalisation.org/e/a-b) | `great-formalisation/x.lean` | 1 |\n"
    good = {"x.lean": "import GreatFormalisation.Core\ntheorem t : True := trivial\n"}
    cases = [
        ("good", readme, good, 0),
        ("count off", readme.replace("| 1 |", "| 2 |"), good, 1),
        ("file without row", readme, dict(good, **{"y.lean": good["x.lean"]}), 1),
        ("sorry", readme, {"x.lean": "import GreatFormalisation.Core\ntheorem t : True := sorry\n"}, 1),
        ("no Core import", readme, {"x.lean": "theorem t : True := trivial\n"}, 1),
    ]
    bad = [name for name, r, f, want in cases if (len(problems(r, f)) > 0) != (want > 0)]
    for name in bad:
        print(f"FAIL self-test: {name}", file=sys.stderr)
    print(f"self-test: {len(cases) - len(bad)} of {len(cases)} cases behave")
    return 1 if bad else 0


def main() -> int:
    if "--self-test" in sys.argv:
        return self_test()
    files = {p.name: p.read_text(encoding="utf-8") for p in sorted((ROOT / "great-formalisation").glob("*.lean"))}
    errs = problems((ROOT / "README.md").read_text(encoding="utf-8"), files)
    for e in errs:
        print(f"FAIL: {e}", file=sys.stderr)
    if errs:
        return 1
    print(f"OK: {len(files)} submitted files match the README table.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
