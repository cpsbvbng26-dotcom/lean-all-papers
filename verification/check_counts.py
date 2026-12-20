#!/usr/bin/env python3
"""Check that README counts match the Lean sources.

Counts theorem/lemma declarations at the start of a line (allowing
`private`/`protected`/`noncomputable` prefixes) and total lines, both over
the root import file `LeanAllPapers.lean` plus `LeanAllPapers/*.lean`.
Also fails if `sorry`/`admit` or a project-local `axiom` declaration
appears in code (comments are stripped first), or if the root imports do
not match the module files present.

Usage: python3 verification/check_counts.py
Exit status 0 on success, 1 on any mismatch.
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DECL = re.compile(r"^(?:private |protected |noncomputable )*(?:theorem|lemma) ")
FORBIDDEN = re.compile(r"\b(?:sorry|admit)\b")
AXIOM_DECL = re.compile(r"^(?:private |protected )?axiom ", re.MULTILINE)
README_SIZE = re.compile(
    r"Current size: ([\d,]+) theorems, ([\d,]+) lines including the root import file\."
)


def strip_comments(text: str) -> str:
    """Remove Lean block comments (nested) and line comments."""
    out = []
    i, depth = 0, 0
    while i < len(text):
        pair = text[i : i + 2]
        if depth == 0 and pair == "--":
            end = text.find("\n", i)
            i = len(text) if end == -1 else end
            continue
        if pair == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and pair == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(text[i])
        i += 1
    return "".join(out)


def count_declarations(code: str) -> int:
    return sum(1 for line in code.splitlines() if DECL.match(line))


def self_test() -> list:
    """Each rule must fail when broken."""
    problems = []
    sample = "/-- A doc comment.\ntheorem inside a comment is not counted -/\ntheorem real : True := trivial\n-- theorem in a line comment\n"
    if count_declarations(strip_comments(sample)) != 1:
        problems.append("self-test: a comment line beginning with 'theorem' was counted")
    if not FORBIDDEN.search(strip_comments("example : False := sorry")):
        problems.append("self-test: sorry in code was not found")
    if FORBIDDEN.search(strip_comments("-- sorry in a comment")):
        problems.append("self-test: sorry in a comment was flagged")
    if not AXIOM_DECL.search(strip_comments("axiom bad : False")):
        problems.append("self-test: an axiom declaration was not found")
    return problems


def main() -> int:
    errors = self_test()
    root_file = ROOT / "LeanAllPapers.lean"
    modules = sorted((ROOT / "LeanAllPapers").glob("*.lean"))
    files = [root_file] + modules

    theorems = 0
    lines = 0
    for f in files:
        text = f.read_text(encoding="utf-8")
        lines += len(text.splitlines())
        code = strip_comments(text)
        # Count declarations in code only. A comment line that begins with
        # "theorem" (ExpandedPapers.lean had one) is not a declaration;
        # counting the raw text gave 830 where the code has 829.
        theorems += count_declarations(code)
        for m in FORBIDDEN.finditer(code):
            errors.append(f"{f.relative_to(ROOT)}: forbidden token {m.group(0)!r} in code")
        if AXIOM_DECL.search(code):
            errors.append(f"{f.relative_to(ROOT)}: project-local axiom declaration")

    imports = re.findall(r"^import LeanAllPapers\.(\w+)$",
                         root_file.read_text(encoding="utf-8"), re.MULTILINE)
    present = [f.stem for f in modules]
    if sorted(imports) != sorted(present):
        errors.append(f"root imports {sorted(imports)} != module files {sorted(present)}")

    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    m = README_SIZE.search(readme)
    if not m:
        errors.append("README.md: 'Current size: N theorems, M lines ...' line not found")
    else:
        readme_theorems = int(m.group(1).replace(",", ""))
        readme_lines = int(m.group(2).replace(",", ""))
        if readme_theorems != theorems:
            errors.append(f"README says {readme_theorems} theorems, sources have {theorems}")
        if readme_lines != lines:
            errors.append(f"README says {readme_lines} lines, sources have {lines}")

    print(f"theorems: {theorems}")
    print(f"lines (incl. root import file): {lines}")
    print(f"modules: {len(modules)}")
    if errors:
        for e in errors:
            print(f"FAIL: {e}", file=sys.stderr)
        return 1
    print("OK: README counts match; no sorry/admit/project-local axiom; imports match modules.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
