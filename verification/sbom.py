#!/usr/bin/env python3
"""Write or check sbom.spdx.json, an SPDX 2.3 SBOM of this project.

The build has no Lake dependencies (lake-manifest.json lists none), so the
SBOM names two packages: this project and the Lean toolchain it is built with
(lean-toolchain). The document is built only from files in the repository,
so it is the same on every machine.

  python3 verification/sbom.py          write sbom.spdx.json
  python3 verification/sbom.py --check  fail if sbom.spdx.json is out of date
"""

import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "sbom.spdx.json"
# The date the build inputs were last changed. Change it with the inputs.
CREATED = "2026-12-21T00:00:00Z"
INPUTS = ["lean-toolchain", "lake-manifest.json", "lakefile.lean"]


def build() -> dict:
    toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    m = re.fullmatch(r"leanprover/lean4:v(\d+\.\d+\.\d+)", toolchain)
    if not m:
        raise SystemExit("lean-toolchain: unexpected form " + repr(toolchain))
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    if manifest.get("packages"):
        raise SystemExit("lake-manifest.json lists packages; add them to the SBOM")
    digest = hashlib.sha256()
    for name in INPUTS:
        digest.update(name.encode() + b"\0" + (ROOT / name).read_bytes() + b"\0")
    return {
        "spdxVersion": "SPDX-2.3",
        "dataLicense": "CC0-1.0",
        "SPDXID": "SPDXRef-DOCUMENT",
        "name": "lean-all-papers",
        "documentNamespace": "https://github.com/cpsbvbng26-dotcom/lean-all-papers/sbom/" + digest.hexdigest(),
        "creationInfo": {"created": CREATED, "creators": ["Tool: verification/sbom.py"]},
        "packages": [
            {
                "name": "lean-all-papers",
                "SPDXID": "SPDXRef-Package-lean-all-papers",
                "downloadLocation": "git+https://github.com/cpsbvbng26-dotcom/lean-all-papers",
                "filesAnalyzed": False,
                "licenseConcluded": "MIT AND CC-BY-4.0",
                "licenseDeclared": "MIT AND CC-BY-4.0",
                "copyrightText": "Copyright (c) 2026 Takuya Nemoto",
                "comment": "Code (Lean sources and scripts) under MIT; texts and documentation under CC BY 4.0.",
            },
            {
                "name": "lean4",
                "SPDXID": "SPDXRef-Package-lean4",
                "versionInfo": m.group(1),
                "downloadLocation": "https://github.com/leanprover/lean4/releases/tag/v" + m.group(1),
                "filesAnalyzed": False,
                "licenseConcluded": "NOASSERTION",
                "licenseDeclared": "Apache-2.0",
                "copyrightText": "NOASSERTION",
                "externalRefs": [{"referenceCategory": "PACKAGE-MANAGER", "referenceType": "purl",
                                  "referenceLocator": "pkg:github/leanprover/lean4@v" + m.group(1)}],
                "comment": "Toolchain named in lean-toolchain; used to build, not shipped.",
            },
        ],
        "relationships": [
            {"spdxElementId": "SPDXRef-DOCUMENT", "relationshipType": "DESCRIBES", "relatedSpdxElement": "SPDXRef-Package-lean-all-papers"},
            {"spdxElementId": "SPDXRef-Package-lean4", "relationshipType": "BUILD_TOOL_OF", "relatedSpdxElement": "SPDXRef-Package-lean-all-papers"},
        ],
    }


def main() -> int:
    text = json.dumps(build(), indent=2, ensure_ascii=False) + "\n"
    if "--check" in sys.argv:
        if not OUT.exists() or OUT.read_text(encoding="utf-8") != text:
            print("FAIL: sbom.spdx.json is missing or out of date; run python3 verification/sbom.py", file=sys.stderr)
            return 1
        print("OK: sbom.spdx.json matches the build inputs.")
        return 0
    OUT.write_text(text, encoding="utf-8")
    print("wrote sbom.spdx.json")
    return 0


if __name__ == "__main__":
    sys.exit(main())
