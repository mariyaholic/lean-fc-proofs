#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
ARCHIVE_ROOT="kissing-codes-certify-v0.1.0"
if (( $# )); then
    OUT_ZIP="$1"
else
    OUT_ZIP="$ARCHIVE_ROOT.zip"
fi

python3 - "$REPO_ROOT" "$OUT_ZIP" "$ARCHIVE_ROOT" <<'PYEOF'
import sys
import tempfile
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile

repo = Path(sys.argv[1])
output = Path(sys.argv[2]).resolve()
archive_root = Path(sys.argv[3])
package = Path("lean/kissing-codes-certify")
docs = Path("docs/kissing-codes-certify")
module_dir = package / "KissingCodesCertify"
metadata = (".zenodo.json", "CITATION.cff", "LICENSE", "NOTICE")

module_files = sorted(path.relative_to(repo) for path in (repo / module_dir).glob("*.lean"))
if not module_files:
    raise FileNotFoundError(f"No Lean modules in {module_dir}")

files = [
    *(package / name for name in metadata),
    package / "KissingCodesCertify.lean",
    package / "README.md",
    package / "lake-manifest.json",
    package / "lakefile.toml",
    package / "lean-toolchain",
    *module_files,
    docs / "index.html",
    docs / "kissing-codes-certify.pdf",
    docs / "kissing-codes-certify.tex",
    docs / "package_zenodo.sh",
    Path("design/uika-math-paper.css"),
    Path("design/uika-canonical.css"),
    Path("scripts/audit_kissing_codes.py"),
    Path("solver/verify_kissing_codes.py"),
]
members = [(source, source) for source in files]
members.extend((package / name, Path(name)) for name in metadata)
for source, _ in members:
    if not (repo / source).is_file():
        raise FileNotFoundError(f"Missing required release file: {source}")
    if output == (repo / source).resolve():
        raise ValueError(f"Output would overwrite a release source: {source}")

output.parent.mkdir(parents=True, exist_ok=True)
with tempfile.TemporaryDirectory(dir=output.parent) as scratch:
    staged_zip = Path(scratch) / "release.zip"
    with ZipFile(staged_zip, "w", compression=ZIP_DEFLATED, compresslevel=9) as archive:
        for source, target in members:
            archive.write(repo / source, (archive_root / target).as_posix())
    staged_zip.replace(output)

print(f"Created {output} ({output.stat().st_size} bytes, {len(members)} files)")
PYEOF
