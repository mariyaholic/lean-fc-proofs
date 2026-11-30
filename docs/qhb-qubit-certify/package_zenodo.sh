#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo_root="$(cd "$script_dir/../.." && pwd)"
archive_root="qhb-qubit-certify-v0.1.0"
out_zip="${1:-$archive_root.zip}"

python3 - "$repo_root" "$out_zip" "$archive_root" <<'PY'
import sys
import tempfile
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile

root = Path(sys.argv[1]).resolve()
output = Path(sys.argv[2]).resolve()
archive_root = sys.argv[3]
package = Path("lean/qhb-qubit-certify")
paper = Path("docs/qhb-qubit-certify")
metadata = ("CITATION.cff", ".zenodo.json", "LICENSE", "NOTICE")

sources = [
    (package / name, package / name)
    for name in (*metadata, "README.md", "lean-toolchain", "lakefile.toml",
                 "lake-manifest.json", "QhbQubitCertify.lean")
]
sources.extend((package / name, Path(name)) for name in metadata)
modules = sorted((root / package / "QhbQubitCertify").glob("*.lean"))
if not modules:
    raise SystemExit("No Lean source modules found")
sources.extend((path.relative_to(root), path.relative_to(root)) for path in modules)
sources.extend(
    (paper / name, paper / name)
    for name in ("qhb-qubit-certify.tex", "qhb-qubit-certify.pdf", "index.html",
                 "package_zenodo.sh")
)
for path in map(Path, (
    "design/uika-math-paper.css",
    "design/uika-canonical.css",
    "scripts/audit_qhb_qubit.py",
    "solver/verify_qhb_qubit.py",
)):
    sources.append((path, path))

for source, _ in sources:
    if not (root / source).is_file():
        raise SystemExit(f"Missing release file: {source}")
    if output == (root / source).resolve():
        raise SystemExit(f"Archive output would overwrite a release file: {source}")

output.parent.mkdir(parents=True, exist_ok=True)
with tempfile.TemporaryDirectory(dir=output.parent) as temp:
    archive = Path(temp) / output.name
    with ZipFile(archive, "w", compression=ZIP_DEFLATED, compresslevel=9) as zip_file:
        for source, destination in sources:
            zip_file.write(root / source, (Path(archive_root) / destination).as_posix())
    archive.replace(output)

print(f"Created {output} ({output.stat().st_size} bytes, {len(sources)} files)")
PY
