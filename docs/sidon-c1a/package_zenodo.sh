#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo_root="$(cd "$script_dir/../.." && pwd)"
archive_root="sidon-c1a-v0.1.0"
out_zip="${1:-$archive_root.zip}"

python3 - "$repo_root" "$out_zip" "$archive_root" <<'PYEOF'
import sys
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile

repo = Path(sys.argv[1])
destination = Path(sys.argv[2]).resolve()
archive_root = Path(sys.argv[3])
package = "sidon-c1a"
lean = Path("lean") / package
docs = Path("docs") / package
metadata = ("CITATION.cff", ".zenodo.json", "LICENSE", "NOTICE")

files = [
    *(lean / name for name in (*metadata, "README.md", "lean-toolchain",
                                "lakefile.toml", "lake-manifest.json")),
    *(docs / name for name in (f"{package}.tex", f"{package}.pdf", "index.html",
                                "package_zenodo.sh")),
    Path("design/uika-canonical.css"),
    Path("design/uika-math-paper.css"),
    Path("solver/verify_c1a.py"),
    Path("solver/c1a_search.cpp"),
    Path("scripts/audit_c1a.py"),
    Path("data/c1a_witness.txt"),
]
modules = sorted(
    source.relative_to(repo)
    for source in (repo / lean).rglob("*.lean")
    if ".lake" not in source.relative_to(repo / lean).parts
)
if not modules:
    raise SystemExit(f"No Lean modules found under {lean}")
files.extend(modules)
for source in files:
    if not (repo / source).is_file():
        raise SystemExit(f"Missing required release file: {source}")
import os
import tempfile
source_paths = [(repo / source).resolve() for source in files]
if destination in source_paths or (destination.exists() and any(os.path.samefile(destination, p) for p in source_paths)):
    raise SystemExit("The output path must differ from every input path")

destination.parent.mkdir(parents=True, exist_ok=True)
with tempfile.TemporaryDirectory(dir=destination.parent, prefix=f".{destination.name}.") as temp:
    staged = Path(temp) / destination.name
    with ZipFile(staged, "w", compression=ZIP_DEFLATED, compresslevel=9) as archive:
        for source in files:
            archive.write(repo / source, (archive_root / source).as_posix())
        for name in metadata:
            archive.write(repo / lean / name, (archive_root / name).as_posix())
    os.replace(staged, destination)
print(f"Created {destination} ({len(files) + len(metadata)} files)")
PYEOF
