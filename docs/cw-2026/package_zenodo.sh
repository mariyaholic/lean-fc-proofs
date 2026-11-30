#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo_root="$(cd "${script_dir}/../.." && pwd)"
out_zip="${1:-cw-2026-v0.1.0.zip}"

python3 - "${repo_root}" "${out_zip}" "${CW_2026_DATASET:-}" <<'PYEOF'
import hashlib
import os
import sys
import tempfile
import zipfile
from pathlib import Path
from urllib.request import urlopen

repo_root = Path(sys.argv[1]).resolve()
out_zip = Path(sys.argv[2])
dataset_path = Path(sys.argv[3]) if sys.argv[3] else None
archive_root = "cw-2026-v0.1.0"
dataset_url = (
    "https://raw.githubusercontent.com/dmgordo/circulant-weighing-matrices/"
    "a0b0e52c720bf9719941e4ab129728f067107cf8/cwm.json"
)
dataset_sha256 = "d86aab619852a6e77a1aa3304dcb7e18f6f192b25caa80cdb470dc081815602d"

default_dataset_path = repo_root / "data/cwm.json"
if dataset_path is None and default_dataset_path.is_file():
    dataset_path = default_dataset_path

packages = {
    "cw-2026-certify": ("CwCertify", ("bench/Compare.lean",)),
    "cw-2026-nonexist": ("CwNonexistCertify", ()),
}
files = [
    "docs/cw-2026/cw-2026.tex",
    "docs/cw-2026/cw-2026.pdf",
    "docs/cw-2026/index.html",
    "docs/cw-2026/package_zenodo.sh",
    "design/uika-canonical.css",
    "design/uika-math-paper.css",
    "data/cw_unreviewed_2026_results.csv",
    "scripts/audit_cw_2026.py",
    "scripts/audit_cw_nonexist.py",
    "solver/verify_cw_2026.py",
    "solver/verify_cw_nonexist.py",
]
for package, (library, extra_files) in packages.items():
    base = repo_root / "lean" / package
    package_files = (
        "CITATION.cff", ".zenodo.json", "LICENSE", "NOTICE", "README.md",
        ".gitignore", "lakefile.toml", "lake-manifest.json", "lean-toolchain", f"{library}.lean",
        *extra_files,
    )
    files.extend(f"lean/{package}/{name}" for name in package_files)
    files.extend(
        path.relative_to(repo_root).as_posix()
        for path in sorted((base / library).rglob("*.lean"))
    )

source_paths = {(repo_root / name).resolve() for name in files}
if dataset_path is not None:
    source_paths.add(dataset_path.resolve())
out_zip = out_zip.resolve()
if out_zip in source_paths:
    raise SystemExit(f"Archive output would overwrite a source file: {out_zip}")

if dataset_path is not None:
    dataset = dataset_path.read_bytes()
else:
    with urlopen(dataset_url, timeout=30) as response:
        dataset = response.read()
if hashlib.sha256(dataset).hexdigest() != dataset_sha256:
    raise SystemExit("cwm.json does not match the SHA-256 of the pinned La Jolla dataset")

out_zip.parent.mkdir(parents=True, exist_ok=True)
with tempfile.TemporaryDirectory(dir=out_zip.parent, prefix=f".{out_zip.name}.") as temp:
    staged_zip = Path(temp) / out_zip.name
    with zipfile.ZipFile(staged_zip, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for name in files:
            archive.write(repo_root / name, f"{archive_root}/{name}")
        archive.writestr(f"{archive_root}/data/cwm.json", dataset)
    os.replace(staged_zip, out_zip)

print(f"Created {out_zip} ({out_zip.stat().st_size} bytes, {len(files) + 1} files)")
PYEOF
