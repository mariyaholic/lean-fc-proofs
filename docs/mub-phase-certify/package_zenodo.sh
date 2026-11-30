#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo_root="$(cd "${script_dir}/../.." && pwd)"
archive_root="mub-phase-certify-v0.1.0"
out_zip="${1:-${archive_root}.zip}"

python3 - "${repo_root}" "${out_zip}" "${archive_root}" <<'PYEOF'
import sys
import tempfile
import zipfile
from pathlib import Path

repo_root = Path(sys.argv[1]).resolve()
out_zip = Path(sys.argv[2]).resolve()
archive_root = sys.argv[3]
package = Path("lean/mub-phase-certify")
paper = Path("docs/mub-phase-certify")

metadata = [Path(name) for name in ("CITATION.cff", ".zenodo.json", "LICENSE", "NOTICE")]
package_files = [package / name for name in metadata]
package_files += [
    package / name for name in (
        "README.md",
        "lean-toolchain",
        "lakefile.toml",
        "lake-manifest.json",
        "MubPhaseCertify.lean",
    )
]
modules = sorted(
    path.relative_to(repo_root)
    for path in (repo_root / package / "MubPhaseCertify").glob("*.lean")
)
if not modules:
    raise FileNotFoundError(f"Missing Lean modules: {package / 'MubPhaseCertify'}")
package_files += modules

release_files = package_files + [
    paper / "mub-phase-certify.tex",
    paper / "mub-phase-certify.pdf",
    paper / "index.html",
    paper / "package_zenodo.sh",
    Path("design/uika-math-paper.css"),
    Path("design/uika-canonical.css"),
    Path("solver/verify_mub_phase.py"),
    Path("solver/mub_phase_648.py"),
    Path("scripts/audit_mub_phase.py"),
]
entries = [(path, path) for path in release_files]
entries += [(package / name, name) for name in metadata]

for source, _ in entries:
    if not (repo_root / source).is_file():
        raise FileNotFoundError(f"Missing release file: {source}")

if out_zip.resolve() in {(repo_root / source).resolve() for source, _ in entries}:
    raise SystemExit(f"Archive output would overwrite a packaged input: {out_zip}")

out_zip.parent.mkdir(parents=True, exist_ok=True)
with tempfile.TemporaryDirectory(dir=out_zip.parent) as temp_dir:
    temp_zip = Path(temp_dir) / out_zip.name
    with zipfile.ZipFile(temp_zip, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for source, destination in entries:
            archive.write(repo_root / source, (Path(archive_root) / destination).as_posix())
    temp_zip.replace(out_zip)

print(f"Created {out_zip} ({out_zip.stat().st_size} bytes, {len(entries)} files)")
PYEOF
