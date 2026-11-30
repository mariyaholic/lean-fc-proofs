#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
SOURCE_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"
ARCHIVE_ROOT="werner-3copy-certify-v0.1.0"
OUT_ZIP="${1:-${ARCHIVE_ROOT}.zip}"
UPSTREAM_SUFFIX="oqp02-three-copy-werner/verification/uniform"
BUNDLED_UNIFORM="${SOURCE_ROOT}/third_party/${UPSTREAM_SUFFIX}"
if [[ -d "${BUNDLED_UNIFORM}" ]]; then
    DEFAULT_UNIFORM="${BUNDLED_UNIFORM}"
else
    DEFAULT_UNIFORM="${TMPDIR:-/tmp}/oqp-batch-2026/${UPSTREAM_SUFFIX}"
fi
UPSTREAM_UNIFORM="${2:-${DEFAULT_UNIFORM}}"

python3 - "${SOURCE_ROOT}" "${OUT_ZIP}" "${ARCHIVE_ROOT}" "${UPSTREAM_UNIFORM}" <<'PYEOF'
import hashlib
import runpy
import sys
import tempfile
import zipfile
from pathlib import Path

source_root = Path(sys.argv[1]).resolve()
output = Path(sys.argv[2]).resolve()
archive_root = Path(sys.argv[3])
upstream = Path(sys.argv[4]).resolve()
package = Path("lean/werner-3copy-certify")
paper = Path("docs/werner-3copy-certify")
third_party = Path("third_party/oqp02-three-copy-werner")
solver = Path("solver/werner_uniform_blocks.py")

release_sources = [
    package / ".gitignore",
    package / "lean-toolchain",
    package / "lakefile.toml",
    package / "lake-manifest.json",
    package / "README.md",
    package / "Werner3CopyCertify.lean",
    paper / "werner-3copy-certify.tex",
    paper / "werner-3copy-certify.pdf",
    paper / "index.html",
    paper / "package_zenodo.sh",
    Path("design/uika-math-paper.css"),
    Path("design/uika-canonical.css"),
    Path("scripts/audit_werner_3copy.py"),
    Path("solver/verify_werner_3copy.py"),
    Path("solver/werner_exact_array.py"),
    solver,
]
release_sources.extend(
    path.relative_to(source_root)
    for path in sorted((source_root / package / "Werner3CopyCertify").glob("*.lean"))
)
entries = {path: source_root / path for path in release_sources}
for name in ("CITATION.cff", ".zenodo.json", "LICENSE", "NOTICE"):
    entries[Path(name)] = source_root / package / name
    entries[package / name] = source_root / package / name

digests = runpy.run_path(str(source_root / solver))["DIGESTS"]
for name, digest in sorted(digests.items()):
    path = upstream / name
    if not path.is_file():
        raise SystemExit(
            f"Missing upstream file {path}. Pass the pinned verification/uniform directory as argument 2."
        )
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Unexpected SHA-256 digest for {path}")
    entries[third_party / "verification/uniform" / name] = path
entries[third_party / "LICENSE.md"] = upstream.parent.parent / "LICENSE.md"

for path in entries.values():
    if not path.is_file():
        raise SystemExit(f"Missing release file {path}")

if output.resolve() in {source.resolve() for source in entries.values()}:
    raise SystemExit(f"Archive output would overwrite a packaged input: {output}")

output.parent.mkdir(parents=True, exist_ok=True)
with tempfile.NamedTemporaryFile(dir=output.parent, suffix=".zip", delete=False) as temporary:
    staging = Path(temporary.name)
try:
    with zipfile.ZipFile(staging, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for member, source in sorted(entries.items()):
            archive.write(source, (archive_root / member).as_posix())
    staging.replace(output)
finally:
    staging.unlink(missing_ok=True)

print(f"Created {output} ({output.stat().st_size} bytes, {len(entries)} files)")
PYEOF
