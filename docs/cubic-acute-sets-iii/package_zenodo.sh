#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo_root="$(cd "$script_dir/../.." && pwd)"
archive_root="cubic-acute-sets-v3.0.0"
out_zip="${1:-$archive_root.zip}"

python3 - "$repo_root" "$out_zip" "$archive_root" <<'PY'
import shutil
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZIP_STORED, ZipFile, ZipInfo

root = Path(sys.argv[1])
output = Path(sys.argv[2]).absolute()
prefix = Path(sys.argv[3])
package = Path("lean/cubic-acute-sets")
paper = Path("docs/cubic-acute-sets-iii")
metadata = ("CITATION.cff", ".zenodo.json", "LICENSE", "NOTICE")
files = [(package / name, Path(name)) for name in metadata]
files += [(package / name, package / name) for name in (*metadata[:2], "README.md")]
files += [(paper / name, paper / name) for name in
          ("cubic-acute-sets-iii.tex", "cubic-acute-sets-iii.pdf", "index.html", "package_zenodo.sh")]
files += [(path, path) for path in map(Path, ("design/uika-math-paper.css", "design/uika-canonical.css",
          "docs/cubic-acute-sets-ii/cubic-acute-sets-ii.pdf",
          "docs/cubic-acute-sets-ii/cubic-acute-sets-ii.tex",
          "docs/cubic-acute-sets-ii/index.html"))]

# Preserve each Lake import graph with the source revision that used it.
snapshots = [
    ("", "7b34907e7a59c3116808a56c39268c8feafc1a70"),
    ("proofs/n7", "fb9cb7ff6b31a6a483d1c16548e2b747c5a5c726"),
    ("proofs/n9", "4dc531b56e9a26d243fe2a36c369d2c080e75f10"),
    ("proofs/v4", "9e4a10558cb39eb06e6de64e3c3aa97174d57264"),
    ("proofs/n10", "4bf13b15ba6fd66de5604b2c1eb7d2ee7c3a0711"),
]

for source, _ in files:
    path = root / source
    if not path.is_file():
        raise SystemExit(f"Missing release file: {source}")
    if output.resolve() == path.resolve() or (output.exists() and output.samefile(path)):
        raise SystemExit(f"Archive output would overwrite a release file: {source}")

if output.suffix.lower() != ".zip" or output.is_symlink():
    raise SystemExit("Choose a regular .zip output path")
if output.exists():
    if not output.is_file() or output.stat().st_nlink != 1:
        raise SystemExit("Archive output must be a regular file with a single link")
    # Permit replacement of an earlier edition of this archive.
    with ZipFile(output) as previous:
        if str(prefix / paper / "package_zenodo.sh") not in previous.namelist():
            raise SystemExit("Output already exists and belongs to a different archive")

output.parent.mkdir(parents=True, exist_ok=True)
with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
    archive = Path(tmp) / "paper.zip"
    with ZipFile(archive, "w", compression=ZIP_DEFLATED, compresslevel=6) as z:
        for source, destination in files:
            z.write(root / source, str(prefix / destination))
        for directory, revision in snapshots:
            paths = [str(package), "solver"]
            if directory == "proofs/n9":
                paths += ["checkpoints/acute-dim-search-2026-11-15"]
            if directory == "proofs/n10":
                paths += ["data/n10_full_group_certificates", "data/n10_v4_survey_2026-11-23.tsv"]
            # Read one git blob at a time, including nested generated Lean modules.
            with tempfile.TemporaryFile() as tar:
                subprocess.run(["git", "archive", revision, "--", *paths],
                               cwd=root, stdout=tar, check=True)
                tar.seek(0)
                with tarfile.open(fileobj=tar, mode="r|") as sources:
                    for member in sources:
                        path = Path(member.name)
                        if not member.isfile() or "__pycache__" in path.parts:
                            continue
                        if path == package / "README.md":
                            continue
                        if path.parts[0] == "solver" and (path.name == "a245211_search.py"
                                                        or "n8-feasibility" in path.parts):
                            continue
                        entry = ZipInfo(str(prefix / directory / path))
                        entry.external_attr = (member.mode | 0o100000) << 16
                        entry.compress_type = ZIP_STORED if path.suffix == ".gz" else ZIP_DEFLATED
                        with sources.extractfile(member) as source, z.open(entry, "w") as dest:
                            if path == Path("solver/README.md"):
                                text = source.read().decode("utf-8")
                                text = text.split("\n## Proper-Divisor", 1)[0].rstrip() + "\n"
                                text = text.replace(
                                    "proving `a(8) <= 10`, `a(9) <= 16`, `a(10) <= 17`",
                                    "proving `a(8) <= 10` and `a(9) <= 16`, and generating dimension-10 canonical-root obstructions (global `a(10) <= 17` assembly pending in Lean)",
                                )
                                text = text.replace(
                                    "python3 solver/generate_n10_batches.py && python3 solver/verify_n10_batches.py",
                                    "# Note: TenBatch000..TenBatch052 are already bundled; to regenerate them from scratch,\n"
                                    "# populate the n=10 checkpoint directory using cert_search.cpp (and cert_search_v3.cpp with POLICY=1 for batches 050..052).\n"
                                    "# python3 solver/generate_n10_batches.py && python3 solver/verify_n10_batches.py",
                                )
                                if directory == "proofs/n9":
                                    text = text.replace(
                                        "python3 solver/generate_n9_batches.py && python3 solver/verify_n9_batches.py",
                                        "# NineBatch000..NineBatch050 and NineBatchCoverage.lean are already bundled; replay all 215 small certificates independently:\n"
                                        "python3 solver/verify_n9_batches.py",
                                    )
                                else:
                                    text = text.replace(
                                        "python3 solver/generate_n9_batches.py && python3 solver/verify_n9_batches.py",
                                        "# Run python3 solver/verify_n9_batches.py from proofs/n9/, which bundles checkpoints/acute-dim-search-2026-11-15.",
                                    )
                                dest.write(text.encode("utf-8"))
                            elif path == Path("solver/export_lean.py"):
                                # Substitute the pinned fixed verifier blob rather than reading the working tree.
                                dest.write(
                                    subprocess.check_output(
                                        ["git", "cat-file", "blob", "d33afc5eb40a49c5b22f7d9b39c9b97c356225a8"],
                                        cwd=root,
                                    )
                                )
                            else:
                                shutil.copyfileobj(source, dest)
    archive.replace(output)
print(f"Created {output} ({output.stat().st_size:,} bytes)")
PY
