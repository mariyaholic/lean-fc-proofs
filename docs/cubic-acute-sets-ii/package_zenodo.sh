#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"
ARCHIVE_ROOT="cubic-acute-sets-v2.0.0"
OUT_ZIP="${1:-${ARCHIVE_ROOT}.zip}"

python3 - "${REPO_ROOT}" "${OUT_ZIP}" "${ARCHIVE_ROOT}" <<'PYEOF'
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path
from zipfile import BadZipFile, ZIP_DEFLATED, ZipFile, ZipInfo

repo_root = Path(sys.argv[1]).resolve()
out_zip = Path(sys.argv[2]).absolute()
archive_root = sys.argv[3]
paper_dir = "docs/cubic-acute-sets-ii"
part_ii_revision = "6bf1b3e5"

excluded_names = {
    ".git",
    ".lake",
    "__pycache__",
    ".DS_Store",
}
excluded_suffixes = {
    ".aux",
    ".fdb_latexmk",
    ".fls",
    ".log",
    ".out",
    ".toc",
    ".zip",
}


def should_include(path: Path) -> bool:
    return (
        excluded_names.isdisjoint(path.parts)
        and path.suffix.lower() not in excluded_suffixes
        and not path.name.endswith(".synctex.gz")
    )


include_files = [
    ("docs/cubic-acute-sets-ii/CITATION.cff", f"{archive_root}/CITATION.cff"),
    ("lean/cubic-acute-sets/LICENSE", f"{archive_root}/LICENSE"),
    ("lean/cubic-acute-sets/NOTICE", f"{archive_root}/NOTICE"),
    (f"{paper_dir}/cubic-acute-sets-ii.tex", f"{archive_root}/{paper_dir}/cubic-acute-sets-ii.tex"),
    (f"{paper_dir}/cubic-acute-sets-ii.pdf", f"{archive_root}/{paper_dir}/cubic-acute-sets-ii.pdf"),
    (f"{paper_dir}/index.html", f"{archive_root}/{paper_dir}/index.html"),
    (f"{paper_dir}/package_zenodo.sh", f"{archive_root}/{paper_dir}/package_zenodo.sh"),
    ("design/uika-canonical.css", f"{archive_root}/design/uika-canonical.css"),
    ("design/uika-math-paper.css", f"{archive_root}/design/uika-math-paper.css"),
]

if out_zip.suffix.lower() != ".zip" or out_zip.is_symlink():
    raise SystemExit("Choose a regular .zip output path")
if out_zip.exists():
    if not out_zip.is_file() or out_zip.stat().st_nlink != 1:
        raise SystemExit("Archive output must be a regular file with a single link")
    # Permit replacement of an earlier Part II archive.
    marker = f"{archive_root}/{paper_dir}/package_zenodo.sh"
    try:
        with ZipFile(out_zip) as previous:
            if marker not in previous.namelist():
                raise SystemExit("Output already exists and belongs to a different archive")
    except BadZipFile:
        raise SystemExit("Output already exists and is not a ZIP archive") from None

out_zip.parent.mkdir(parents=True, exist_ok=True)
with tempfile.TemporaryDirectory(dir=out_zip.parent) as tmp:
    archive = Path(tmp) / "paper.zip"
    with ZipFile(archive, "w", compression=ZIP_DEFLATED, compresslevel=9) as zf:
        for rel_src, arc_dst in include_files:
            src = repo_root / rel_src
            if not src.is_file():
                raise FileNotFoundError(f"Missing required release file: {src}")
            zf.write(src, arc_dst)

        # Ship the 15-file Part II Lean library and solver snapshot from 6bf1b3e5,
        # substituting solver/export_lean.py with the pinned fixed verifier blob
        # d33afc5eb40a49c5b22f7d9b39c9b97c356225a8.
        export_lean_blob = "d33afc5eb40a49c5b22f7d9b39c9b97c356225a8"
        export_lean_bytes = subprocess.check_output(
            ["git", "cat-file", "blob", export_lean_blob],
            cwd=repo_root,
        )
        with tempfile.TemporaryFile() as tar:
            subprocess.run(
                ["git", "archive", part_ii_revision, "--", "lean/cubic-acute-sets", "solver"],
                cwd=repo_root,
                stdout=tar,
                check=True,
            )
            tar.seek(0)
            with tarfile.open(fileobj=tar, mode="r|") as sources:
                for member in sources:
                    rel = Path(member.name)
                    if not member.isfile() or not should_include(rel):
                        continue
                    entry = ZipInfo(f"{archive_root}/{rel.as_posix()}")
                    entry.external_attr = (member.mode | 0o100000) << 16
                    entry.compress_type = ZIP_DEFLATED
                    with sources.extractfile(member) as source, zf.open(entry, "w") as dest:
                        if rel == Path("lean/cubic-acute-sets/README.md"):
                            text = source.read().decode("utf-8")
                            replacements = [
                                (
                                    "Equivalently, every triangle determined by three points in `S` has strictly acute angles, and no point `Q ∈ S` satisfies `P ∩ R ⊆ Q ⊆ P ∪ R` for distinct `P, R ∈ S`.",
                                    "Equivalently, every triangle determined by three points in `S` has strictly acute angles. In the subset representation of cube vertices, the equivalent condition excludes `P ∩ R ⊆ Q ⊆ P ∪ R` for every pairwise distinct triple `P, Q, R ∈ S`.",
                                ),
                                (
                                    "Part I release paper (`.tex`, `.pdf`, `index.html`, `package_zenodo.sh`, Zenodo DOI `10.5281/zenodo.24210870`)",
                                    "Part I release paper (separate v1.0.0 release, Zenodo DOI `10.5281/zenodo.24210870`; omitted from this v2.0.0 archive)",
                                ),
                                (
                                    "- `antichain_of_zero_mem`, `intersecting_of_zero_mem`, `no_allOnes_with_zero`: structural consequences when `zeroPoint n ∈ S`.",
                                    "- `antichain_of_zero_mem`, `intersecting_of_zero_mem`, `no_allOnes_with_zero`: when `zeroPoint n ∈ S`, any two distinct nonzero points `p, q ∈ S` satisfy `∃ i, p i = true ∧ q i = false` and `∃ i, p i = true ∧ q i = true`; if `allOnes n ∈ S` as well, then `S.length ≤ 2`.",
                                ),
                                (
                                    "and combining `not_hasAcuteSet_of_gt` with `not_hasAcuteSet_0_2` through `not_hasAcuteSet_8_11` yields `¬ HasAcuteSet n (a(n) + 1)` for `n = 0..8`:",
                                    "and applying `not_hasAcuteSet_of_gt` to `acuteUpperBound_0` through `acuteUpperBound_8` yields `not_hasAcuteSet_0_2` through `not_hasAcuteSet_8_11` (`¬ HasAcuteSet n (a(n) + 1)` for `n = 0..8`):",
                                ),
                                (
                                    "- `a(0) = 1`, `a(1) = 2` follow from `isAcute_length_le_pow2`.\n"
                                    "- `a(2) = 2`, `a(3) = 4` follow from `isAcute_length_le_pow2_pred`.\n"
                                    "- `a(4) = 5`, `a(5) = 6`, `a(6) = 8`, `a(7) = 9` follow from `exists_canonical_root`, `checkAllRoots_sound`, and `verify4`..`verify7` in [ExactCerts.lean](CubicAcuteSets/ExactCerts.lean).\n"
                                    "- `a(8) = 10` (`exact_a_8`, `acuteUpperBound_8`, `not_hasAcuteSet_8_11`) follows from `exists_canonical_root`, binary-split soundness (`BinarySplitSoundness` lemmas), `verify8_cover`, and `verify8_all` over `bin8_0`..`bin8_23` across [ExactCerts8Defs.lean](CubicAcuteSets/ExactCerts8Defs.lean) and [ExactCerts8A.lean](CubicAcuteSets/ExactCerts8A.lean)–[ExactCerts8D.lean](CubicAcuteSets/ExactCerts8D.lean), covering all `139` canonical root tuples (`enumRoots 8`, max pool size `m = 82`).",
                                    "- `a(0) = 1`, `a(1) = 2` combine the witnesses in [Witnesses.lean](CubicAcuteSets/Witnesses.lean) with upper bounds from `isAcute_length_le_pow2`.\n"
                                    "- `a(2) = 2`, `a(3) = 4` combine the witnesses in [Witnesses.lean](CubicAcuteSets/Witnesses.lean) with upper bounds from `isAcute_length_le_pow2_pred`.\n"
                                    "- `a(4) = 5`, `a(5) = 6`, `a(6) = 8`, `a(7) = 9` combine the witnesses in [Witnesses.lean](CubicAcuteSets/Witnesses.lean) with upper bounds from `exists_canonical_root` and `checkAllRoots_sound` in [ExactBounds.lean](CubicAcuteSets/ExactBounds.lean) applied to `verify4`..`verify7` in [ExactCerts.lean](CubicAcuteSets/ExactCerts.lean).\n"
                                    "- `a(8) = 10` (`exact_a_8`) combines the certified 10-point witness from [Witnesses.lean](CubicAcuteSets/Witnesses.lean) (`hasAcuteSet_8_10`) with the upper bound (`acuteUpperBound_8`, yielding `not_hasAcuteSet_8_11`), which follows from `exists_canonical_root`, binary-split soundness (`BinarySplitSoundness` lemmas), `verify8_cover`, and `verify8_all` over `bin8_0`..`bin8_23` across [ExactCerts8Defs.lean](CubicAcuteSets/ExactCerts8Defs.lean) and [ExactCerts8A.lean](CubicAcuteSets/ExactCerts8A.lean)–[ExactCerts8D.lean](CubicAcuteSets/ExactCerts8D.lean), covering all `139` canonical root tuples (`enumRoots 8`, max pool size `m = 82`).",
                                ),
                                (
                                    "In [Records.lean](CubicAcuteSets/Records.lean) (Part I) and [RecordsII.lean](CubicAcuteSets/RecordsII.lean) (Part II), conflict-guided solver witnesses (`n = 18..26`), Bevan products (`n = 47..53`), and Harangi `s = 3` (`p = 131, 137`) compositions (`n = 81..90`) exceed Dmitry Kamenetsky's 2026-11-02 table in OEIS `a089676_2.txt` at 28 dimensions, while cascade bounds cover every dimension `0 <= n <= 100`:",
                                    "In [Records.lean](CubicAcuteSets/Records.lean) (Part I) and [RecordsII.lean](CubicAcuteSets/RecordsII.lean) (Part II), solver witnesses (`n = 16..26`, with Part I at `16..17` and Part II at `18..26`), Bevan products and monotonicity (`n = 47..53`, with monotonicity at `n = 49`), and Harangi `s = 3` (`p = 131, 137`) compositions (`n = 81..90`) exceed Dmitry Kamenetsky's 2026-11-02 table in OEIS `a089676_2.txt` at 28 dimensions, while composition and monotonicity bounds cover every dimension `0 <= n <= 100`:",
                                ),
                                (
                                    "- `not_isPrime_four`, `not_vandermonde_2x5_composite4`, `not_vandermonde_2x5_prime3`: explicit refutations showing why `IsPrime p` and `5 ≤ p` are necessary for the `2 × 5` integer Vandermonde check.",
                                    "- `not_isPrime_four`, `not_vandermonde_2x5_composite4`, `not_vandermonde_2x5_prime3`: Lean proves sufficiency for primes `p ≥ 5`, and these explicit counterexamples establish failure of the `2 × 5` integer Vandermonde check modulo `4` and modulo `3`.",
                                ),
                                (
                                    "Part I (DOI `10.5281/zenodo.24210870`) was developed with Gemini 4 Argon and Gemini 4 Hydrogen, with manuscript revisions assisted by Claude Opus 5.5 (Anthropic). Part II (`a(8) = 10` binary-split certificates, Harangi `s = 3`, multi-threaded conflict-guided search in `solver/search.cpp`, lower bounds across `18 <= n <= 100`, and the Part II release paper) was developed with Gemini-based AI coding assistance.",
                                    "Sugui developed Part I (DOI `10.5281/zenodo.24210870`) with Gemini 4 Argon and Gemini 4 Hydrogen, revised the Part I manuscript with Claude Opus 5.5 (Anthropic), and developed Part II (`a(8) = 10` binary-split certificates, Harangi `s = 3`, multi-threaded conflict-guided search in `solver/search.cpp`, lower bounds across `18 <= n <= 100`, and the Part II release paper) with Gemini-based AI coding assistance. In this release archive, CC BY 4.0 covers the manuscript and Apache-2.0 covers the Lean and solver sources.",
                                ),
                            ]
                            for old, new in replacements:
                                if old not in text:
                                    raise RuntimeError(f"Expected README snippet not found: {old[:60]!r}")
                                text = text.replace(old, new, 1)
                            dest.write(text.encode("utf-8"))
                        elif rel == Path("solver/export_lean.py"):
                            dest.write(export_lean_bytes)
                        else:
                            shutil.copyfileobj(source, dest)

        file_count = len(zf.namelist())
    archive.replace(out_zip)
print(f"Created {out_zip} ({out_zip.stat().st_size} bytes, {file_count} files)")
PYEOF
