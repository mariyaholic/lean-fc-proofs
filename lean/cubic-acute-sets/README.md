# Cubic Acute Sets (OEIS A089676)

Lean 4 formalization of the maximum cardinality `a(n)` of a set `S ⊆ {0, 1}^n` containing no three distinct points `P, Q, R` with `(P - Q) · (R - Q) = 0`. Equivalently, every triangle determined by three points in `S` has strictly acute angles. In the subset representation of cube vertices, the equivalent condition excludes `P ∩ R ⊆ Q ⊆ P ∪ R` for every pairwise distinct triple `P, Q, R ∈ S`.

## Toolchain and Layout

The project uses Lean `4.35.0` (`leanprover/lean4:v4.35.0` in `lean-toolchain`) with zero external Lean or Mathlib dependencies. The root library on `main` at `7b34907e` directly imports 51 modules. The Part III release (v3.0.0) packages this base tree and four separate proof snapshots with their own import lists.

| Path | Contents |
|---|---|
| `lean/cubic-acute-sets/CubicAcuteSets.lean` | Root library with 51 direct imports in the Part III base tree |
| `lean/cubic-acute-sets/CubicAcuteSets/Basic.lean` | `Point n`, `IsAcute`, integer dot product equivalence, Boolean sandwich equivalence, bitmask correspondence, `isAcuteB`, refutations `not_isAcute_rightAngle2`, `not_isAcute_duplicate1` |
| `lean/cubic-acute-sets/CubicAcuteSets/FastCheck.lean` | Balanced `BTree Nat` bit-packed matrix checker `checkAcuteMatrix` and soundness proof `checkAcuteMatrix_sound` |
| `lean/cubic-acute-sets/CubicAcuteSets/Structure.lean` | XOR/permutation symmetries, `2^n` and `2^(n-1)` bounds, `0`-based antichain/intersection properties, monotonicity, Bevan `add_two`, `mul`, `sq`, `triple`, Harangi `s = 2` |
| `lean/cubic-acute-sets/CubicAcuteSets/HarangiS3.lean` | Zero-dependency trial-division primality `IsPrime` / `isPrimeB_sound`, modular zero-divisor lemma `prime_mod_mul_eq_zero`, 5-block Vandermonde construction (`harangiS3Set`, `harangiS3Best`, `hasAcuteSet_harangi_s3`) for primes `p >= 5`, refutations `not_isPrime_four`, `not_vandermonde_2x5_composite4`, `not_vandermonde_2x5_prime3` |
| `lean/cubic-acute-sets/CubicAcuteSets/Witnesses.lean` | Certified witnesses for `n = 0..15` and lifted baseline bounds up to `n = 90` |
| `lean/cubic-acute-sets/CubicAcuteSets/ExactCerts.lean` | Canonical root certificate checker `checkAllRoots` and `decide` proofs `verify4`..`verify7` |
| `lean/cubic-acute-sets/CubicAcuteSets/ExactCerts8Defs.lean` | Binary-split certificate verifier `checkRootF` / `checkRootEntriesF` (`halfPow`, `lowMask`, `dBit = 7`) and canonical root enumerator `enumRoots` |
| `lean/cubic-acute-sets/CubicAcuteSets/ExactCerts8A.lean`..`D.lean` | Partition of all `139` canonical `n = 8` roots into `bin8_0`..`bin8_23` and `decide` proofs `verify8_0`..`verify8_23` (with `bin8_0` and `bin8_1` decomposed across top binary branches via `checkCertAt` / `checkRootSub`) |
| `lean/cubic-acute-sets/CubicAcuteSets/ExactBounds.lean` | Canonical root reduction `exists_canonical_root`, sequential and binary-split soundness proofs, `acuteUpperBound_0`..`8`, `exact_a_0`..`8`, refutations `not_hasAcuteSet_of_gt`, `not_hasAcuteSet_0_2`..`8_11` |
| `lean/cubic-acute-sets/CubicAcuteSets/Records.lean` | Certified Part I solver witnesses for `n = 16..24` (`hasAcuteSet_16_129`..`24_142`) and derived Bevan and monotonicity bounds (`n = 25, 26, 47..54, 60, 72`) |
| `lean/cubic-acute-sets/CubicAcuteSets/RecordsII.lean` | Certified Part II conflict-guided solver witnesses for `n = 18..26` (`134..250`), improved Bevan products at `51..53`, Harangi `s = 3` (`p = 131, 137`) bounds exceeding Kamenetsky's November 2, 2026 table at `81..90`, and composition and monotonicity lower bounds covering `28..100` |
| `lean/cubic-acute-sets/CubicAcuteSets/Isomorphism.lean` and the dimension-specific enumeration modules | Coordinate and cube-isometry equivalences, with labeled and coordinate-class enumeration modules through dimension seven |
| `proofs/n7/` (`fb9cb7ff`) | Completed dimension-seven labeled count in `SevenLabeledExact.lean`, Harangi constructions in `HarangiGeneral.lean`, and Part III bounds in `RecordsIII.lean` |
| `proofs/n9/` (`4dc531b5`) | Binary-split certificates and dimension-nine assembly in `NineExact.lean` |
| `proofs/v4/` (`9e4a1055`) | Packed-matrix serial-orbit checker and exactness proofs in `EightV4Exact.lean` and `NineV4Exact.lean` |
| `proofs/n10/` (`4bf13b15`) | Canonical roster, local root obstructions, and cube-isometry transfer implications |
| `lean/cubic-acute-sets/LICENSE` | Apache License 2.0 covering the Lean 4 formalization and accompanying solver code |
| `lean/cubic-acute-sets/NOTICE` | Attribution notice file required for redistribution under Apache License 2.0 |
| `solver/search.cpp` | Multi-threaded C++ heuristic solver (destroy-and-extend search for `n = 11..15`; 8-slot shared pool, parallelogram XOR recombinations, and BFS odd-cycle conflict-guided repair for `n >= 16`) |
| `solver/export_lean.py` | Independent Python triple verifier (`is_acute`) and Lean witness formatter |
| `solver/README.md` | Build and usage guide for `solver/search.cpp` and `solver/export_lean.py` |
| `design/*.css` | HTML mathematics release paper stylesheets with print, warm, and night color palettes |
| `docs/cubic-acute-sets/*` | Part I release paper (repository and v1.0.0 Zenodo release, DOI `10.5281/zenodo.24210870`; omitted from the v3.0.0 archive) |
| `docs/cubic-acute-sets-ii/cubic-acute-sets-ii.tex` | AMS `amsart` LaTeX source for the Part II release paper |
| `docs/cubic-acute-sets-ii/cubic-acute-sets-ii.pdf` | Compiled PDF Part II mathematics release paper (7 pages, Latin Modern and AMS Type 1 subset-embedded) |
| `docs/cubic-acute-sets-ii/index.html` | Standalone HTML edition of the Part II mathematics release paper with print, warm, and night display modes |
| `docs/cubic-acute-sets-ii/package_zenodo.sh` | Packaging script for the standalone `cubic-acute-sets-v2.0.0.zip` release archive (repository and v2.0.0 archive; omitted from the v3.0.0 archive) |
| [docs/cubic-acute-sets-iii/](../../docs/cubic-acute-sets-iii/) | Part III release paper, with [PDF](../../docs/cubic-acute-sets-iii/cubic-acute-sets-iii.pdf), [LaTeX](../../docs/cubic-acute-sets-iii/cubic-acute-sets-iii.tex), [HTML](../../docs/cubic-acute-sets-iii/index.html), and the v3.0.0 packaging script |

## Formalized Definitions and Theorems

In [Basic.lean](CubicAcuteSets/Basic.lean), `IsAcute S` requires `S.Nodup` and `0 < dotZ (diffZ p q) (diffZ r q)` for all distinct `p, q, r ∈ S`:

- `isAcute_iff_no_rightAngleZ`: equivalence with `S.Nodup` and `dotZ (diffZ p q) (diffZ r q) ≠ 0` for all distinct `p, q, r ∈ S`.
- `isAcute_iff_no_sandwich`: equivalence with `S.Nodup` and `¬ IsSandwiched p q r` (`P ∩ R ⊆ Q ⊆ P ∪ R` excluded) for all distinct `p, q, r ∈ S`.
- `isAcute_iff_exists_coord`: equivalence with `S.Nodup` and the existence, for all distinct `p, q, r ∈ S`, of a coordinate `i` such that `p i = r i` and `q i ≠ p i`.
- `mask_acute_iff`: single-triple equivalence `((x ^^^ y) &&& (z ^^^ y)) ≠ 0 ↔ IsAcuteAngleZ (ofMask n x) (ofMask n y) (ofMask n z)` for `x, y, z < 2 ^ n`.
- `isAcuteB` / `isAcuteB_iff` and `isAcuteMaskB` / `isAcuteMaskB_iff`: decidable whole-list acute checkers over `Point n` and `Nat` bitmasks, proved equivalent to `IsAcute` (and `(∀ x ∈ xs, x < 2 ^ n) ∧ IsAcute (xs.map (ofMask n))` for bitmasks, which enforces distinctness internally).
- `not_isAcute_rightAngle2`, `not_isAcute_duplicate1`: explicit refutation theorems certifying that a right-angled triple (`[0, 1, 2]` in dimension `2`) and a duplicate list (`[0, 0]` in dimension `1`) fail `IsAcute`.

In [FastCheck.lean](CubicAcuteSets/FastCheck.lean), we prove `checkAcuteMatrix_sound`: whenever `checkAcuteMatrix n xs = true`, every `x ∈ xs` satisfies `x < 2 ^ n` and `IsAcute (xs.map (ofMask n))` holds.

In [Structure.lean](CubicAcuteSets/Structure.lean), general results hold for arbitrary `n` and arbitrary `IsAcute` lists:

- `isAcute_length_le_pow2`: `S.length ≤ 2 ^ n`.
- `isAcute_length_le_pow2_pred`: `2 ≤ n → S.length ≤ 2 ^ (n - 1)`.
- `exists_two_diff_coords_of_isAcute`: any two distinct points in an acute set of size at least `3` differ in at least `2` coordinates.
- `antichain_of_zero_mem`, `intersecting_of_zero_mem`, `no_allOnes_with_zero`: when `zeroPoint n ∈ S`, any two distinct nonzero points `p, q ∈ S` satisfy `∃ i, p i = true ∧ q i = false` and `∃ i, p i = true ∧ q i = true`; if `allOnes n ∈ S` as well, then `S.length ≤ 2`.
- `hasAcuteSet_mono`, `hasAcuteSet_mono_le`, `hasAcuteSet_anti_card`: monotonicity in dimension and anti-monotonicity in size.
- `hasAcuteSet_bevan_add_two`: `0 < k → HasAcuteSet n k → HasAcuteSet (n + 2) (k + 1)` (Bevan Theorem 4.1).
- `hasAcuteSet_bevan_mul`: `a ≤ b → HasAcuteSet k a → HasAcuteSet m b → HasAcuteSet (k + 2 * m) (a * b)` (Bevan Theorem 4.3, `m = 2`, `Z = S_2`).
- `hasAcuteSet_bevan_sq`: `HasAcuteSet k s → HasAcuteSet (3 * k) (s * s)` (Bevan Theorem 4.2, case `k = m`, `a = b` of `hasAcuteSet_bevan_mul`).
- `hasAcuteSet_bevan_triple`: `a ≤ b → b ≤ c → HasAcuteSet k a → HasAcuteSet m b → HasAcuteSet n c → HasAcuteSet (k + 2 * m + 3 * n) (a * b * c)` (cardinality-ordered 3-factor counterpart of Bevan Corollary 4.5.1, proved via Theorems 4.2 and 4.3).
- `hasAcuteSet_harangi_s2`: Harangi Theorem 3.14 for `s = 2`, requiring `0 < N` and `a, b, c ≤ N` to yield size `ceil((a * b * c) / N)` in dimension `k1 + (k2 + k3)`.

In [HarangiS3.lean](CubicAcuteSets/HarangiS3.lean), we formalize Harangi's Theorem 3.14 for `s = 3` (5 blocks modulo prime `p >= 5`) with zero finite-field dependencies:

- `isPrimeB_sound`: trial-division verifier up to `sqrt p` implies `IsPrime p`.
- `prime_mod_mul_eq_zero`: `IsPrime p → a < p → b < p → (a * b) % p = 0 → a = 0 ∨ b = 0`.
- `isAcute_harangiS3Set`, `exists_harangiS3_card_ge`, `harangiS3Best_spec`, `hasAcuteSet_harangi_s3`: for `IsPrime p`, `5 ≤ p`, and five acute sets of sizes `a1..a5 ≤ p` in dimensions `k1..k5`, the best Vandermonde fiber modulo `p` achieves `HasAcuteSet (k1 + k2 + k3 + k4 + k5) ((a1 * a2 * a3 * a4 * a5 + p * p - 1) / (p * p))`.
- `not_isPrime_four`, `not_vandermonde_2x5_composite4`, `not_vandermonde_2x5_prime3`: explicit refutations illustrating how the `2 × 5` integer Vandermonde check fails at moduli `3` and `4` (in Lean, `IsPrime p` and `5 ≤ p` are sufficient hypotheses).

In the Part III snapshot `proofs/n7`, we prove `Harangi.hasAcuteSet_harangi_field` in `HarangiGeneral.lean`. Given `2r + 1` acute blocks and a field with `q` elements, we divide the product of the block sizes by `q^r` and round up to obtain a lower bound. We assume that the number of blocks and each block size are at most `q`, with injections in both directions between the field and `Fin q`. We instantiate the construction for primes and for alphabets of sizes 8, 9 and 128, including the cases of Harangi's Theorem 3.14 with seven or more blocks. We also verify five-block constructions with alphabets of sizes 133 and 135 using commuting additive maps.

## Counts of Maximum Sets

Part III counts maximum sets by their cube vertices and by coordinate-permutation equivalence. In dimension seven, we prove that there are 64 coordinate classes in `SevenClassification` and use orbit sizes to count 107,520 labeled sets in `SevenLabeledExact`. The earlier dimensions use direct enumeration and classification.

| Dimension | Labeled sets | Coordinate classes |
|---|---:|---:|
| 3 | 2 | 2 |
| 4 | 16 | 5 |
| 5 | 352 | 18 |
| 6 | 240 | 3 |
| 7 | 107,520 | 64 |

## Exact Optimality and Remaining Upper Bounds

In [ExactBounds.lean](CubicAcuteSets/ExactBounds.lean), we prove `exact_a_0` through `exact_a_8` (`HasAcuteSet n a(n) ∧ AcuteUpperBound n a(n)` for `n = 0..8`), and applying `not_hasAcuteSet_of_gt` to `acuteUpperBound_0` through `acuteUpperBound_8` yields `not_hasAcuteSet_0_2` through `not_hasAcuteSet_8_11` (`¬ HasAcuteSet n (a(n) + 1)` for `n = 0..8`):

- `a(0) = 1`, `a(1) = 2` combine the witnesses in [Witnesses.lean](CubicAcuteSets/Witnesses.lean) with upper bounds from `isAcute_length_le_pow2`.
- `a(2) = 2`, `a(3) = 4` combine the witnesses in [Witnesses.lean](CubicAcuteSets/Witnesses.lean) with upper bounds from `isAcute_length_le_pow2_pred`.
- `a(4) = 5`, `a(5) = 6`, `a(6) = 8`, `a(7) = 9` combine the witnesses in [Witnesses.lean](CubicAcuteSets/Witnesses.lean) with upper bounds from `exists_canonical_root` and `checkAllRoots_sound` in [ExactBounds.lean](CubicAcuteSets/ExactBounds.lean) applied to `verify4`..`verify7` in [ExactCerts.lean](CubicAcuteSets/ExactCerts.lean).
- `a(8) = 10` (`exact_a_8`) combines the certified 10-point witness from [Witnesses.lean](CubicAcuteSets/Witnesses.lean) (`hasAcuteSet_8_10`) with the upper bound (`acuteUpperBound_8`, yielding `not_hasAcuteSet_8_11`), which follows from `exists_canonical_root`, binary-split soundness (`BinarySplitSoundness` lemmas), `verify8_cover`, and `verify8_all` over `bin8_0`..`bin8_23` across [ExactCerts8Defs.lean](CubicAcuteSets/ExactCerts8Defs.lean) and [ExactCerts8A.lean](CubicAcuteSets/ExactCerts8A.lean)–[ExactCerts8D.lean](CubicAcuteSets/ExactCerts8D.lean), covering all `139` canonical root tuples (`enumRoots 8`, max pool size `m = 82`).
- Evaluating `enumRoots` inside Lean produces counts `[4, 11, 28, 65, 139, 272]` for `n = 4..9`.

- In dimension nine we prove `a(9) = 16` twice. In `NineExact` we assemble binary-split certificates for all 272 canonical roots. In `NineV4Exact` we use the packed-matrix serial-orbit checker. Both proofs use the 16-point witness from [Witnesses.lean](CubicAcuteSets/Witnesses.lean).
- In the Part III dimension-ten snapshot we verify a 17-point witness and prove local obstructions for 463 canonical roots of a putative 18-point set. We have applicable cube-isometry transfers for the other 36 roots. To prove `a(10) ≤ 17` in Lean, we still need to apply those transfers, collect the 499 obstructions and invoke the canonical-root reduction.
- Exact values of `a(n)` remain open from dimension 11 onward.

## Certified Lower Bounds and Records

In [Witnesses.lean](CubicAcuteSets/Witnesses.lean), we certify explicit sets for `n = 0..15` via `checkAcuteMatrix_sound` and kernel `decide`:

- `n = 0..10`: `1, 2, 2, 4, 5, 6, 8, 9, 10, 16, 17` (matching OEIS `b089676.txt`).
- `n = 11..15`: `24, 32, 33, 64, 128` (matching OEIS `a089676_1.txt`).

In [Records.lean](CubicAcuteSets/Records.lean) (Part I) and [RecordsII.lean](CubicAcuteSets/RecordsII.lean) (Part II), solver witnesses (`n = 16..26`), Bevan products and monotonicity (`n = 47..53`), and Harangi `s = 3` (`p = 131, 137`) compositions (`n = 81..90`) exceed Dmitry Kamenetsky's 2026-11-02 table in OEIS `a089676_2.txt` at 28 dimensions, while composition and monotonicity bounds cover every dimension `0 <= n <= 100`:

| `n` | OEIS `a089676_2.txt` | Part I | Part II | Theorem | Method |
|---|---|---|---|---|---|
| 16 | 128 | 129 | 129 | `hasAcuteSet_16_129` | Witness (`Records.lean`) |
| 17 | 129 | 130 | 130 | `hasAcuteSet_17_130` | Witness (`Records.lean`) |
| 18 | 129 | 132 | 134 | `hasAcuteSet_18_134` | Witness (`RecordsII.lean`) |
| 19 | 130 | 133 | 137 | `hasAcuteSet_19_137` | Witness (`RecordsII.lean`) |
| 20 | 130 | 136 | 142 | `hasAcuteSet_20_142` | Witness (`RecordsII.lean`) |
| 21 | 131 | 138 | 149 | `hasAcuteSet_21_149` | Witness (`RecordsII.lean`) |
| 22 | 131 | 139 | 171 | `hasAcuteSet_22_171` | Witness (`RecordsII.lean`) |
| 23 | 132 | 140 | 204 | `hasAcuteSet_23_204` | Witness (`RecordsII.lean`) |
| 24 | 133 | 142 | 219 | `hasAcuteSet_24_219` | Witness (`RecordsII.lean`) |
| 25 | 160 | 142 | 238 | `hasAcuteSet_25_238` | Witness (`RecordsII.lean`) |
| 26 | 200 | 143 | 250 | `hasAcuteSet_26_250` | Witness (`RecordsII.lean`) |
| 47 | 16385 | 16512 | 16512 | `hasAcuteSet_47_16512` | Bevan `mul` (`Records.lean`) |
| 48 | 16385 | 16641 | 16641 | `hasAcuteSet_48_16641` | Bevan `sq` (`Records.lean`) |
| 49 | 16386 | 16641 | 16641 | `hasAcuteSet_49_16641` | `mono` (`Records.lean`) |
| 50 | 16386 | 16770 | 16770 | `hasAcuteSet_50_16770` | Bevan `mul` (`Records.lean`) |
| 51 | 16387 | 16900 | 17152 | `hasAcuteSet_51_17152` | Bevan `mul` (`RecordsII.lean`) |
| 52 | 16387 | 17028 | 17286 | `hasAcuteSet_52_17286` | Bevan `mul` (`RecordsII.lean`) |
| 53 | 16514 | 17160 | 17536 | `hasAcuteSet_53_17536` | Bevan `mul` (`RecordsII.lean`) |
| 81..85 | 2097155..2097157 | 20164 | 2097779..2163587 | `hasAcuteSet_81_2097779`..`85_2163587` | Harangi `s = 3`, `p = 131` |
| 86..90 | 2097157..2114041 | 20164..2097152 | 2195456..2349824 | `hasAcuteSet_86_2195456`..`90_2349824` | Harangi `s = 3`, `p = 137` |

In Part II we compared our bounds with `a089676_2.txt` across `0 <= n <= 100` and recorded 28 improvements (`16..26`, `47..53`, `81..90`), 26 ties, and 47 shortfalls. The ties included the new bounds of 576 at dimension 33 and 16,384 at dimension 46. The shortfalls were at `28..32`, `34`, `35`, `37`, `38`, `40`, `54..80` and `91..100`. Against Harangi Table 3 (`1 <= n <= 82`), we recorded 47 improvements, 15 ties, and 20 shortfalls. We checked all 34 `*Masks*` sets in the Part II snapshot with `solver/export_lean.py::is_acute`.

In Part III, we certify at least the November 2, 2026 OEIS tabulated value at all 47 dimensions where Part II fell short. In `RecordsIII.lean` we verify the 267-point witness at dimension 27, use Harangi constructions and dimension lifts to close the shortfalls, and improve the Part II bounds at dimensions 84 through 90. At dimension 87 the certified bound rises from 2,244,608 to 2,264,445.

## Freshness Checks

Live network checks ran on `2026-11-13` (and local SHA256 hashes were re-verified on `2026-11-14`):

- `https://oeis.org/A089676` (`curl -A "Mozilla/5.0"`): HTTP 200 (596 lines), listing exact `a(0..10) = 1, 2, 2, 4, 5, 6, 8, 9, 10, 16, 17` and lower bounds `a(11..15) >= 24, 32, 33, 64, 128`.
- `https://oeis.org/A089676/b089676.txt`: HTTP 200 (12 lines, `sha256:2e8cd4e6c6fb0368b54e8f396a6a5a84fd1ea7c94a6e5a8655a79441e957da81`), entries `0..10`.
- `https://oeis.org/A089676/a089676_1.txt`: HTTP 200 (16 lines, `sha256:b4de715c9a4208cd13ac67cfa83f6f70511e8339c9e1ceeb387afc61de93631c`), explicit sets for `n = 11..15` (`24, 32, 33, 64, 128`).
- `https://oeis.org/A089676/a089676_2.txt`: HTTP 200 (123 lines, `sha256:5dbef016c96e48f77fc1f964c2626646edde2cb6765b33623dd2913d3c271a5c`), D. Kamenetsky table (`2026-11-02`) for `0 <= d <= 100`.
- `https://doi.org/10.37236/1038` (D. Bevan 2006): HTTP 200, verifying Bevan's exhaustive computer search for `3 <= d <= 9` (`kappa(9) = 16`), Theorem 4.1 (`d + 2`), Theorem 4.2 (`3d`), Theorem 4.3 (`m = 2`, `Z = S_2`), and Corollary 4.5.1.
- `https://users.renyi.hu/~harangi/papers/acute.pdf` (V. Harangi 2011): HTTP 200, verifying Theorem 3.14 and Table 3 lower bounds (`1 <= d <= 82`).
- `google-deepmind/formal-conjectures` (`main` at `04937a4cccadd0a205abdf2c706938c6c95e4177`): 0 hits for `"acute set"` or `A089676`.
- GitHub Lean code search: 1 hit for `"acute set"` (`mo271/FormalBook:FormalBook/Chapter_17.lean`, continuous `2^d` bound) and 0 hits for `A089676`.
- `qedavid/solverz`: `table/cubic-acute-sets` listed as priority `17`, status `open` (`2026-11-05`), absent from `problems/active.md`.

## Verification

The checks below describe the Part II release snapshot. The Part III paper describes the builds, axiom checks, and Python replays for its separate proof revisions. [Part III, Section 6](../../docs/cubic-acute-sets-iii/index.html#sec-6)

- We ran `lake clean && lake build` in `lean/cubic-acute-sets/` and it completed with exit code 0 (`Build completed successfully (17 jobs)`) and zero warnings.
- We ran `grep --include="*.lean"` across `lean/` for `sorry`, `axiom `, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, and `set_option` and found zero matches (`grep` exit code 1).
- We checked axiom footprints via `Lean.collectAxioms` in `lake env lean --stdin` on all 386 public theorems (`6` none, `43` `[propext]`, `4` `[Quot.sound]`, `55` `[propext, Quot.sound]`, `278` `[propext, Classical.choice, Quot.sound]`), all `984` theorems among `1,642` `CubicAcuteSets.*` constants, and all `1,846` theorem entries among `2,837` kernel constants across all 15 Lean modules (`0` forbidden or custom axioms).

## Attribution and Provenance

Mar Allen P. Sugui ([mariyaholic.github.io](https://mariyaholic.github.io/) · [github.com/mariyaholic](https://github.com/mariyaholic)) designed the formalization architecture and solver methodology. Sugui developed Part I (DOI `10.5281/zenodo.24210870`) with Gemini 4 Argon and Gemini 4 Hydrogen, revised the Part I manuscript with Claude Opus 5.5 (Anthropic), and developed Part II (`a(8) = 10` binary-split certificates, Harangi `s = 3`, multi-threaded conflict-guided search in `solver/search.cpp`, lower bounds across `18 <= n <= 100`, and the Part II release paper) with Gemini-based AI coding assistance. The Part II companion paper is available as [docs/cubic-acute-sets-ii/cubic-acute-sets-ii.pdf](../../docs/cubic-acute-sets-ii/cubic-acute-sets-ii.pdf), with LaTeX source at [cubic-acute-sets-ii.tex](../../docs/cubic-acute-sets-ii/cubic-acute-sets-ii.tex) and an HTML edition at [index.html](../../docs/cubic-acute-sets-ii/index.html).

Sugui directed Part III with assistance from Gemini, GPT-6.2, and GPT-6.1 via OpenAI Codex. These models helped develop the Lean proofs and search software, extract declarations, replay certificates, prepare the manuscript, and check the release files. [Part III paper](../../docs/cubic-acute-sets-iii/index.html)
