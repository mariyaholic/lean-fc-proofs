# Kissing Codes Certify

This standalone Lean 4.35.0 package (`leanprover/lean4:v4.35.0`, Lake 5.0.0) has no external dependencies. It certifies `K(11) >= 604` from `arXiv:2606.10402v2` and the 1,146-point rational kissing code in dimension 13 from PackingStar (`arXiv:2511.13391v5`). For the PackingStar constructions in dimensions 25–31, Lean certifies the norms and Gram bounds of the stored 496-point set, the conditional orthogonal-layer assembly theorem, and the arithmetic count identities. The Python verifier checks Leech shell membership and the full placements in those dimensions.

## Main Results

Import `KissingCodesCertify` and open `KissingCodesCertify`:

- `kissing_11`: `IsKissingCode 11 dim11Radius 604 dim11Point` over exact `Z[sqrt(2)]` (`QSqrt2.lean`, squared radius `36`, beating the prior bound `593`). All pairwise inner-product bounds are verified in exact bit-packed Gram arithmetic across `Dim11Rows00`–`Dim11Rows30`.
- `rational_kissing_13` certifies a 1,146-point rational kissing code in dimension 13 via an explicit positive-definite diagonal rational quadratic form (`Dim13Data`, `Dim13Geometry`, `Dim13Part00`–`Dim13Part22`). The code has 16 more points than the prior 1,130-point rational construction.
- `LeechSubset` certifies squared norms of 32 and distinct-pair inner products at most 8 for the stored 496 points `S_i`. `LeechLattice` proves a lower bound of 32 on the squared norm of any nonzero vector satisfying `InLeech` in integer coordinates. `LeechPartitionD5` and `LeechPartitionE7` certify the `D_5` partition (12 equilateral triangles and 2 antipodal pairs, multiplicity `26`) and the `E_7` partition (42 equilateral triangles, multiplicity `84`). `leech_lift` in `LeechAssembly` proves that any placement satisfying the `LiftData` hypotheses forms a kissing code. `Dim25to31.lean` proves the arithmetic count identities for dimensions 25–31 (`197056`, `198550`, `200044`, `204520`, `209496`, `220440`, `238350`). `solver/verify_kissing_codes.py` checks that `S_i` lies in the Leech shell and verifies the full placements in dimensions 25–31.
- `Refutations.lean`: proves `wrong_norm_refutes`, `excessive_inner_product_refutes`, `duplicate_int_refutes`, and `duplicate_rat_refutes`.

## Verification

From the repository root (with `/tmp/arxiv-2606.10402/main.tex` and `/tmp/PackingStar` staged):

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd lean/kissing-codes-certify
LEAN_NUM_THREADS=1 lake --wfail clean && LEAN_NUM_THREADS=1 lake --wfail build
lake env leanchecker KissingCodesCertify
cd ../..
python3 scripts/audit_kissing_codes.py
python3 solver/verify_kissing_codes.py
```

All public theorems depend strictly on subsets of `{propext, Classical.choice, Quot.sound}` with zero external packages and zero forbidden trust tokens.
