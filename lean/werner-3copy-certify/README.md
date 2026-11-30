# Three-copy Werner forms

Import `Werner3CopyCertify` with Lean 4.35.0. The package uses the standard library and exact rational arithmetic. A test matrix has rows and columns indexed by triples in `Fin d`. The predicate `ThreeCopyDistillable d a` asks whether a sum of two rational dyads has negative three-copy form. Extending this test to arbitrary complex matrices and identifying it with physical distillation require additional proofs.

## Theorems

- `threshold_of_endpoint` gives the threshold in every dimension (d ≥ 2), assuming the form is nonnegative on all rank-at-most-two matrices at (a = 1/2). The negative witness has a nonzero two-by-two minor and value (2(1-2a)). At (a=51/100) its value is (−1/25). Two explicit rank-two matrices give zero at the endpoint.
- `sharp_curve_of_endpoint_and_cuts` gives, for every dimension (d ≥ 2) and (0 ≤ a ≤ 1/2), the lower bound `curve a * t0 c` and a rank-two matrix attaining it. Here `curve a` is `(1-2*a)*(1-a)^2` and `t0` is the squared Frobenius norm. The theorem assumes both the endpoint inequality and nonnegativity of the mean two-site cut form. The dimension-four specializations use the same assumptions.
- `ppt_iff` puts the PPT boundary at (a=1/d) for every dimension (d ≥ 1). Every NPT qubit parameter has an explicit negative three-copy witness.
- `uniform_nondistillable_of_frames` deduces nondistillability for every dimension (d ≥ 3) and (a ≤ 37/80) from dyad diagonal bounds and evaluated frame certificates at (37/80). In the convention with swap coefficient `beta = -a`, `e1_window_of_frames` gives NPT and three-copy nondistillability for every dimension (d ≥ 3) and `-37/80 ≤ beta < -1/d` under the same hypotheses.

Lean checks the packed coefficient identity outside the orthogonality ideal and rational Gram decompositions for 243 leading blocks. The Python verifier reconstructs all 343 blocks and checks their positive leading minors. An unconditional dimension-uniform result still requires the proof that the certificate evaluates to the determinant for the relevant frames in sufficiently large dimensions. The finite data and the analytic reduction appear in [MacCormack and Bao, Sections 7–8](https://github.com/physical-superintelligence/oqp-batch-2026/tree/7049357c42a8fe85262da08fdc10d57b4d9e67a0/oqp02-three-copy-werner).

## Verification

Run the following commands from this package directory.

```sh
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=1
lake --wfail clean && lake --wfail build
lake env leanchecker Werner3CopyCertify
python3 ../../scripts/audit_werner_3copy.py
python3 ../../solver/verify_werner_3copy.py \
  --upstream-dir ../../third_party/oqp02-three-copy-werner/verification/uniform
```

In a release archive, `--upstream-dir` points to the bundled `third_party/oqp02-three-copy-werner/verification/uniform` directory. Without that flag, the verifier reads `/tmp/oqp-batch-2026/oqp02-three-copy-werner/verification/uniform` by default. It verifies the hashes of the certificate and the upstream modules it uses.
