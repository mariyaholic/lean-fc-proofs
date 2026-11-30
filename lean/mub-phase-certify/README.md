# Mutually unbiased bases from phase matrices

This Lean 4.35.0 package certifies seven finite constructions from Mateo Cárdenes Wuttig and Joseph Tindall’s [*More mutually unbiased bases*, arXiv:2609.40311v1](https://arxiv.org/abs/2609.40311v1). The theorem `MubPhaseCertify.mub_strict_gains` proves each lower bound and compares it with the prime-power tensor bound.

| Dimension | Certified number of bases | Tensor bound |
| ---: | ---: | ---: |
| 12 | 5 | 4 |
| 36 | 7 | 5 |
| 48 | 6 | 4 |
| 96 | 6 | 4 |
| 108 | 7 | 5 |
| 192 | 6 | 4 |
| 648 | 10 | 9 |

Import `MubPhaseCertify` to use the individual results, such as `MubPhaseCertify.mub_dim192`. Each result has type `MuAtLeast d k`. Its witness supplies the coordinate basis and explicit matrices for the other bases. Lean checks column orthogonality and the cross-basis inner products in the cyclotomic integer ring ℤ[ζ₁₂]. After normalization, every squared cross-basis overlap equals `1/d`.

In the first six dimensions, the matrices come from diagonal phases applied to tensor products of Fourier matrices. For dimensions 48, 96, 108 and 192, Lean checks a packed radix transform for each pair of phase vectors against the original phase formulas. In dimension 648 the construction combines a Paley matrix of order 36 with a Fourier matrix of order 18. The difference table selects two terms in quadrature for each cross-basis overlap.

## Verification

From this directory, run the clean build and kernel checker with the pinned toolchain.

```sh
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=1 lake --wfail clean && LEAN_NUM_THREADS=1 lake --wfail build
lake env leanchecker MubPhaseCertify
```

From the repository root, run the source and theorem audit and the independent overlap checks. The Python verifier reads `paper_body.tex` and `supp_body.tex` from the [v1 source archive](https://arxiv.org/src/2609.40311v1).

```sh
python3 scripts/audit_mub_phase.py
python3 solver/verify_mub_phase.py --tex-dir /tmp/arxiv-2609.40311
```

The verifier uses that directory by default. Add `--compare-lean` to compare the six Fourier phase tables entry by entry with the TeX formulas.
