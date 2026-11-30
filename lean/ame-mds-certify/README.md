# Five AME stabilizer tableaux

This Lean 4 package certifies the Pauli label tableaux for five absolutely maximally entangled stabilizer states constructed by Samuel Bevins and Yunus Bidav. It uses Lean’s standard library. [Construction and printed matrices](https://arxiv.org/abs/2608.05781v2)

Import `AmeMdsCertify` and open the `AmeMdsCertify` namespace.

| Parties | Local dimension | Tableau |
| ---: | ---: | --- |
| 12 | 5 | `ame_12_5` |
| 18 | 11 | `ame_18_11` |
| 17 | 11 | `ame_17_11` |
| 18 | 13 | `ame_18_13` |
| 17 | 13 | `ame_17_13` |

`all_five_ame_2026` proves joint existence. Each tableau records commuting labels, their dimension, a lower bound on the weight of every nonzero label, and full projection onto every selection of half the parties (rounded down). The odd tableaux come from measuring the first party of the corresponding even tableau.

For the length-12 generator, Lean checks every nonempty square minor of its parity block and verifies the cofactor inverse identities. For each length-18 generator, simultaneous row and column translations reduce the size-four check to 14 row representatives and 126 column selections per representative. Cramer’s identity proves triviality of both kernels for sizes one through four. Hermitian orthogonality then supplies the MDS distance bound. `AmeMdsCertify.Refutations` gives explicit counterexamples separating orthogonality, nonzero minors, and the MDS property.

From this directory, build with `LEAN_NUM_THREADS=1 lake --wfail clean && LEAN_NUM_THREADS=1 lake --wfail build`. From the repository root, run `python3 scripts/audit_ame_mds.py` to check proof dependencies. Run `python3 solver/verify_ame_mds.py --tex /path/to/main.tex` on the v2 paper source to compare every Lean matrix entry and independently enumerate all maximal generator minors.
