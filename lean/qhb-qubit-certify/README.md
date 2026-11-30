# Qubit quantum Hamming bound

This standalone Lean 4.35.0 package certifies the all-radius overlap inequality and the weight-enumerator proof of the binary quantum Hamming bound in Zhang and Chen’s paper. It uses the Lean standard library. [Zhang and Chen, arXiv:2606.15558v1](https://arxiv.org/abs/2606.15558v1)

## Theorems

Import `QhbQubitCertify`. The declarations belong to the namespace of the same name.

- `all_t_overlap` proves $V(n,t) I(n,s,t) \le L_t(n,s)^2$ for every radius $t$ and separation $s$ whenever $6t \le n+1$. Here $V$ is the volume of a quaternary Hamming ball, $I$ counts the intersection of two such balls, and $L_t$ is the Lloyd polynomial.
- `qubit_quantum_hamming_bound` proves $K\sum_{j=0}^t 3^j\binom{n}{j}\le 2^n$ from `WeightEnumerators R n K d`, $K>1$, $2t<d$, and `RainsLengthBound n K d`. The last hypothesis supplies $6t\le n+1$ for each correctable radius. The formalization starts with these properties of a quantum code. [Rains, *Quantum shadow enumerators*, Theorem 15](https://arxiv.org/pdf/quant-ph/9611001)
- `qubit_quantum_hamming_bound_t_le_4` proves the bound at all lengths for $t\le4$ from `WeightEnumerators`, $K>1$, and $2t<d$ without `RainsLengthBound`. The example `shortLPEnumerators` satisfies those enumerator conditions at $(n,K,d)=(10,2,5)$ and has a negative second shadow coefficient.

At length $6t-1$, the proof groups overlap counts by separation and by the symbols on the differing coordinates. It bounds each row, charges each interior edge to its two neighboring rows, and treats the one-sided endpoint and small supports separately. Three positive polynomial tables contain 105, 35, and 207 terms. Induction on separation proves the boundary inequality. Induction on length extends it to every larger length. The Fourier identity `lpValue_eq_intersection` and the Li–Xing reduction `hamming_of_overlap` then give the dimension bound. [Li and Xing, arXiv:0907.3802](https://arxiv.org/abs/0907.3802)

## Verification

From the repository root, with the unpacked Zhang–Chen v1 TeX sources in `/tmp/arxiv-2606.15558`, run

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd lean/qhb-qubit-certify
LEAN_NUM_THREADS=1 lake --wfail clean && LEAN_NUM_THREADS=1 lake --wfail build
lake env leanchecker QhbQubitCertify
cd ../..
python3 scripts/audit_qhb_qubit.py
python3 solver/verify_qhb_qubit.py --tex-dir /tmp/arxiv-2606.15558
```

The audit scans the Lean sources and checks the logical dependencies of each public theorem. The Python verifier compares the three coefficient tables with the paper, reconstructs the symbolic identities, and checks the listed finite cases in exact arithmetic.
