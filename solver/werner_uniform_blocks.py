#!/usr/bin/env python3
"""Reconstruct leading uniform-certificate matrices with exact arithmetic.

The source package is MacCormack and Bao's verification/uniform, snapshot
7049357c42a8fe85262da08fdc10d57b4d9e67a0; its code is MIT licensed and its
certificate data are CC BY 4.0, copyright Physical Superintelligence PBC.
This script imports its code from --upstream-dir; it does not use the separate
unlicensed dimension-four certificate. The verifier supplies an exact-array backend when NumPy is unavailable.

The independent verifier checks these reconstructed matrices and compares them
with Lean inputs. This reconstruction uses the upstream site-algebra code; its
representation-theoretic reduction is outside the scope of the Lean checks.
"""
from fractions import Fraction
import hashlib
import json
import math
import sys
from pathlib import Path

# Published SHA256SUMS for the coefficient source and the modules being replayed.
DIGESTS = {'cellmod.py': 'ff311bdcd9e0e85fa97a739f75c6920cd4e98b0fa7ebcf00aa7547d821f2f16e', 'certificate_uniform.json': '0228384bbac11de77f325754c0bd86a667bd24b5237afe5f9ffeee55c73445f9', 'diagrams.py': 'a6280a03f77e06a04b9469928245cc8fd5909b2b3f128efd0bba32e3042592a8', 'handcone.py': '08eedf36c82f783c9475c1d4b0db7af544de4049a306a071a43707bace43de4f', 'kform.py': '7c750a83b472d8215d9585fbd395d011043d2932c761b961ded243df1ccef299', 'specht.py': 'f2061a95bdd01e8f374b80327aed5aad59932baaa69f9b5ff2a02df2a7331d45', 'verify_uniform.py': 'dad72f10dfdcdd0138ab34268dd02436a70da8a9ef613635d0ee2d03b65cdb47'}

def load_source(path):
    path = Path(path)
    for name, digest in DIGESTS.items():
        if hashlib.sha256((path / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f'unexpected upstream digest for {name}')
    source = path / 'certificate_uniform.json'
    sys.path.insert(0, str(path.resolve()))
    from verify_uniform import (SiteAlgebra, leading_block_matrices, block_of,
                                expand, relabel, rank_at, V4, TAUS5, TAUS8)
    cert = json.loads(source.read_text())
    ys = {t: expand(cert['y'][str(t)], t != (0,)) for t in TAUS5}
    epsilon = Fraction(cert['epsilon'])
    for tau in TAUS8:
        algebra = SiteAlgebra(tau)
        algebra.check(verbose=False)
        blocks = leading_block_matrices(algebra)
        if rank_at(algebra, blocks, 5) != 24:
            raise ValueError(f'nonfaithful block map at d=5 for {tau}')
        y = ys[tau] if tau in TAUS5 else relabel(ys[(0,)], next(g for g in V4 if g[0] == tau[0]))
        scale = math.lcm(*(value.denominator for value in y.values()))
        y = {key: int(value * scale) for key, value in y.items()}
        margin = epsilon if tau in TAUS5 else Fraction(0)
        for i in range(len(blocks)):
            for j in range(i, len(blocks)):
                for k in range(j, len(blocks)):
                    n1, a1, *_ = blocks[i]
                    n2, a2, *_ = blocks[j]
                    n3, a3, *_ = blocks[k]
                    matrix = block_of(y, a1, a2, a3, n1, n2, n3)
                    n = n1 * n2 * n3
                    rows = [[str(Fraction(matrix[r, c]) / scale - (margin if r == c else 0))
                             for c in range(n)] for r in range(n)]
                    yield {'tau': list(tau), 'blocks': [i, j, k], 'n': n, 'matrix': rows}

