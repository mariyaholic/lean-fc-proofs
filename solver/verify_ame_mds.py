#!/usr/bin/env python3
"""Verify every maximal minor in the printed polynomial bases of arXiv:2608.05781v2."""
import argparse
import hashlib
import io
import json
import re
import shutil
import subprocess
import tarfile
import tempfile
import urllib.request
from itertools import combinations
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = ROOT / "lean/ame-mds-certify"
TEX_DIGEST = "1593fdec60ee626abc14fc35204425d4fe755d4a1f2a16b19362649676f763da"


def extract(tex, label):
    block = tex[:tex.index(r"\label{eq:" + label + "}")]
    body = block.rsplit(r"\begin{pmatrix}", 1)[1].split(r"\end{pmatrix}")[0]
    return [[entry.strip() for entry in row.split("&")] for row in body.strip().split(r"\\")]


def paper_matrix(tex, p):
    if p == 5:
        return [list(map(int, row)) for row in extract(tex, "A5")]
    kernel = []
    for row in extract(tex, f"kernel-{p}"):
        coefficients = []
        for entry in row:
            symbol = r"\gamma" if p == 11 else r"\beta"
            match = re.fullmatch(r"(?:(\d+)\+)?(\d+)" + re.escape(symbol), entry)
            if not match:
                raise ValueError(f"unrecognized kernel entry {entry!r}")
            a, b = int(match[1] or 0), int(match[2])
            coefficients.append(a + p * b)
        kernel.append(coefficients)
    group = [(u, v) for v in range(3) for u in range(3)]
    return [[kernel[(s-u) % 3][(t-v) % 3] for s, t in group] for u, v in group]


class Arithmetic:
    """x² = linear*x + constant. Encode a+b*x by a+p*b."""
    def __init__(self, p):
        n = p*p
        linear, constant = (0, -1) if p == 11 else (-1, -2)
        def enc(a, b):
            return a % p + p * (b % p)
        coords = [(i % p, i // p) for i in range(n)]
        self.add = [[enc(a+c, b+d) for c, d in coords] for a, b in coords]
        self.sub = [[enc(a-c, b-d) for c, d in coords] for a, b in coords]
        self.mul = [[enc(a*c + constant*b*d, a*d+b*c+linear*b*d)
                     for c, d in coords] for a, b in coords]
        self.inv = [0] + [row.index(1) for row in self.mul[1:]]
        self.conj = []
        for x in range(n):
            y = 1
            for _ in range(p):
                y = self.mul[x][y]
            self.conj.append(y)


def nonsingular(matrix, f):
    a = [row[:] for row in matrix]
    for j in range(len(a)):
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot is None:
            return False
        a[j], a[pivot] = a[pivot], a[j]
        scale = f.inv[a[j][j]]
        for i in range(j+1, len(a)):
            if a[i][j]:
                subtract = f.mul[f.mul[a[i][j]][scale]]
                for c in range(j+1, len(a)):
                    a[i][c] = f.sub[a[i][c]][subtract[a[j][c]]]
    return True


def verify(p, a):
    f = Arithmetic(p)
    k = len(a)
    g = [[int(i == j) for j in range(k)] + row for i, row in enumerate(a)]
    for i, row in enumerate(g):
        for j, other in enumerate(g):
            dot = 0
            for x, y in zip(row, other, strict=True):
                dot = f.add[dot][f.mul[x][f.conj[y]]]
            if dot:
                raise ValueError(f"p={p}: nonzero Hermitian product for rows {i}, {j}")
    count = 0
    for cols in combinations(range(2*k), k):
        if not nonsingular([[row[j] for j in cols] for row in g], f):
            raise ValueError(f"p={p}: singular generator columns {cols}")
        count += 1
    if count != comb(2*k, k):
        raise ValueError("incomplete column enumeration")
    return count


def compare_lean(p, matrix):
    k = len(matrix)
    probe = f"""import AmeMdsCertify.Cert{2*k}_{p}
open AmeMdsCertify
#eval (List.finRange {k}).map fun i => (List.finRange {k}).map fun j =>
  let (r, s) := A{p} i j
  r.val + {p} * s.val
"""
    square_basis = []
    for row in matrix:
        converted = []
        for n in row:
            a, b = n % p, n // p
            if p != 11:
                b = b * pow(2, -1, p) % p
                a = (a - b) % p
            converted.append(a + p*b)
        square_basis.append(converted)
    lake = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
    with tempfile.NamedTemporaryFile(mode="w", suffix=".lean") as src:
        src.write(probe)
        src.flush()
        result = subprocess.run([lake, "env", "lean", src.name], cwd=PACKAGE,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise SystemExit(result.stdout)
    actual = json.loads(result.stdout)
    if actual != square_basis:
        raise ValueError(f"p={p}: expanded Lean matrix disagrees with the printed matrix")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tex", type=Path, help="local main.tex from arXiv:2608.05781v2")
    args = parser.parse_args()
    if args.tex is None:
        url = "https://arxiv.org/src/2608.05781v2"
        with urllib.request.urlopen(url, timeout=45) as response:
            archive = io.BytesIO(response.read())
        with tarfile.open(fileobj=archive) as source:
            with source.extractfile("main.tex") as main_tex:
                data = main_tex.read()
    else:
        data = args.tex.read_bytes()
    if hashlib.sha256(data).hexdigest() != TEX_DIGEST:
        raise SystemExit("main.tex differs from the pinned v2 source")
    for p in (5, 11, 13):
        a = paper_matrix(data.decode(), p)
        count = verify(p, a)
        compare_lean(p, a)
        print(f"p={p}: {len(a)**2} Hermitian products zero, "
              f"{count:,} nonsingular generator minors, every Lean entry matches", flush=True)


if __name__ == "__main__":
    main()
