#!/usr/bin/env python3
"""Check three-copy Werner certificate data with exact rational arithmetic.

Example: PYTHONDONTWRITEBYTECODE=1 python3 solver/verify_werner_3copy.py \
  --upstream-dir /tmp/oqp-batch-2026/oqp02-three-copy-werner/verification/uniform

The source block construction is recomputed using the upstream site-algebra
implementation via werner_uniform_blocks.load_source. Positivity, coefficient
identity, witness contractions, and correspondence to Lean matrices are checked
separately here. This is finite verification, not a proof of the source's
representation-theoretic reduction or of its link to the physical problem.
"""
import argparse
import itertools
import json
import math
import re
import sys
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean/werner-3copy-certify/Werner3CopyCertify'
P = list(itertools.permutations(range(4)))
E = P[0]
S3 = list(itertools.permutations(range(3)))


def require(cond, message):
    if not cond:
        raise ValueError(message)


def compose(p, q):
    return tuple(p[i] for i in q)


def inverse(p):
    return tuple(p.index(i) for i in range(4))


def cycle(*cycles):
    p = list(range(4))
    for c in cycles:
        for i, x in enumerate(c):
            p[x] = c[(i + 1) % len(c)]
    return tuple(p)


V4 = [E, cycle((0, 1), (2, 3)), cycle((0, 2), (1, 3)), cycle((0, 3), (1, 2))]


def conjugate(m, g):
    return tuple(compose(compose(g, p), inverse(g)) for p in m)


def orbit(raw, v4):
    out = {}
    for key, value in raw.items():
        m = tuple(tuple(map(int, p)) for p in key.split('|'))
        require(len(m) == 3 and all(p in P for p in m), 'invalid permutation')
        value = F(value)
        if not value:
            continue
        for s in S3:
            for g in (V4 if v4 else [E]):
                x = conjugate(tuple(m[i] for i in s), g)
                for y in (x, tuple(inverse(p) for p in x)):
                    require(y not in out or out[y] == value, 'inconsistent orbit')
                    out[y] = value
    return out


def kernel(weights):
    """Construct the determinant tensor from its two permutation terms."""
    d = [[E, cycle((2, 3))], [cycle((0, 1)), cycle((0, 1), (2, 3))]]
    c = [[None, None], [None, None]]
    for i, j in itertools.product(range(2), repeat=2):
        p = cycle((0, 2), (1, 3))
        if j:
            p = compose(cycle((1, 2)), p)
        if i:
            p = compose(cycle((0, 3)), p)
        c[i][j] = p
    result = defaultdict(F)
    for s, t in itertools.product(range(8), repeat=2):
        w = weights[s] * weights[t]
        inds = [((s >> k) & 1, (t >> k) & 1) for k in range(3)]
        result[tuple(d[i][j] for i, j in inds)] += w
        result[tuple(c[i][j] for i, j in inds)] -= w
    return result


def check_identity(cert):
    require(F(cert['alpha0']) == F(37, 80), 'wrong alpha')
    require(F(cert['epsilon']) > 0, 'nonpositive margin')
    require(set(cert['y']) == {'()', '(0,)', '(0, 1)', '(0, 2)', '(0, 3)'}, 'bad tau roster')
    require(set(cert['mu']) == {'det lemma2'}, 'unexpected multipliers')
    mu = F(cert['mu']['det lemma2'])
    require(mu >= 0, 'negative multiplier')
    y = {t: orbit(v, t != '(0,)') for t, v in cert['y'].items()}
    alpha = F(cert['alpha0'])
    residual = kernel([(-alpha)**s.bit_count() for s in range(8)])
    w = [F(17, 8), -1, -1, F(1, 2), -1, F(1, 2), F(1, 2), F(-5, 16)]
    hand = kernel(w)
    for m, value in hand.items():
        for s in S3:
            for g in V4:
                x = conjugate(tuple(m[i] for i in s), g)
                for z in (x, tuple(inverse(p) for p in x)):
                    residual[z] -= mu * value / 48
    for t, entries in y.items():
        for m, value in entries.items():
            require(entries.get(tuple(inverse(p) for p in m), F(0)) == value, 'adjoint mismatch')
            for g in (V4 if t == '(0,)' else [E]):
                residual[conjugate(m, g)] -= value
    def ideal(m):
        return any(all(p[a] == b for p in m) for a, b in ((2, 0), (0, 2), (1, 3), (3, 1)))
    bad = [m for m, value in residual.items() if value and not ideal(m)]
    require(not bad, f'{len(bad)} coefficient mismatches outside ideal')
    print(f'Coefficient identity: exact; {sum(bool(v) for v in residual.values())} ideal terms')



def check_packed_coefficients(cert):
    path = LEAN / 'UniformCoefficients.lean'
    require(path.exists(), 'UniformCoefficients.lean missing')
    text = path.read_text()
    rows = re.findall(r'private\s+noncomputable\s+def\s+row(\d+)_(\d+)\s*:\s*Array Nat\s*:=\s*#\[(.*?)\]', text, re.S)
    require(len(rows) == 300, f'expected 300 coefficient rows, got {len(rows)}')
    parsed = {}
    for ii, jj, body in rows:
        i, j = int(ii), int(jj)
        require(0 <= i <= j < 24 and (i,j) not in parsed, 'invalid coefficient row key')
        items = [x.strip() for x in body.split(',') if x.strip()]
        require(len(items) == 24-j and all(re.fullmatch(r'0x[0-9a-fA-F]+', x) for x in items), f'bad row {i},{j}')
        parsed[i,j] = [int(x,16) for x in items]
    require(len(parsed) == sum(24-i for i in range(24)), 'incomplete coefficient rows')
    slices = re.findall(r'private\s+noncomputable\s+def\s+slice(\d+)\s*:\s*Array \(Array Nat\)\s*:=\s*#\[(.*?)\]', text, re.S)
    require(len(slices) == 24, 'wrong number of coefficient slices')
    for number, body in slices:
        i = int(number)
        require(0 <= i < 24 and body.split(', ') == [f'row{i}_{j}' for j in range(i,24)], f'bad slice {i}')
    require(len({int(i) for i, _ in slices}) == 24, 'duplicate slice')
    table = re.search(r'noncomputable def slices\s*:\s*Array \(Array \(Array Nat\)\)\s*:=\s*#\[(.*?)\]', text, re.S)
    require(table is not None and table.group(1).split(', ') == [f'slice{i}' for i in range(24)], 'bad slice table')
    ys = {t: orbit(v, t != '(0,)') for t, v in cert['y'].items()}
    tables = [ys['()']]
    for site in range(4):
        g = next(g for g in V4 if g[0] == site)
        tables.append({conjugate(m,g): v for m,v in ys['(0,)'].items()})
    tables += [ys['(0, 1)'], ys['(0, 2)'], ys['(0, 3)']]
    scale, bias = 36028797018963968000000, 1 << 80
    for i in range(24):
        for j in range(i, 24):
            for k in range(j, 24):
                m = (P[i],P[j],P[k])
                encoded = 0
                for lane, table in enumerate(tables):
                    v = table.get(m, F(0)) * scale
                    require(v.denominator == 1 and 0 <= v.numerator + bias < 2**96, 'coefficient out of lane')
                    encoded += (v.numerator + bias) << (96*lane)
                require(parsed[i,j][k-j] == encoded, f'coefficient mismatch at {i},{j},{k}')
    print('Lean coefficient inputs: all 2600 packed rows match all eight source orbit tensors')

def leading_minors(record):
    a = [[F(v) for v in row] for row in record['matrix']]
    n = record['n']
    require(len(a) == n and all(len(row) == n for row in a), 'bad matrix dimensions')
    require(all(a[i][j] == a[j][i] for i in range(n) for j in range(i)), 'asymmetric block')
    scale = math.lcm(*(v.denominator for row in a for v in row))
    b = [[int(v * scale) for v in row] for row in a]
    previous = 1
    for k in range(n):
        pivot = b[k][k]
        require(pivot > 0, f'nonpositive leading minor {k}')
        for i in range(k + 1, n):
            for j in range(i, n):
                v, rem = divmod(b[i][j] * pivot - b[i][k] * b[k][j], previous)
                require(rem == 0, 'nonexact Bareiss division')
                b[i][j] = b[j][i] = v
        previous = pivot


def lean_matches(records):
    rat = re.compile(r'\(\((-?\d+)\s*:\s*Rat\)\s*/\s*(\d+)\)')
    gram_count = bareiss_count = 0
    paths = [p for p in sorted(LEAN.glob('Uniform*Block*.lean')) if not p.name.startswith('UniformBareiss') and p.name != 'UniformBlocks.lean']
    seen = set()
    for path in paths:
        text = path.read_text()
        sections = re.findall(r'namespace Werner3CopyCertify\.UniformBlock(\d{3})\b(.*?)end Werner3CopyCertify\.UniformBlock\1', text, re.S)
        require(sections, f'{path}: missing block namespace')
        for num, section in sections:
            index = int(num)
            require(index not in seen, f'{path}: duplicated block {index}')
            seen.add(index)
            m = re.search(r'def matrix\s*:\s*List \(List Rat\)\s*:=\s*(.*?)\s*noncomputable def squares', section, re.S)
            require(m is not None, f'{path}: missing matrix')
            n = records[index]['n']
            matrix_rows = re.findall(r'\[([^\[\]]*)\]', m.group(1))
            matrix = [[F(int(a), int(b)) for a, b in rat.findall(row)] for row in matrix_rows]
            expected = [[F(v) for v in row] for row in records[index]['matrix']]
            require(matrix == expected, f'{path}: matrix differs from source block {index}')
            sq = re.search(r'def squares\s*:\s*List EncodedSquare\s*:=\s*(.*?)\s*theorem checked', section, re.S)
            require(sq is not None, f'{path}: missing squares')
            entries = re.findall(r'⟨(.*?)\[([^\[\]]*)\]⟩', sq.group(1), re.S)
            squares = []
            for weight, row in entries:
                ws = rat.findall(weight)
                require(len(ws) == 1, f'{path}: bad weight')
                w = F(int(ws[0][0]), int(ws[0][1]))
                v = [F(int(a),int(b)) for a,b in rat.findall(row)]
                require(w >= 0 and len(v) == n, f'{path}: bad square')
                squares.append((w,v))
            require(entries and all(sum((w*v[i]*v[j] for w,v in squares), F(0)) == matrix[i][j] for i in range(n) for j in range(n)), f'{path}: Gram identity mismatch')
            gram_count += 1
    for path in sorted(LEAN.glob('UniformBareissBlock[0-9][0-9][0-9].lean')):
        index = int(path.stem[-3:])
        text = path.read_text()
        m = re.search(r'def matrix\s*:\s*Array \(Array Int\)\s*:=\s*(.*?)\s*theorem checked', text, re.S)
        require(m is not None, f'{path}: missing matrix')
        actual = [int(x) for x in re.findall(r'-?\d+', m.group(1))]
        expected = [F(v) for row in records[index]['matrix'] for v in row]
        require(len(actual) == len(expected), f'{path}: size mismatch')
        scale = next((F(a, 1) / b for a, b in zip(actual, expected) if b), None)
        require(scale is not None and scale > 0 and all(F(a) == scale*b for a, b in zip(actual, expected)), f'{path}: scaled matrix mismatch')
        bareiss_count += 1
    print(f'Lean inputs: {gram_count} rational and {bareiss_count} scaled integer matrices match source blocks')


def coefficients(matrix):
    result = []
    for size in range(4):
        total = 0
        for traced in itertools.combinations(range(3), size):
            free = [i for i in range(3) if i not in traced]
            for x in itertools.product(range(2), repeat=len(free)):
                for y in itertools.product(range(2), repeat=len(free)):
                    value = 0
                    for z in itertools.product(range(2), repeat=size):
                        i, j = [0]*3, [0]*3
                        for k, a, b in zip(free, x, y):
                            i[k], j[k] = a, b
                        for k, a in zip(traced, z):
                            i[k] = j[k] = a
                        value += matrix.get((tuple(i), tuple(j)), 0)
                    total += value*value
        result.append(total)
    return result


def check_witnesses():
    source = (LEAN / 'Minimizers.lean').read_text()
    for name, positions, expected in (
        ('sharpWitness', [((0,0,0),(0,0,0)), ((1,0,0),(1,0,0))], [2,8,10,4]),
        ('rotatedWitness', [((0,0,0),(0,1,1)), ((1,0,0),(1,1,1))], [2,4,0,0])):
        m = re.search(r'def ' + name + r'\s*:\s*Matrix 2\s*:=\s*fun i j\s*=>\s*(.*?)(?=\n\n)', source, re.S)
        require(m is not None, f'{name} missing')
        expected_body = ' + '.join(f'delta i {i} * delta j {j}' for i,j in positions)
        normalize = lambda s: re.sub(r'\s+', '', s)
        require(normalize(m.group(1)) == normalize(expected_body), f'{name} definition changed')
        require(coefficients(dict.fromkeys(positions, 1)) == expected, f'{name} coefficient mismatch')
        require(positions[0][0] != positions[1][0] and positions[0][1] != positions[1][1], f'{name} rank mismatch')
    sharp = coefficients(dict.fromkeys([((0,0,0),(0,0,0)), ((1,0,0),(1,0,0))], 1))
    rotated = coefficients(dict.fromkeys([((0,0,0),(0,1,1)), ((1,0,0),(1,1,1))], 1))
    for a in [F(-1), F(0), F(1,3), F(1,2)]:
        q = lambda c: sum((-a)**i*c[i] for i in range(4))
        curve = (1-2*a)*(1-a)**2
        require(q(sharp) == 2*curve and q(rotated) == 2*(1-2*a), 'witness polynomial mismatch')
        for i in range(4):
            t = [F(j == i) for j in range(4)]
            endpoint = t[0] - t[1]/2 + t[2]/4 - t[3]/8
            one_site = t[0] - t[3]/2
            cut_average = t[0] - (t[1]+t[2])/6 + t[3]/4
            rhs = curve*t[0] + 4*a*(1+a)/3*endpoint + a*(1-2*a)*(F(2,3)-a)*one_site + 2*a*(1-2*a)*cut_average
            require(q(t) == rhs, 'interpolation polynomial mismatch')
    print('Lean sharp and rotated witnesses: exact contractions, minors, and polynomial interpolation')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--upstream-dir', type=Path, default=Path(
        '/tmp/oqp-batch-2026/oqp02-three-copy-werner/verification/uniform'),
        help='directory containing certificate_uniform.json and the upstream algebra modules')
    args = ap.parse_args()
    certfile = args.upstream_dir / 'certificate_uniform.json'
    cert = json.loads(certfile.read_text())
    check_identity(cert)
    check_packed_coefficients(cert)
    check_witnesses()
    try:
        import numpy  # upstream requires object arrays
    except ImportError:
        import werner_exact_array
        sys.modules['numpy'] = werner_exact_array
    from werner_uniform_blocks import load_source
    records = []
    tau_dims = [([], [1,3,2,3,1]), ([0], [1,2,1,3,3]), ([1], [1,2,1,3,3]),
                ([2], [1,2,1,3,3]), ([3], [1,2,1,3,3]),
                ([0,1], [1,1,1,1,4,2]), ([0,2], [1,1,1,1,4,2]), ([0,3], [1,1,1,1,4,2])]
    roster = [(tau, list(ijk), math.prod(dims[i] for i in ijk)) for tau, dims in tau_dims
              for ijk in itertools.combinations_with_replacement(range(len(dims)), 3)]
    for index, record in enumerate(load_source(args.upstream_dir)):
        require(index < len(roster) and (record['tau'],record['blocks'],record['n']) == roster[index], f'bad roster at {index}')
        leading_minors(record)
        records.append(record)
        if (index + 1) % 50 == 0:
            print(f'Checked {index + 1} of 343 reconstructed blocks', flush=True)
    require(len(records) == 343 == len(roster), 'incomplete blocks')
    print('343 source blocks: exact symmetric positive definiteness')
    lean_matches(records)
    print('All finite checks passed')


if __name__ == '__main__':
    main()
