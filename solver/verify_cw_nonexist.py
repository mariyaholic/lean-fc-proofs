#!/usr/bin/env python3
"""Independently check orbit-count obstructions in the 2026 CW data.

The multiplier theorem is a separate mathematical premise. These checks alone
exclude affine-invariant signings, not arbitrary circulant weighing matrices.
"""
from collections import defaultdict
from itertools import product
from math import gcd
from pathlib import Path
import csv
import re

ROOT = Path(__file__).resolve().parents[1]
CSV = ROOT / 'data/cw_unreviewed_2026_results.csv'
LEAN = ROOT / 'lean/cw-2026-nonexist/CwNonexistCertify/Cases2026.lean'


def prime_base(s):
    for p in range(2, s + 1):
        if s % p == 0:
            q = s
            while q % p == 0:
                q //= p
            if q != 1:
                raise ValueError(f'{s} is not a prime power')
            return p
    raise ValueError(s)


def orbits(n, p, t):
    if gcd(n, p) != 1:
        raise ValueError('affine map is not a permutation')
    seen = bytearray(n)
    result = []
    for x in range(n):
        if not seen[x]:
            cycle = []
            y = x
            while not seen[y]:
                cycle.append(y)
                seen[y] = 1
                y = (p * y + t) % n
            if y != x:
                raise AssertionError('cycle did not close at its start')
            result.append(cycle)
    assert sum(map(len, result)) == n
    return result


def signed_reachable(sizes, positive, negative):
    # Each bit in row p records a reachable negative count. Copying the row
    # array before updates prevents a single orbit being used twice.
    rows = [0] * (positive + 1)
    rows[0] = 1
    mask = (1 << (negative + 1)) - 1
    for size in sizes:
        old = rows[:]
        for p in range(positive + 1):
            rows[p] |= (old[p] << size) & mask
            if p >= size:
                rows[p] |= old[p - size]
    return bool((rows[positive] >> negative) & 1)


def subset_reachable(sizes, target):
    bits = 1
    for size in sizes:
        bits |= bits << size
    return bool((bits >> target) & 1)


def contraction_check(n, p, modulus):
    """Enumerate all feasible quotient vectors and their support counts.

    This routine applies when multiplication by p fixes each residue modulo
    modulus. Full cyclic orthogonality implies the quotient correlations are
    zero away from zero, and its zero correlation is p squared.
    """
    groups = [[] for _ in range(modulus)]
    for orbit in orbits(n, p, 0):
        residues = {x % modulus for x in orbit}
        if len(residues) != 1:
            raise ValueError('orbit crosses contraction residues')
        groups[orbit[0] % modulus].append(len(orbit))
    positive, negative = (p*p+p)//2, (p*p-p)//2
    options = []
    for group in groups:
        states = {(0, 0)}
        for size in group:
            old = states.copy()
            states |= {(a+size, b) for a, b in old if a+size <= positive}
            states |= {(a, b+size) for a, b in old if b+size <= negative}
        by_difference = defaultdict(set)
        for a, b in states:
            if abs(a-b) <= p:
                by_difference[a-b].add(a)
        options.append(by_difference)
    middle = modulus // 2
    left = defaultdict(list)
    for values in product(*(d.keys() for d in options[:middle])):
        energy = sum(x*x for x in values)
        if energy <= p*p:
            left[(sum(values), energy)].append(values)
    quotient_count = 0
    compatible_count = 0
    for right in product(*(d.keys() for d in options[middle:])):
        target = (p - sum(right), p*p - sum(x*x for x in right))
        for left_values in left.get(target, []):
            values = left_values + right
            if any(sum(values[i]*values[(i+d) % modulus] for i in range(modulus))
                   for d in range(1, modulus)):
                continue
            quotient_count += 1
            reachable = 1
            for i, value in enumerate(values):
                next_reachable = 0
                for count in options[i][value]:
                    next_reachable |= reachable << count
                reachable = next_reachable
            compatible_count += (reachable >> positive) & 1
    return quotient_count, compatible_count


def check_inflated_witness():
    pos = [0,2,3,4,5,6,9,10,11,13,14,16,17,20,21,23,25,26,28,33,34,35,41,42,43,44,47,55]
    neg = [1,7,8,12,18,22,24,27,29,30,32,36,39,40,45,49,50,52,53,54,56]
    assert len(pos) == 28 and len(neg) == 21 and not set(pos) & set(neg)
    v = [int(i in pos) - int(i in neg) for i in range(57)]
    assert all(v[i] == v[(7*i) % 57] for i in range(57))
    assert all(sum(v[i] * v[(i+d) % 57] for i in range(57)) == (49 if d == 0 else 0) for d in range(57))
    v969 = [v[i//17] if i % 17 == 0 else 0 for i in range(969)]
    assert all(sum(v969[i]*v969[(i+d)%969] for i in range(969)) == (49 if d == 0 else 0) for d in range(969))


def main():
    with CSV.open(newline='') as f:
        rows = list(csv.DictReader(f))
    aug = [r for r in rows if r['status'] == 'No' and 'Aug 2026' in r['comment']]
    sep = [r for r in rows if r['status'] == 'No' and 'Sep 2026' in r['comment']]
    assert len(aug) == 118 and len(sep) == 6
    expected = [(int(r['n']), int(r['s']), prime_base(int(r['s']))) for r in aug]
    if len(set(expected)) != len(expected):
        raise AssertionError('duplicate August case')
    text = LEAN.read_text()
    tables = re.findall(r'def cases\d+ : List \(Nat × Nat × Nat\) := \[(.*?)\]', text, re.S)
    actual = [tuple(map(int, m)) for table in tables
              for m in re.findall(r'\((\d+), (\d+), (\d+)\)', table)]
    if actual != expected:
        raise AssertionError('Lean case table differs from CSV')
    batch_text = '\n'.join(path.read_text() for path in sorted(LEAN.parent.glob('CasesBatch*.lean')))
    declarations = re.findall(r'def parts(\d+)_(\d+) : List \(Nat × Nat\) := \[([\s\S]*?)\]', batch_text)
    proven = re.findall(r'theorem rejected(\d+)_(\d+) : orbitRejected \(n := (\d+)\) (\d+) 0 (\d+) parts(\d+)_(\d+) :=', batch_text)
    if len(declarations) != len(expected) or len(proven) != len(expected):
        raise AssertionError('Lean certificate count differs from CSV')
    for (n, size, prime), declaration, theorem in zip(expected, declarations, proven):
        dn, ds, body = declaration
        if (int(dn), int(ds)) != (n, size):
            raise AssertionError(f'wrong Lean partition label for {(n, size)}')
        parts = [tuple(map(int, pair)) for pair in re.findall(r'\((\d+), (\d+)\)', body)]
        reference = [(cycle[0], len(cycle)) for cycle in orbits(n, prime, 0)]
        if parts != reference:
            raise AssertionError(f'Lean orbit partition differs for {(n, size)}')
        if tuple(map(int, theorem)) != (n, size, n, prime, size, n, size):
            raise AssertionError(f'Lean rejection statement differs for {(n, size)}')
    print('Lean table and 118 orbit partitions match CSV and independent orbit computation')
    one_dimensional_failures = 0
    classes = 0
    for n, s, p in expected:
        P, Q = (s*s+s)//2, (s*s-s)//2
        g = gcd(n, p-1)
        for t in range(g):
            sizes = list(map(len, orbits(n, p, t)))
            classes += 1
            if signed_reachable(sizes, P, Q):
                raise AssertionError(f'signed support survives: {(n,s,p,t)}')
            if subset_reachable(sizes, P) and subset_reachable(sizes, Q):
                one_dimensional_failures += 1
        # The conjugacy x -> x+a changes the shift by (1-p)a. Checking
        # the congruence guarantees every t has a representative above.
        offsets = {(1-p)*a % n for a in range(n)}
        assert all(t - t % g in offsets for t in range(n))
    print(f'August: {len(aug)} cases, {classes} affine classes, no signed support survives')
    print(f'{one_dimensional_failures} classes survive separate subset checks')
    for r in sep:
        n, s = int(r['n']), int(r['s'])
        p, g = prime_base(s), gcd(n, prime_base(s)-1)
        survivors = [t for t in range(g) if signed_reachable(list(map(len, orbits(n,p,t))), (s*s+s)//2, (s*s-s)//2)]
        print(f'September ({n}, {s*s}): count-compatible shift classes {survivors}; correlations remain to be checked')
    assert contraction_check(595, 11, 5) == (25, 20)
    assert contraction_check(805, 11, 5) == (20, 0)
    assert contraction_check(594, 13, 6) == (2, 2)
    assert contraction_check(783, 19, 3) == (1, 0)
    assert contraction_check(858, 19, 2) == (2, 0)
    assert contraction_check(858, 19, 6) == (0, 0)
    print('September contractions reject CW(805,121) via C5, CW(783,361) via C3, and CW(858,361) via C2 and C6')
    print('Further September checks: CW(595,121) C5 has 20 compatible vectors; CW(594,169) C6 has 2')
    check_inflated_witness()
    print('CW(969,49): verified 7-invariant imprimitive witness inflated from CW(57,49)')


if __name__ == '__main__':
    main()
