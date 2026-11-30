#!/usr/bin/env python3
"""Replay the EinsteinArena and PackingStar constructions with exact Gram tests."""
import argparse
import ast
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
import math
from pathlib import Path
import re
import struct
from zipfile import ZipFile


SIZES = (197056, 198550, 200044, 204520, 209496, 220440, 238350)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def npy(stream, shape, dtype):
    require(stream.read(8) == b"\x93NUMPY\x01\x00", "Expected a NumPy v1 array")
    size = int.from_bytes(stream.read(2), "little")
    header = ast.literal_eval(stream.read(size).decode("ascii"))
    require(header == dict(descr=dtype, fortran_order=False, shape=shape),
            f"Unexpected NumPy header {header}")
    fmt = struct.Struct(f"<{shape[1]}" + {"<f8": "d", "<i2": "h", "<i8": "q"}[dtype])
    for _ in range(shape[0]):
        yield fmt.unpack(stream.read(fmt.size))
    require(not stream.read(1), "Extra rows in NumPy array")


def dimension11(paper):
    section = paper.read_text().split(r"\label{app:construction}", 1)[1].split(r"\section{", 1)[0]
    pairs = [tuple(map(int, m)) for m in re.findall(r"P_\d=\((\d),(\d)\)", section)]
    frames = [tuple(map(int, m)) for m in re.findall(
        r"u_\d=\\frac\{1\}\{3\}\((-?\d),(-?\d),(-?\d)\)", section)]
    require(len(frames) == 3 and len(pairs) == 4 and "496 + 96 + 12" in section,
            "Appendix frame, pairs or construction size changed")
    # The appendix specifies layer sizes and pair incidence. These are explicit triples.
    layers = ("012 456 034 167 057 236 135 247", "015 246 047 136 023 567 127 345",
              "024 156 017 346 035 267 123 457")
    supports = [p + q for p, q in combinations(pairs, 2)]
    for k, layer in enumerate(layers, 8):
        for word in layer.split():
            t = tuple(map(int, word))
            require(all(len(set(t).intersection(p)) <= 1 for p in pairs), "Bad support")
            supports.append(t + (k,))
    # Store the two coefficient vectors for 3 times each Appendix point.
    points = []
    zeros = (0,) * 11
    for i, sign in product(range(8), (1, -1)):
        a = list(zeros)
        a[i] = 6 * sign
        points.append((a, zeros))
    for support in supports:
        for signs in product((3, -3), repeat=4):
            a = list(zeros)
            for i, sign in zip(support, signs):
                a[i] = sign
            points.append((a, zeros))
    for (u, v), frame in product(pairs, frames):
        for su, sv, sf in product((1, -1), repeat=3):
            a = list(zeros)
            a[u], a[v] = 3 * su, 3 * sv
            points.append((a, (0,) * 8 + tuple(sf * x for x in frame)))
    for u, v in combinations(frames, 2):
        for s, t in product((1, -1), repeat=2):
            points.append((zeros, (0,) * 8 + tuple(s*x + t*y for x, y in zip(u, v))))
    require(len(points) == 604, "Wrong dimension-11 count")
    for i, (a, b) in enumerate(points):
        require(dot(a, a) + 2*dot(b, b) == 36 and dot(a, b) == 0, "Wrong dimension-11 norm")
        for c, d in points[:i]:
            r, s = dot(a, c) + 2*dot(b, d), dot(a, d) + dot(b, c)
            # Compare r + s√2 with 18, preserving the sign before squaring.
            h = 18 - r
            ok = (s <= 0 or 2*s*s <= h*h) if h >= 0 else (s < 0 and h*h <= 2*s*s)
            require(ok, f"Dimension-11 separation failed at row {i}")
    print("Dimension 11: 604 points, squared radius 36", flush=True)


def dimension13(root):
    directory = root / "13D_rational_configurations"
    with ZipFile(directory / (directory.name + ".zip")) as z:
        with z.open(directory.name + "/13D-1146-cosmatrix.npy") as stream:
            # Every source value is an exactly representable multiple of 1/4.
            gram = []
            for row in npy(stream, (1146, 1146), "<f8"):
                scaled = [4*x for x in row]
                require(all(x.is_integer() for x in scaled), "Non-quarter Gram entry")
                gram.append(tuple(map(int, scaled)))
    axes = [1044, 406, 809, 586, 134, 326, 1137, 1043, 729, 551, 535]
    coords = [tuple(row[j] for j in axes) for row in gram]

    def residual(i, j):
        return 4*gram[i][j] - dot(coords[i], coords[j])

    i = next(i for i in range(1146) if residual(i, i) == 3)
    j = next(j for j in range(1146) if 3*residual(j, j) - residual(i, j)**2 == 6)
    t = residual(i, j)
    points = [x + (residual(k, i), 3*residual(k, j) - t*residual(k, i))
              for k, x in enumerate(coords)]
    for i, row in enumerate(gram):
        w = tuple(18*x for x in points[i][:11]) + (6*points[i][11], points[i][12])
        require(row[i] == 4, "Wrong dimension-13 norm")
        for j, p in enumerate(points):
            require(dot(w, p) == 72*row[j] and (i == j or row[j] <= 2),
                    f"Bad Gram entry ({i},{j})")
    print("Dimension 13: 1146 > 1130, all rational Gram entries reconstructed", flush=True)


def partition(rows, weights, radius, triples):
    require(len(set(rows)) == len(rows), "Repeated root")
    for i, x in enumerate(rows):
        w = tuple(a*b for a, b in zip(x, weights, strict=True))
        require(dot(w, x) == radius, "Wrong root norm")
        for j, y in enumerate(rows[:i]):
            v = dot(w, y)
            require(2*v <= radius, "Root separation")
            if i < 3*triples and i//3 == j//3:
                require(2*v == -radius, "Bad triangle")
            if j >= 3*triples and (i-3*triples)//2 == (j-3*triples)//2:
                require(v == -radius, "Bad antipodal pair")


def snapped(value, message):
    n = round(value)
    require(abs(value-n) < 1e-7, message)
    return n


def partitions(directory):
    with (directory / "partitioned_D5.npy").open("rb") as stream:
        d5 = list(npy(stream, (40, 5), "<i8"))
    order = (5,6,37,4,15,21,3,18,30,7,10,33,17,31,34,19,36,38,9,12,39,11,14,20,
             2,23,32,8,13,35,24,25,26,27,28,29,0,22,1,16)
    partition([d5[i] for i in order], [1]*5, 2, 12)
    with (directory / "partitioned_E7.npy").open("rb") as stream:
        e7 = [tuple(snapped(v * scale, "Unrecognized E7 coordinate")
                    for v, scale in zip(row, [math.sqrt(8)]*4 + [2]*3))
              for row in npy(stream, (126, 7), "<f8")]
    partition(e7, (1,1,1,1,2,2,2), 8, 42)
    print("D5: 12 triangles and 2 pairs. E7: 42 triangles.", flush=True)


@cache
def check_group(group):
    require(len(group) == 496, "Wrong Leech subset size")
    # Simultaneously compute a row of exact integer dots by radix packing.
    # Coordinates shifted by 4 are nonnegative. Each dot is at most 24*8².
    rows = list(group)
    cols = [int.from_bytes(b"".join((v+4).to_bytes(2, "little") for v in col), "little")
            for col in zip(*rows)]
    offsets = [4*sum(y) + 384 for y in rows]
    for i, x in enumerate(rows):
        packed = sum((v+4)*c for v, c in zip(x, cols))
        dots = struct.unpack("<496H", packed.to_bytes(992, "little"))
        shift = 4*sum(x)
        for j, val in enumerate(dots):
            actual = val - shift - offsets[j]
            require(actual == 32 if i == j else actual <= 8, "Bad Leech subset Gram entry")


def shell_data(directory):
    with ZipFile(directory / "Si_configurations.zip") as z:
        with z.open("Si_configurations/24D_196560_coordinates.npy") as stream:
            shell = set()
            words = set()
            for row in npy(stream, (196560, 24), "<f8"):
                v = tuple(map(int, row))
                require(v == row and dot(v, v) == 32, "Bad Leech shell vector")
                p = v[0] % 2
                require(all(x % 2 == p for x in v) and sum(v) % 8 == 4*p, "Leech residues")
                words.add(sum(((x-p)//2 % 2) << j for j, x in enumerate(v)))
                shell.add(v)
        with z.open("Si_configurations/24D_496_Si.npy") as stream:
            subset = frozenset(npy(stream, (496, 24), "<i2"))
    span = {0}
    for w in sorted(words):
        if w not in span:
            span.update([u ^ w for u in span])
    require(len(shell) == 196560 and span == words and len(span) == 4096, "Wrong shell/code")
    require((1 << 24)-1 in span and all(w.bit_count() in (0,8,12,16,24) for w in span),
            "Invalid Golay weights")
    # These residue conditions define an additive lattice. An even difference
    # with nonempty word has ≥8 entries of magnitude ≥2. With empty word it
    # has two multiples of 4 or a multiple of 8. An odd difference has a
    # coordinate of magnitude ≥3: a ±1 word sums to 24-2*weight ≡ 0 mod 8.
    # Thus distinct norm-32 shell points have dot ≤16 by polarization.
    require(subset <= shell, "Subset outside shell")
    check_group(subset)
    print("Leech shell: 196560 distinct norm-32 points. S_i: 496, maximum dot ≤ 8.", flush=True)
    return shell


def auxiliary_gram(lifted, pure, dimension):
    """Factor 24 times the auxiliary Gram through a positive rational pivot minor.

    Lifted tails have squared norm 1/3. In odd ambient dimensions with an
    extra layer, mixed entries have the form a√3+b√6 after scaling by 24.
    """
    tails = lifted + pure
    count = len(lifted)
    surds = bool(pure) and dimension % 2 == 1
    radicals = sorted((a*math.sqrt(3) + b*math.sqrt(6), a, b)
                      for a, b in product(range(-8, 9), repeat=2))

    def entry(i, j):
        value = 24*dot(tails[i], tails[j])
        if surds and (i < count) != (j < count):
            approx, a, b = min(radicals, key=lambda v: abs(v[0]-value))
            require(abs(approx-value) < 1e-7, "Unknown mixed Gram entry")
            return (0, a, b)
        return (snapped(value, "Nonintegral scaled auxiliary Gram entry"), 0, 0)

    # Each residual column records products with one orthogonalized pivot.
    pivots, columns, squared = [], [], []
    for i in range(count):
        col = [Fraction(entry(i, j)[0]) for j in range(count)]
        for old, norm in zip(columns, squared):
            c = old[i] / norm
            col = [x-c*y for x, y in zip(col, old)]
        require(col[i] >= 0, "Indefinite pivot")
        if col[i]:
            pivots.append(i)
            squared.append(col[i])
            columns.append(col)
        if len(pivots) == dimension:
            break
    require(len(pivots) == dimension, "Unexpected auxiliary dimension")
    coords = []
    for i in range(len(tails)):
        row = []
        for k, pivot in enumerate(pivots):
            comp = list(entry(i, pivot))
            for j in range(k):
                factor = columns[j][pivot] / squared[j]
                comp = [x-factor*y for x, y in zip(comp, row[j])]
            row.append(comp)
        coords.append(row)
    # Clear denominators once. Across rows each entry uses either the
    # rational component or just the two radical components.
    unit = math.lcm(*(Fraction(v).denominator for row in coords for comp in row for v in comp))
    denom = math.lcm(*(v.numerator for v in squared))
    weights = [int(denom/v) for v in squared]
    coords = [list(zip(*[[int(unit*v) for v in comp] for comp in row])) for row in coords]
    scale = unit*unit*denom
    bound = math.isqrt(3*10**24), math.isqrt(6*10**24)
    for i, (u, a, b) in enumerate(coords):
        wu, wa, wb = [tuple(x*y for x, y in zip(weights, col)) for col in (u, a, b)]
        for j, (v, c, d) in enumerate(coords[:i+1]):
            r, s, t = entry(i, j)
            require(dot(wu,v) + 3*dot(wa,c) + 6*dot(wb,d) == scale*r and
                    dot(wa,d) + dot(wb,c) == 0 and
                    dot(wu,c) + dot(wa,v) == scale*s and dot(wu,d) + dot(wb,v) == scale*t,
                    f"Auxiliary Gram rank certificate failed at ({i},{j})")
            if i == j:
                require((r,s,t) == ((8 if i < count else 24),0,0), "Wrong auxiliary norm")
            else:
                limit = 4 if i < count else 12
                # Exact rational upper endpoints for each signed radical.
                upper = r*10**12 + sum(x*(lo + int(x > 0)) for x, lo in zip((s,t), bound))
                require(upper <= limit*10**12, "Auxiliary angle exceeds its cap")
    return {(lifted[j], lifted[i]): entry(i, j)[0]
            for i in range(count) for j in range(count)}


def assembly(directory, shell):
    with ZipFile(directory / "25D-31D_new_bounds_configurations.zip") as archive:
        for d, n in enumerate(SIZES, 25):
            keep, pure = set(), set()
            fibers = defaultdict(set)
            name = f"25D-31D_new_bounds_configurations/{d}D_{n}_coordinates.npy"
            # Each floating coordinate identifies a candidate exact lattice
            # integer. Repeated values can share the decoding step.
            @cache
            def decode(x, lifted):
                return snapped(x * math.sqrt(48 if lifted else 32), "Bad shell coordinate")

            with archive.open(name) as stream:
                for row in npy(stream, (n, d), "<f8"):
                    tail = row[24:]
                    lifted = any(tail)
                    if lifted and not any(row[:24]):
                        require(tail not in pure, "Repeated pure direction")
                        pure.add(tail)
                        continue
                    v = tuple(decode(x, lifted) for x in row[:24])
                    part = fibers[tail] if lifted else keep
                    require(v not in part, "Repeated assembled vector")
                    part.add(v)

            gram = auxiliary_gram(list(fibers), list(pure), d-24)
            groups = defaultdict(list)
            for tail, rows in fibers.items():
                groups[frozenset(rows)].append(tail)
            occupied = keep.copy()
            for group, directions in groups.items():
                check_group(group)
                require(occupied.isdisjoint(group), "Overlapping Leech parts")
                occupied.update(group)
                for x, y in combinations(directions, 2):
                    require(gram[x, y] <= -4, "Same-base fiber angle")
            require(occupied == shell, "Assembled shell differs from reference")
            total = len(shell) + sum(len(g)*(len(t)-1) for g,t in groups.items()) + len(pure)
            require(total == n, "Assembly count mismatch")
            multiplicities = dict(sorted(Counter(map(len, groups.values())).items()))
            print(f"Dimension {d}: {total} points, groups by multiplicity {multiplicities}, "
                  f"{len(pure)} extra points", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paper", type=Path, default=Path("/tmp/arxiv-2606.10402/main.tex"))
    parser.add_argument("--packingstar", type=Path, default=Path("/tmp/PackingStar"))
    args = parser.parse_args()
    dimension11(args.paper)
    dimension13(args.packingstar)
    directory = args.packingstar / "25D-31D"
    partitions(directory)
    assembly(directory, shell_data(directory))


if __name__ == "__main__":
    main()
