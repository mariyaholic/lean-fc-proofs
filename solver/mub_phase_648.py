"""Independent, factorized check of the supplement's 648-dimensional construction.

The difference table lives in (Z/2)^2 x (Z/3)^2.  The first bit
selects 1 or i, rather than representing a character of Z/2.
"""
import cmath
import itertools
import math
import re
from pathlib import Path

TABLE = [
    [(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)],
    [(0, 0, 0, 0), (0, 1, 0, 0), (1, 1, 1, 2), (0, 0, 1, 0), (0, 1, 2, 0), (0, 1, 1, 0), (1, 0, 1, 0), (1, 1, 0, 0), (1, 0, 0, 0)],
    [(0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 2, 1), (1, 0, 1, 0), (0, 0, 1, 0), (0, 1, 2, 0), (1, 1, 0, 1), (0, 1, 1, 0), (1, 1, 1, 0)],
    [(0, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 2), (0, 1, 0, 0), (1, 1, 1, 0), (1, 1, 2, 0), (1, 0, 1, 2), (1, 0, 2, 1), (0, 1, 1, 2)],
    [(0, 0, 0, 0), (0, 0, 0, 1), (0, 1, 2, 0), (1, 1, 0, 0), (1, 0, 2, 0), (1, 1, 0, 2), (1, 0, 2, 2), (0, 1, 0, 2), (1, 1, 2, 1)],
    [(0, 0, 0, 0), (0, 1, 0, 1), (0, 1, 0, 2), (1, 0, 2, 0), (1, 0, 1, 0), (0, 0, 1, 2), (0, 0, 2, 1), (1, 0, 2, 2), (0, 1, 1, 1)],
    [(0, 0, 0, 0), (1, 0, 0, 1), (1, 1, 1, 1), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 2, 2), (0, 1, 0, 1), (0, 0, 2, 2), (0, 0, 1, 1)],
    [(0, 0, 0, 0), (1, 1, 0, 1), (0, 1, 1, 1), (0, 1, 2, 0), (0, 0, 2, 0), (1, 0, 0, 2), (0, 1, 0, 0), (1, 1, 1, 0), (1, 0, 2, 0)],
    [(0, 0, 0, 0), (0, 0, 0, 2), (1, 1, 1, 0), (1, 1, 2, 0), (0, 1, 1, 0), (1, 0, 0, 1), (1, 1, 2, 2), (1, 0, 1, 1), (0, 1, 2, 2)],
    [(0, 0, 0, 0), (0, 1, 0, 2), (1, 0, 2, 2), (0, 0, 2, 0), (1, 1, 0, 0), (1, 0, 1, 1), (0, 1, 1, 0), (0, 1, 2, 1), (1, 1, 0, 2)],
    [(0, 0, 0, 0), (1, 0, 0, 2), (1, 0, 0, 1), (1, 1, 1, 0), (1, 1, 2, 0), (0, 0, 2, 1), (0, 0, 1, 2), (1, 1, 1, 1), (1, 0, 2, 2)],
    [(0, 0, 0, 0), (1, 1, 0, 2), (1, 0, 1, 0), (0, 1, 1, 0), (1, 0, 0, 0), (0, 1, 1, 1), (1, 1, 2, 1), (0, 0, 0, 2), (0, 0, 0, 1)],
    [(0, 0, 0, 0), (0, 0, 1, 0), (0, 0, 2, 0), (0, 0, 0, 1), (0, 0, 0, 2), (0, 0, 1, 1), (0, 0, 2, 2), (0, 0, 1, 2), (0, 0, 2, 1)],
    [(0, 0, 0, 0), (0, 1, 1, 0), (1, 1, 0, 2), (0, 0, 1, 1), (0, 1, 2, 2), (0, 1, 2, 1), (1, 0, 0, 2), (1, 1, 1, 2), (1, 0, 2, 1)],
    [(0, 0, 0, 0), (1, 0, 1, 0), (0, 0, 1, 1), (1, 0, 1, 1), (0, 0, 1, 2), (0, 1, 0, 1), (1, 1, 2, 0), (0, 1, 2, 2), (1, 1, 0, 1)],
    [(0, 0, 0, 0), (1, 1, 1, 0), (0, 0, 0, 2), (0, 1, 0, 1), (1, 1, 1, 2), (1, 1, 0, 1), (1, 0, 0, 1), (1, 0, 0, 0), (0, 1, 0, 0)],
    [(0, 0, 0, 0), (0, 0, 1, 1), (0, 1, 1, 0), (1, 1, 0, 1), (1, 0, 2, 2), (1, 1, 1, 0), (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 2)],
    [(0, 0, 0, 0), (0, 1, 1, 1), (0, 1, 2, 2), (1, 0, 2, 1), (1, 0, 1, 2), (0, 0, 2, 0), (0, 0, 1, 0), (1, 0, 0, 1), (0, 1, 0, 2)],
    [(0, 0, 0, 0), (1, 0, 1, 1), (1, 1, 0, 1), (1, 0, 0, 1), (0, 1, 0, 2), (1, 1, 0, 0), (0, 1, 2, 0), (0, 0, 0, 1), (0, 0, 0, 2)],
    [(0, 0, 0, 0), (1, 1, 1, 1), (0, 1, 0, 1), (0, 1, 2, 1), (0, 0, 2, 2), (1, 0, 1, 0), (0, 1, 2, 2), (1, 1, 2, 2), (1, 0, 1, 1)],
    [(0, 0, 0, 0), (0, 0, 1, 2), (1, 1, 0, 0), (1, 1, 2, 1), (0, 1, 1, 2), (1, 0, 1, 2), (1, 1, 1, 1), (1, 0, 2, 0), (0, 1, 1, 0)],
    [(0, 0, 0, 0), (0, 1, 1, 2), (1, 0, 1, 2), (0, 0, 2, 1), (1, 1, 0, 2), (1, 0, 2, 2), (0, 1, 0, 2), (0, 1, 0, 0), (1, 1, 2, 0)],
    [(0, 0, 0, 0), (1, 0, 1, 2), (1, 0, 2, 1), (1, 1, 1, 1), (1, 1, 2, 2), (0, 0, 0, 2), (0, 0, 0, 1), (1, 1, 2, 0), (1, 0, 1, 0)],
    [(0, 0, 0, 0), (1, 1, 1, 2), (1, 0, 0, 0), (0, 1, 1, 1), (1, 0, 0, 2), (0, 1, 2, 2), (1, 1, 1, 0), (0, 0, 1, 1), (0, 0, 2, 2)],
    [(0, 0, 0, 0), (0, 0, 2, 0), (0, 0, 1, 0), (0, 0, 0, 2), (0, 0, 0, 1), (0, 0, 2, 2), (0, 0, 1, 1), (0, 0, 2, 1), (0, 0, 1, 2)],
    [(0, 0, 0, 0), (0, 1, 2, 0), (1, 1, 2, 2), (0, 0, 1, 2), (0, 1, 2, 1), (0, 1, 0, 2), (1, 0, 2, 1), (1, 1, 2, 1), (1, 0, 1, 2)],
    [(0, 0, 0, 0), (1, 0, 2, 0), (0, 0, 0, 1), (1, 0, 1, 2), (0, 0, 1, 1), (0, 1, 1, 2), (1, 1, 1, 2), (0, 1, 0, 1), (1, 1, 2, 2)],
    [(0, 0, 0, 0), (1, 1, 2, 0), (0, 0, 2, 2), (0, 1, 0, 2), (1, 1, 1, 1), (1, 1, 1, 2), (1, 0, 2, 0), (1, 0, 1, 2), (0, 1, 2, 1)],
    [(0, 0, 0, 0), (0, 0, 2, 1), (0, 1, 0, 0), (1, 1, 0, 2), (1, 0, 2, 1), (1, 1, 2, 1), (1, 0, 0, 0), (0, 1, 2, 0), (1, 1, 0, 0)],
    [(0, 0, 0, 0), (0, 1, 2, 1), (0, 1, 1, 2), (1, 0, 2, 2), (1, 0, 1, 1), (0, 0, 0, 1), (0, 0, 0, 2), (1, 0, 1, 0), (0, 1, 2, 0)],
    [(0, 0, 0, 0), (1, 0, 2, 1), (1, 1, 2, 1), (1, 0, 0, 2), (0, 1, 0, 1), (1, 1, 1, 1), (0, 1, 1, 2), (0, 0, 1, 0), (0, 0, 2, 0)],
    [(0, 0, 0, 0), (1, 1, 2, 1), (0, 1, 2, 1), (0, 1, 2, 2), (0, 0, 2, 1), (1, 0, 2, 1), (0, 1, 1, 1), (1, 1, 0, 1), (1, 0, 0, 2)],
    [(0, 0, 0, 0), (0, 0, 2, 2), (1, 1, 2, 0), (1, 1, 2, 2), (0, 1, 1, 1), (1, 0, 2, 0), (1, 1, 0, 0), (1, 0, 0, 2), (0, 1, 0, 1)],
    [(0, 0, 0, 0), (0, 1, 2, 2), (1, 0, 0, 2), (0, 0, 2, 2), (1, 1, 0, 1), (1, 0, 0, 0), (0, 1, 2, 1), (0, 1, 1, 2), (1, 1, 1, 1)],
    [(0, 0, 0, 0), (1, 0, 2, 2), (1, 0, 1, 1), (1, 1, 1, 2), (1, 1, 2, 1), (0, 0, 1, 0), (0, 0, 2, 0), (1, 1, 0, 2), (1, 0, 0, 1)],
    [(0, 0, 0, 0), (1, 1, 2, 2), (1, 0, 2, 0), (0, 1, 1, 2), (1, 0, 0, 1), (0, 1, 0, 0), (1, 1, 0, 2), (0, 0, 2, 0), (0, 0, 1, 0)],
]


def _parse_cell(cell: str) -> tuple[int, int, int, int]:
    s = cell.strip()
    if s.startswith('$') or s.endswith('$'):
        if not (len(s) >= 2 and s.startswith('$') and s.endswith('$')):
            raise ValueError(f'unmatched $ in source difference table cell: {cell!r}')
        s = s[1:-1].strip()
    if s.startswith(r'\texttt{') or s.endswith('}'):
        if not (s.startswith(r'\texttt{') and s.endswith('}')):
            raise ValueError(f'unmatched \\texttt in source difference table cell: {cell!r}')
        s = s[len(r'\texttt{'):-1].strip()
    if s.startswith('(') or s.endswith(')'):
        if not (len(s) >= 2 and s.startswith('(') and s.endswith(')')):
            raise ValueError(f'unmatched parentheses in source difference table cell: {cell!r}')
        s = s[1:-1].strip()
    m = re.fullmatch(r'([01])([01])([012])([012])', s) or re.fullmatch(
        r'([01])\s*,\s*([01])\s*,\s*([012])\s*,\s*([012])', s
    )
    if not m:
        raise ValueError(f'malformed source difference table cell: {cell!r}')
    return tuple(map(int, m.groups()))


def _strip_tex_comments(tex: str) -> str:
    out = []
    skip_ws = False
    for line in tex.splitlines():
        if skip_ws:
            line = line.lstrip(' \t')
            skip_ws = False
        bs = 0
        comment_at = None
        for i, ch in enumerate(line):
            if ch == '\\':
                bs += 1
            elif ch == '%' and bs % 2 == 0:
                comment_at = i
                break
            else:
                bs = 0
        if comment_at is not None:
            prefix = line[:comment_at]
            if re.search(r'(?<!\\)(?:\\\\)*\\[A-Za-z]+$', prefix):
                out.append(prefix + ' ')
            else:
                out.append(prefix)
            skip_ws = True
        else:
            out.append(line + '\n')
    return ''.join(out)


def _header_col_index(cell: str) -> int | None:
    s = cell.strip()
    if s.startswith('$') or s.endswith('$'):
        if not (len(s) >= 2 and s.startswith('$') and s.endswith('$')):
            return None
        s = s[1:-1].strip()
    m = re.fullmatch(r'(?:[A-Za-z]+(?:_(?:\{([1-8])\}|([1-8]))|\s*([1-8]))|([1-8]))', s)
    if not m:
        return None
    return int(next(g for g in m.groups() if g is not None))


def _is_valid_header_row(parts: list[str]) -> bool:
    left_cols = [c.strip() for c in parts[1:9]]
    right_cols = [c.strip() for c in parts[10:18]]
    if not all(left_cols) or left_cols != right_cols:
        return False
    return [_header_col_index(c) for c in left_cols] == list(range(1, 9))


def _source_table(tex):
    cleaned = _strip_tex_comments(tex)
    header = r'\begin{tabular}{r|cccccccc|r|cccccccc}'
    start = cleaned.index(header) + len(header)
    end = cleaned.index(r'\end{tabular}', start)
    table_body = cleaned[start:end]
    if r'\bottomrule' not in table_body:
        raise ValueError(r'missing \bottomrule in source difference table')
    body, _, after_bottom = table_body.partition(r'\bottomrule')
    if after_bottom.strip():
        raise ValueError(r'unexpected content after \bottomrule in source difference table')
    rows = {}
    seen_header = False
    for chunk in re.split(r'\\\\', body):
        s = re.sub(r'\\(?:toprule|midrule|hline)\b', '', chunk).strip()
        if not s:
            continue
        parts = s.split('&')
        if len(parts) != 18:
            raise ValueError(f'malformed row in source difference table: {chunk!r}')
        if not rows and not seen_header and not parts[0].strip().isdigit() and not parts[9].strip().isdigit():
            if not _is_valid_header_row(parts):
                raise ValueError(f'malformed header row in source difference table: {chunk!r}')
            seen_header = True
            continue
        if not parts[0].strip().isdigit() or not parts[9].strip().isdigit():
            raise ValueError(f'malformed row index in source difference table: {chunk!r}')
        for offset in (0, 9):
            idx = int(parts[offset])
            vals = [_parse_cell(cell) for cell in parts[offset + 1:offset + 9]]
            if idx in rows:
                raise ValueError('duplicate row in source difference table')
            rows[idx] = [(0, 0, 0, 0)] + vals
    if sorted(rows) != list(range(36)):
        raise ValueError('incomplete source difference table')
    return [rows[i] for i in range(36)]


def paley36():
    """Paley type II from the symmetric conference matrix for GF(17)."""
    residues = {x*x % 17 for x in range(1, 17)}
    def conference(i, j):
        if i == j:
            return 0
        if i == 0 or j == 0:
            return 1
        return 1 if (j - i) % 17 in residues else -1
    a = ((1, 1), (1, -1))
    b = ((1, -1), (-1, -1))
    return [[conference(i // 2, j // 2) * a[i % 2][j % 2]
             + (i // 2 == j // 2) * b[i % 2][j % 2]
             for j in range(36)] for i in range(36)]


def verify648(supp_tex: str):
    """Check the cited table, exact factorization, and numerical overlaps.

    Returns a dictionary of check counts and maximum numerical error. Raises
    ValueError on any discrepancy, including a mismatch with the source.
    """
    if TABLE != _source_table(supp_tex):
        raise ValueError('supplement table mismatch')
    h = paley36()
    if not all(x in (-1, 1) for row in h for x in row):
        raise ValueError('Paley matrix entry not in {-1, 1}')
    for j in range(36):
        for k in range(36):
            if sum(h[c][j] * h[c][k] for c in range(36)) != (36 if j == k else 0):
                raise ValueError(f'Paley orthogonality failed at ({j}, {k})')
    group = set(itertools.product(range(2), range(2), range(3), range(3)))
    shifts = list(itertools.product(range(2), range(3), range(3)))
    max_error = 0.0
    count = 0
    for a, b in itertools.combinations(range(9), 2):
        differences = [tuple((row[a][i] - row[b][i]) % (2 if i < 2 else 3)
                             for i in range(4)) for row in TABLE]
        if set(differences) != group or len(set(differences)) != 36:
            raise ValueError(f'difference set incomplete for columns ({a}, {b})')
        for shift in shifts:
            cs = [c for c, diff in enumerate(differences) if diff[1:] == shift]
            if len(cs) != 2 or differences[cs[0]][0] == differences[cs[1]][0]:
                raise ValueError(f'block parity failed for ({a}, {b}, {shift})')
            for j in range(36):
                for k in range(36):
                    # The two exponents have opposite parity; the coefficients
                    # are signs.  Their squared complex sum is exactly two.
                    terms = [(h[c][j] * h[c][k], TABLE[c][a][0] - TABLE[c][b][0])
                             for c in cs]
                    re_part = sum(sign * ((1, 0, -1, 0)[e % 4]) for sign, e in terms)
                    im_part = sum(sign * ((0, 1, 0, -1)[e % 4]) for sign, e in terms)
                    if re_part * re_part + im_part * im_part != 2:
                        raise ValueError('exact squared complex sum != 2')
                    amp = sum(sign * (1j ** exponent) for sign, exponent in terms)
                    # Fourier factor is 18 and U contributes 1/648.
                    err = abs(abs(18 * amp / 648) ** 2 - 1 / 648)
                    max_error = max(max_error, err)
                    count += 1
    # Direct Fourier sum checks the frequency selection and normalization.
    for a, b in itertools.combinations(range(9), 2):
        for shift in shifts:
            direct = sum(
                (1j ** (row[a][0] - row[b][0]))
                * cmath.exp(2j * math.pi * (((row[a][1]-row[b][1]-shift[0])*z/2)
                    + ((row[a][2]-row[b][2]-shift[1])*x/3)
                    + ((row[a][3]-row[b][3]-shift[2])*y/3)))
                * h[c][0] * h[c][1]
                for c, row in enumerate(TABLE)
                for z, x, y in itertools.product(range(2), range(3), range(3))) / 648
            max_error = max(max_error, abs(abs(direct)**2 - 1/648))
    if not (max_error < 1e-14):
        raise ValueError(f'max_error too large: {max_error}')
    return {'hadamard_order': 36, 'difference_pairs': 36,
            'factorized_overlaps': count, 'max_squared_error': max_error}


def expected_lean_table_648():
    """Return the 36x9 integer table encoded by Dim648.differenceTable."""
    return [[e1 + 2 * e2 + 4 * t1 + 12 * t2 for (e1, e2, t1, t2) in row] for row in TABLE]


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument('supp_tex', type=Path)
    args = parser.parse_args()
    print(verify648(args.supp_tex.read_text()))
