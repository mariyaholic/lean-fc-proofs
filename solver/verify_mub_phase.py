#!/usr/bin/env python3
"""Read the v1 TeX phase formulas and check exact and floating-point overlaps."""
import argparse
import ast
import cmath
import itertools
import json
import math
import operator
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
FACTORS = {12: (6, 2), 36: (3, 3, 2, 2), 48: (3, 2, 2, 2, 2),
           96: (3,) + (2,) * 5, 108: (3, 3, 3, 2, 2), 192: (3,) + (2,) * 6}
COUNTS = {12: 4, 36: 6, 48: 5, 96: 5, 108: 6, 192: 5}
BINARY = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul,
          ast.Pow: operator.pow}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def match(pattern, source):
    found = re.search(pattern, source)
    require(found, f"Missing TeX expression matching {pattern}")
    return found.groups()


def integer(expr, env):
    """Evaluate only arithmetic and the variables used in the exponent polynomials."""
    stack = []
    for ch in expr:
        if ch in "([":
            stack.append(")" if ch == "(" else "]")
        elif ch in ")]":
            require(stack and stack.pop() == ch, f"Unbalanced delimiter in {expr}")
    require(not stack, f"Unbalanced delimiter in {expr}")
    expr_norm = expr.translate(str.maketrans({"[": "(", "]": ")"}))
    raw_tokens = re.findall(r"\s+|y_[1-6](?![0-9])|[xzt]|[0-9]+|[-+()^]", expr_norm)
    require("".join(raw_tokens) == expr_norm, f"Unknown exponent syntax in {expr}")
    tokens = [tok for tok in raw_tokens if not tok.isspace()]
    require(tokens, f"Empty exponent in {expr}")
    python = []
    for i, token in enumerate(tokens):
        if i and tokens[i - 1] == "^":
            require(len(token) == 1 and token.isdigit(), f"Invalid unbraced exponent in {expr}")
        if i >= 2 and token == "^" and tokens[i - 2] == "^":
            raise ValueError(f"Double superscript in {expr}")
        if i and tokens[i - 1].isdigit() and token.isdigit():
            raise ValueError(f"Ambiguous adjacent integers in {expr}")
        if i and (tokens[i - 1][-1].isalnum() or tokens[i - 1] == ")") and (
                token[0].isalnum() or token == "("):
            python.append("*")
        python.append("**" if token == "^" else token)

    def visit(node):
        if isinstance(node, ast.BinOp) and type(node.op) in BINARY:
            left, right = visit(node.left), visit(node.right)
            if isinstance(node.op, ast.Pow):
                require(right >= 0, f"Negative exponent in {expr}")
            return BINARY[type(node.op)](left, right)
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -visit(node.operand)
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return node.value
        if isinstance(node, ast.Name):
            require(node.id in env, f"Unknown variable {node.id} in {expr}")
            return env[node.id]
        raise ValueError(f"Unknown arithmetic in {expr}")

    try:
        tree = ast.parse("".join(python), mode="eval").body
    except SyntaxError as exc:
        raise ValueError(f"Invalid arithmetic syntax in {expr}") from exc
    return visit(tree)


PHASE = re.compile(
    r"(\\omega(?![A-Za-z])|\\zeta(?![A-Za-z])|\(\s*-\s*1\s*\)|(?<![0-9])1(?![0-9])|[iuv])"
    r"(?:\s*\^\s*(?:\{([^{}]+)\}|(\d)(?![0-9])))?"
)
_TEX_SPACE = re.compile(r"(\\+)(?:[,;:! ]|q?quad(?![A-Za-z])|label\{[^}]*\}|no(?:tag|number)(?![A-Za-z]))")


def _strip_tex_spaces(text):
    return _TEX_SPACE.sub(
        lambda m: m.group(1)[:-1] + " " if len(m.group(1)) % 2 == 1 else m.group(0),
        text,
    )


def _normalize_tex(text):
    from mub_phase_648 import _strip_tex_comments

    text = _strip_tex_spaces(_strip_tex_comments(text))
    text = re.sub(r"\\\\", " \\\\\\\\ ", text)
    return re.sub(r"\s+", " ", text)


def phase(expr, env):
    roots = {r"\omega": 4, r"\zeta": 2, "(-1)": 6, "i": 3, "1": 0}
    roots.update(env)
    expr = _strip_tex_spaces(expr).strip()
    require(expr, "Empty phase expression")
    angle = 0
    prev_digit = False
    while expr:
        part = PHASE.match(expr)
        require(part, f"Unknown phase factor in {expr}")
        base, braced, bare = part.groups()
        base = re.sub(r"\s+", "", base)
        require(base in roots, f"Unknown phase symbol {base}")
        if base == "1" and prev_digit:
            raise ValueError(f"Ambiguous adjacent unit factor in {expr}")
        angle += roots[base] * integer(braced or bare or "1", env)
        prev_digit = (base == "1") and (braced is None) and (bare is None)
        expr = expr[part.end():].lstrip()
    return angle % 12


def read_vectors(paper, supp):
    """Interpret the displayed right-hand sides in source row order."""
    paper, supp = (_normalize_tex(text) for text in (paper, supp))

    def vector(a, d):
        return rf"\\mathbf(?:\s+w|\s*\{{\s*w\s*\}})_{a}\s*\^\s*\{{\s*\({d}\)\s*\}}"

    row_break = r"\\\\(?:\s*\*)?(?:\s*\[[^\]]*\])?"
    lhs_start = rf"(?:^|{row_break}|&|[.,;:]|\\(?:begin|end|text)\{{[^}}]+\}}|\\[\[\]]|\$)\s*"
    next_eq = r"(?:u\s*=\s*&|v\s*=\s*&|c_[2-5]\s*&\s*=|\(?\s*\\mathbf(?:\s+w|\s*\{\s*w\s*\})_|\(\s*L_1\b)"
    end_punct = rf"(?:,|&\s*(?={next_eq})|\.(?![0-9])|{row_break}(?=\s*(?:{next_eq}|\\(?:end|text|intertext)(?![A-Za-z])|$))|\\end(?![A-Za-z]))"
    delim = rf"(?={end_punct})"
    paren_body = r"(?:[^()]|\([^()]*\))+?"
    twelve = [[0] * 12]
    for a in (2, 3, 4):
        rhs, = match(lhs_start + vector(a, 12) + rf"\s*&\s*=\s*\(({paren_body})\)\s*{delim}", paper)
        twelve.append([phase(expr, {}) for expr in rhs.split(",")])
    require(all(len(row) == 12 for row in twelve), "Dimension-12 phase length")

    phase_atom = r"(?:[^,.&\\]|\.(?=[0-9])|\\(?!\\|end(?![A-Za-z])))+?"
    u_pat = rf"{lhs_start}u\s*=\s*&\s*({phase_atom})\s*(?=(?:(?<![A-Za-z0-9_\\])v\s*=\s*&|{end_punct}))"
    u_match = re.search(u_pat, paper)
    require(u_match, f"Missing TeX expression matching {u_pat}")
    u = u_match.group(1)
    v_rhs_pat = rf"v\s*=\s*&\s*({phase_atom})\s*(?=(?:\(\s*\\mathbf(?:\s+w|\s*\{{\s*w\s*\}})_|{end_punct}))"
    v_match = re.match(rf"\s*{v_rhs_pat}", paper[u_match.end():])
    if v_match:
        v = v_match.group(1)
        v_end = u_match.end() + v_match.end()
    else:
        v_match = re.search(lhs_start + v_rhs_pat, paper)
        require(v_match, f"Missing TeX expression matching {lhs_start + v_rhs_pat}")
        v = v_match.group(1)
        v_end = v_match.end()
    expr36 = ["1"]
    for a in range(2, 7):
        pat36 = r"\(\s*" + vector(a, 36) + rf"\s*\)\s*_r\s*&\s*=\s*({phase_atom})\s*{delim}"
        adj36 = re.match(rf"\s*{pat36}", paper[v_end:]) if a == 2 else None
        expr36.append(adj36.group(1) if adj36 else match(lhs_start + pat36, paper)[0])

    def w108(idx):
        vec = vector(idx, 108)
        return rf"(?:\(\s*{vec}\s*\)\s*_r|{vec})"

    dots = r"\\(?:l?dots|cdots)(?![A-Za-z])"
    ellipsis_forms = [
        r"\s*,\s*".join([*(w108(i) for i in range(1, k + 1)), dots, *(w108(i) for i in range(m, 7))])
        for k in range(1, 5)
        for m in range(k + 2, 7)
    ]
    lhs108_seq = "(?:" + "|".join([r"\s*,\s*".join(w108(i) for i in range(1, 7)), *ellipsis_forms]) + ")"
    paren_pairs = (
        (r"\\left\(", r"\\right\)"),
        (r"\\bigl\(", r"\\bigr\)"),
        (r"\\Bigl\(", r"\\Bigr\)"),
        (r"\\biggl\(", r"\\biggr\)"),
        (r"\\Biggl\(", r"\\Biggr\)"),
        (r"\(", r"\)"),
    )
    lhs108 = "(?:" + "|".join(rf"{op}\s*{lhs108_seq}\s*{cl}" for op, cl in paren_pairs) + rf"|{w108('a')})"
    rhs108, = match(
        rf"{lhs_start}{lhs108}\s*(?:&\s*)?=\s*\\bigl\s*\(\s*(1\s*,\s*u\s*\\omega(?![A-Za-z]).+?)\s*\\bigr\s*\)\s*\.(?![0-9])",
        supp,
    )
    expr108 = rhs108.split(",")
    require(len(expr108) == 6, "Dimension-108 basis count")
    vecs = {12: twelve}
    for d, exprs in ((36, expr36), (108, expr108)):
        table = [[] for _ in exprs]
        for r in itertools.product(*(range(p) for p in FACTORS[d])):
            x, z, *middle, y1, y2 = r
            env = dict(x=x, z=z, y_1=y1, y_2=y2)
            env.update(u=phase(u, env), v=phase(v, env))
            if middle:
                env["t"] = middle[0]
            for row, expr in zip(table, exprs):
                row.append(phase(expr, env))
        vecs[d] = table

    formulas = []
    for a in range(2, 6):
        sign, choices = match(lhs_start + r"\(\s*" + vector(a, 48) +
                              rf"\s*\)\s*_r\s*&\s*=\s*(\(\s*-\s*1\s*\)\s*\^\s*\{{[^}}]+\}})\s*\(({paren_body})\)\s*_\s*\{{\s*z\s*\+\s*1\s*\}}\s*{delim}", supp)
        correction, = match(rf"{lhs_start}c_{a}\s*&\s*=\s*({phase_atom})\s*{delim}", supp)
        choice_list = choices.split(",")
        require(len(choice_list) == 3, f"Dimension-48 choice count for a={a}")
        formulas.append((sign, choice_list, correction))
    linear, = match(lhs_start + rf"\(\s*L_1\s*,\s*L_2\s*,\s*L_3\s*,\s*L_4\s*,\s*L_5\s*\)\s*=\s*\(({paren_body})\)\s*(?=(?:{end_punct}|$))", supp)
    linear = linear.split(",")
    require(len(linear) == 5, "Dimension-192 linear form count")
    for d in (48, 96, 192):
        table = [[] for _ in range(1 + len(formulas))]
        for z, *bits in itertools.product(*(range(p) for p in FACTORS[d])):
            env = {f"y_{j}": bit for j, bit in enumerate(bits, 1)}
            base0 = 6 * bits[-1] * integer(linear[0], env) if d == 192 else 0
            table[0].append(base0 % 12)
            for a, (sign, choices, correction) in enumerate(formulas, 1):
                value = phase(sign, env) + phase(choices[z], env)
                if d >= 96:
                    value += phase(correction, env)
                if d == 192:
                    value += 6 * bits[-1] * integer(linear[a], env)
                table[a].append(value % 12)
        vecs[d] = table
    return vecs


def exact_norm(counts):
    """Reduce P(X)P(X^{-1}) first modulo X^12-1, then modulo X^4-X^2+1."""
    coeff = [sum(v * counts[(j-k) % 12] for j, v in enumerate(counts)) for k in range(12)]
    for k in range(11, 3, -1):
        coeff[k-2] += coeff[k]
        coeff[k-4] -= coeff[k]
    return coeff[:4]


def check_fourier(d, vectors):
    factors = FACTORS[d]
    coords = list(itertools.product(*(range(p) for p in factors)))
    require(len(vectors) == COUNTS[d] and all(len(v) == d for v in vectors), f"Shape, d={d}")
    # Every column pair has the character of its coordinatewise difference.
    frequencies = [[sum(a*b*(12//p) for a, b, p in zip(row, col, factors)) % 12
                    for row in coords] for col in coords]
    for k, freq in enumerate(frequencies):
        coeff = [freq.count(i) for i in range(12)]
        require(exact_norm(coeff) == [0 if k else d*d, 0, 0, 0], f"Fourier Gram, d={d}, k={k}")
    for a, b in itertools.combinations(range(len(vectors)), 2):
        mask = [y-x for x, y in zip(vectors[a], vectors[b])]
        for k, freq in enumerate(frequencies):
            coeff = [0]*12
            for t, f in zip(mask, freq):
                coeff[(t + f) % 12] += 1
            require(exact_norm(coeff) == [d, 0, 0, 0], f"Overlap, d={d}, a={a}, b={b}, k={k}")

    # Build normalized columns directly and evaluate all inner products numerically.
    fourier = [[cmath.exp(math.tau*1j*sum(a*b/p for a, b, p in zip(row, col, factors))) /
                math.sqrt(d) for row in coords] for col in coords]
    bases = []
    error = 0.0
    target = 1 / math.sqrt(d)
    for mask in vectors:
        w = [cmath.exp(math.pi*1j*t/6) for t in mask]
        cols = [[z*phase_value for z, phase_value in zip(col, w)] for col in fourier]
        error = max(error, max(abs(abs(z)-target) for col in cols for z in col))
        for a in bases:
            error = max(error, max(abs(abs(sum(map(operator.mul, x, y))) - target)
                                   for x in a for y in cols))
        bases.append([[z.conjugate() for z in col] for col in cols])
    require(error < 1e-11, f"Numerical error {error} at d={d}")
    print(f"d={d:3}  bases={len(vectors)+1:2}  exact PASS  largest numerical error {error:.3g}",
          flush=True)


def compare_lean(vectors):
    from mub_phase_648 import expected_lean_table_648
    pkg = ROOT / "lean/mub-phase-certify"
    lines = [
        "import MubPhaseCertify.PhaseVectors",
        "import MubPhaseCertify.Dim648",
        "open MubPhaseCertify.PhaseVectors",
    ]
    for d in FACTORS:
        lines.append(f"#eval (List.range {COUNTS[d]}).map fun a => "
                     f"(List.range {d}).map fun r => (d{d} a r) % 12")
    lines.append("#eval MubPhaseCertify.Dim648.differenceTable.toList.map Array.toList")
    env = dict(os.environ, PATH=f"{Path.home()}/.elan/bin:{os.environ['PATH']}")
    with tempfile.NamedTemporaryFile("w", suffix=".lean") as scratch:
        scratch.write("\n".join(lines)); scratch.flush()
        result = subprocess.check_output(["lake", "env", "lean", scratch.name],
                                         cwd=pkg, env=env, text=True)
    tables, end = [], result.lstrip()
    while end:
        table, size = json.JSONDecoder().raw_decode(end)
        tables.append(table)
        end = end[size:].lstrip()
    expected = [vectors[d] for d in FACTORS] + [expected_lean_table_648()]
    require(tables == expected, "Lean and TeX phases or d=648 difference table differ")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tex-dir", type=Path, default=Path("/tmp/arxiv-2609.40311"))
    parser.add_argument("--compare-lean", action="store_true", help="compare all six Fourier phase tables and d=648 differenceTable with the built Lean modules")
    args = parser.parse_args()
    paper = (args.tex_dir / "paper_body.tex").read_text()
    supp = (args.tex_dir / "supp_body.tex").read_text()
    vectors = read_vectors(paper, supp)
    for d in FACTORS:
        check_fourier(d, vectors[d])
    from mub_phase_648 import verify648
    verify648(supp)
    if args.compare_lean:
        compare_lean(vectors)
        print("All six Lean Fourier phase tables and the d=648 difference table match the TeX.")


if __name__ == "__main__":
    main()
