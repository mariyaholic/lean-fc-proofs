#!/usr/bin/env python3
"""Verify acute witness sets independently and format Lean 4 record definitions."""

import argparse
import json
import sys
from pathlib import Path

BASELINE_OEIS = {
    0: 1, 1: 2, 2: 2, 3: 4, 4: 5, 5: 6, 6: 8, 7: 9, 8: 10, 9: 16, 10: 17,
    11: 24, 12: 32, 13: 33, 14: 64, 15: 128,
}

BASELINE_KAMENETSKY_2026 = {
    **BASELINE_OEIS,
    16: 128, 17: 129, 18: 129, 19: 130, 20: 130, 21: 131, 22: 131, 23: 132, 24: 133,
    25: 160, 26: 200,
}


def is_acute(n: int, masks: list[int]) -> tuple[bool, str]:
    if len(set(masks)) != len(masks):
        return False, "duplicate vertices"
    limit = 1 << n
    for x in masks:
        if x < 0 or x >= limit:
            return False, f"mask {x} out of range [0, {limit})"
    m = len(masks)
    for i in range(m):
        xi = masks[i]
        for j in range(i + 1, m):
            xj = masks[j]
            ij = xi ^ xj
            for k in range(j + 1, m):
                xk = masks[k]
                if (ij & (xk ^ xj)) == 0:
                    return False, f"right angle at middle={xj} ({xi}, {xj}, {xk})"
                if (ij & (xk ^ xi)) == 0:
                    return False, f"right angle at middle={xi} ({xj}, {xi}, {xk})"
                if ((xi ^ xk) & (xj ^ xk)) == 0:
                    return False, f"right angle at middle={xk} ({xi}, {xj}, {xk})"
    return True, "ok"


def format_lean_record(n: int, masks: list[int], prefix: str = "record") -> str:
    sorted_masks = sorted(masks)
    k = len(sorted_masks)
    lines = [f"def {prefix}Masks{n} : List Nat :=", "  ["]
    for i in range(0, k, 12):
        chunk = ", ".join(str(x) for x in sorted_masks[i : i + 12])
        suffix = "," if i + 12 < k else ""
        lines.append(f"    {chunk}{suffix}")
    lines.extend([
        "  ]",
        "",
        f"def {prefix}{n} : List (Point {n}) :=",
        f"  {prefix}Masks{n}.map (ofMask {n})",
        "",
        f"theorem isAcute_{prefix}{n} : IsAcute {prefix}{n} :=",
        f"  (checkAcuteMatrix_sound (n := {n}) (xs := {prefix}Masks{n}) (by decide)).2",
        "",
        f"theorem hasAcuteSet_{n}_{k} : HasAcuteSet {n} {k} :=",
        f"  ⟨{prefix}{n}, isAcute_{prefix}{n}, rfl⟩",
        "",
    ])
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify and export acute sets to Lean 4")
    parser.add_argument("input", type=Path, help="Path to JSON or text file with n and masks")
    parser.add_argument("--out", type=Path, help="Optional output file path")
    parser.add_argument("--prefix", default="record", help="Lean identifier prefix (default: record)")
    args = parser.parse_args()

    text = args.input.read_text()
    records = []
    data = json.loads(text)
    if isinstance(data, dict):
        data = [data]
    for entry in data:
        n = int(entry["n"])
        masks = sorted(int(x) for x in entry["masks"])
        ok, reason = is_acute(n, masks)
        if not ok:
            print(f"INVALID n={n} k={len(masks)}: {reason}", file=sys.stderr)
            return 1
        base = BASELINE_KAMENETSKY_2026.get(n, 0)
        tag = "RECORD > Kamenetsky 2026" if len(masks) > base else "verified"
        print(f"n={n}: |S|={len(masks)} (baseline={base}) -> {tag}")
        records.append((n, masks))

    out_text = "\n".join(format_lean_record(n, m, args.prefix) for n, m in records)
    if args.out:
        args.out.write_text(out_text)
    else:
        print(out_text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
