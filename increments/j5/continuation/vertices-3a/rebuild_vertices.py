"""Render an integer witness from local data. Do not execute the input.

The projection data for Section 4 are distributed separately by a22886:
https://github.com/a22886/low-dim-ASEP-APPT/blob/8bce4aa18923421a66d54f15960fe44b25f22a13/checks/multipliers.py
This program emits Lean terms. Correctness is checked by the Lean kernel.
"""
import argparse
import ast
import hashlib
from pathlib import Path

SOURCE_SHA256 = "4d0eb437ef65f12e4bf63f48f61b622118cad43d8222943cdb9c8a33a30a5504"
FEES = (2350, 3150, 3902, 3646, 2894, 2094)
DENOM = 4965


def load_rows(path, rank):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SOURCE_SHA256:
        raise ValueError("unexpected source digest")
    triple = '"' * 3
    payload = raw.decode("utf-8").split("'six': " + triple, 1)[1].split(triple, 1)[0]
    records = [list(map(int, row.split())) for row in payload.strip().splitlines()]
    count, vertices = records[0]
    if len(records) != 1 + count + vertices:
        raise ValueError("incorrect projection table size")
    points = {}
    for a, c, k, *q in records[1 + count:]:
        if k != rank:
            continue
        if len(q) != 73 or (a, c) in points or q[27] <= 0:
            raise ValueError("bad vertex")
        points[a, c] = [-DENOM * x for x in q] + [-FEES[k - 1] * q[27]]
    return sorted(points.items())


def parse_entries(path):
    tables = []
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.startswith("noncomputable def entries_s"):
            literal = line.split(":= ", 1)[1].replace("S.m ", "-").replace("S.p ", "")
            tables.append(ast.literal_eval(literal))
    if list(map(len, tables)) != [48, 66, 56, 56, 105]:
        raise ValueError("need five sections of projection entries")
    return tables


def signed(x):
    return ("S.m " if x < 0 else "S.p ") + str(abs(x))


def bracket(items):
    return "[" + ",".join(items) + "]"


def expand(entry_table, r):
    def coefficient(pair):
        power, terms = pair
        total = sum(r[k] * value for k, value in terms)
        return f"({power},{signed(total)})"

    def powers(row):
        return bracket(f"({x},{bracket(coefficient(p) for p in cols)})" for x, cols in row)
    return bracket(powers(row) for row in entry_table)


def render(entries, rank, points):
    prefix = f"PrefixesSixK{rank}"
    result = [
        "import BernsteinCoreExt", f"import {prefix}Entries", "set_option maxRecDepth 65536", "",
        f"namespace Qutrit.{prefix}", "open Qutrit.BernsteinCore", ""
    ]
    for (a, c), r in points:
        pos = f"{a}_{c}"
        data = bracket(signed(x) for x in r)
        result.extend([
            f"noncomputable def r_{pos} : List S := {data}",
            f"theorem hr_{pos} : isValidCornerSix {FEES[rank - 1]} r_{pos} = true := Eq.refl _",
        ])
        for section, rows in enumerate(entries):
            label = f"c_{pos}_s{section}"
            result.extend([
                f"noncomputable def {label} : CornerEval := {expand(rows, r)}",
                f"theorem h{label} : evalCorner r_{pos} entries_s{section} = {label} := Eq.refl _",
            ])
        result.append("")
    result.extend([f"end Qutrit.{prefix}", ""])
    return "\n".join(result).encode()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("entries", type=Path)
    p.add_argument("rank", type=int, choices=(2, 3, 6))
    p.add_argument("part", type=int, choices=(0, 1))
    p.add_argument("output", type=Path)
    a = p.parse_args()
    items = load_rows(a.source, a.rank)
    split = (len(items) + 1) // 2
    selected = items[:split] if a.part == 0 else items[split:]
    data = render(parse_entries(a.entries), a.rank, selected)
    with a.output.open("xb") as stream:
        stream.write(data)


if __name__ == "__main__":
    main()
