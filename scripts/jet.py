"""Recompute the Jet matrices directly over Z[d] and Q[r].

Run with python-flint. This script only reads the repository. Lean checks
the same data separately by packed integer evaluation and finite differences.
"""

import re
from functools import lru_cache
from math import gcd, lcm
from pathlib import Path

from flint import fmpq_poly as Q, fmpz_poly as Z

ROOT = Path(__file__).resolve().parents[1] / "Research"
SCALE = 1135134000
ROWS = [(m, z) for m in range(1, 8) for z in range(2, 2 + (m + 1) // 2)]
PICK = [(m-j, j) for m in range(8) for j in range(min(1, m) + 1)] + [(0, 2)]
ORDER = [0, 2, 4, 15, 1, 3, *range(5, 15)]


@lru_cache(None)
def forms(z):
    """Expand the six groups of eight terms, leaving d as an indeterminate."""
    d = Z([0, 1])
    blocks = ((1, 1, 0, 0, z), (1, z, 0, 0, 1),
              (-1, 1, 0, 1, z), (1, z, 0, 1, z),
              (1, 1, z, 0, 1), (-1, 1, z, 0, z))
    result = []
    for sign, i, j, p, x0 in blocks:
        for t, mult in ((i-j, i+j), (i+j, i-j)):
            for shift in (-p, p):
                for arg in (d, -d):
                    x, y = x0 + shift, arg + shift
                    T, U, V = t*t, x*x-x*y+y*y, (x*y*(x-y))**2
                    shell = (x*y*(x-y)*(x+y)*(2*x-y)*(x-2*y)
                             * t*(T-x*x)*(T-y*y)*(T-(x-y)**2))
                    result.append((sign*mult*shell, T, U, V))
    return result


@lru_cache(None)
def probe(z, r, i, j):
    u = r+9-i-3*j
    assert u >= 0
    return sum((f*T**i*U**u*V**j for f, T, U, V in forms(z) if f), Z())


def response(m, z, i, j):
    """Newton interpolation at r = 0,...,15. No rank test by degree."""
    values = [SCALE*probe(z, r, i, j)[2*(r+9-m)+8] for r in range(16)]
    poly, basis = Q(), Q([1])
    for s in range(16):
        poly += basis*values[0]
        basis = basis*Q([-s, 1])/(s+1)
        values = [b-a for a, b in zip(values, values[1:])]
    assert poly.denom() == 1
    assert poly.degree() <= max(-1, 2*(m-i-j)+1)
    return poly


def primitive(row):
    common = Q()
    for p in row:
        if p:
            common = p.gcd(common)
    row = [p/common for p in row]
    den = lcm(*(int(p.denom()) for p in row))
    row = [p*den for p in row]
    content = gcd(*(int(x) for p in row for x in p.coeffs()))
    return [p/content for p in row]


def dot(a, b):
    return sum((x*y for x, y in zip(a, b) if x and y), Q())


def triangular(table):
    columns = list(zip(*table))
    rows = [[Q([int(i == j)]) for j in range(16)] for i in range(16)]
    combinations = {}
    for i in reversed(ORDER):
        index = next(j for j, row in enumerate(rows) if dot(row, columns[i]))
        a = rows.pop(index)
        pivot = dot(a, columns[i])
        if pivot[0] < 0:
            a, pivot = [-p for p in a], -pivot
        assert pivot[0] > 0 and all(c >= 0 for c in pivot.coeffs())
        assert all(not dot(a, columns[j]) for j in combinations)
        combinations[i] = a
        for j, row in enumerate(rows):
            mult = dot(row, columns[i])
            if mult:
                rows[j] = primitive([pivot*x-mult*y for x, y in zip(row, a)])
    return combinations


def compare(source, name, row):
    section = source.split("def " + name + " :", 1)[1].split("| _ => []", 1)[0]
    stored = {int(i): [int(x) for x in cs.split(",")]
              for i, cs in re.findall(r"\| (\d+) => \[([^\]]+)\]", section)}
    assert set(stored) <= set(range(16)), name
    for i, poly in enumerate(row):
        assert poly.denom() == 1
        assert stored.get(i, []) == [int(x) for x in poly.coeffs()], (name, i)


def main():
    files = [f"FourJet{kind}{suffix}.lean" for kind in ("Rows", "Pivot") for suffix in "ABCD"]
    files.append("FourJetFreeColumn.lean")
    source = "\n".join((ROOT / name).read_text(encoding="utf-8-sig") for name in files)
    table = [[response(m, z, i, j) for i, j in PICK] for m, z in ROWS]
    for l, row in enumerate(table):
        compare(source, f"row{l}", row)
    combinations = triangular(table)
    for i, row in combinations.items():
        compare(source, f"comb{i}", row)
    spare = [response(m, z, 1, 2) for m, z in ROWS]
    compare(source, "spare", spare)
    factor = dot(combinations[0], spare)
    assert factor[0] > 0 and all(c >= 0 for c in factor.coeffs())
    print("Verified 16 rows, 16 pivot combinations and the extra column.")
    print("Degree of the coefficient of A[1,2] in the first equation:", factor.degree())


if __name__ == "__main__":
    main()
