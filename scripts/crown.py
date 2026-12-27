"""Recompute the crown certificates using only the Python standard library.

Run from the project root with python -B scripts/crown.py. With --search K P,
print a trial set of points and packed inverses for angular degree 2*K at
a prime P < 32. Use --fixed K P for a single degree and prime P < 128.
Search failure is inconclusive. The proof uses only Lean's
integer evaluator, not this script or its search.
"""
from argparse import ArgumentParser
from pathlib import Path
import re


def modes(k):
    return [(i, k - 3*l - i, l) for l in range(k//3 + 1)
            for i in range(k - 3*l + 1)]


def terms(b, c, d):
    """All 48 terms before cancellations, following Probe.test literally."""
    blocks = [(1, b, 0, 0, c), (1, c, 0, 0, b),
              (-1, b, 0, b, c), (1, c, 0, b, c),
              (1, b, c, 0, b), (-1, b, c, 0, c)]
    for sign, i, j, shift, x0 in blocks:
        for t, mul in [(i-j, i+j), (i+j, i-j)]:
            for delta in [-shift, shift]:
                for y0 in [d, -d]:
                    x, y = x0 + delta, y0 + delta
                    T, U, V = t*t, x*x - x*y + y*y, (x*y*(x-y))**2
                    F = (x*y*(x-y)*(x+y)*(2*x-y)*(x-2*y)
                         * t*(T-x*x)*(T-y*y)*(T-(x-y)**2))
                    if F * mul:
                        yield sign*mul*F, T, U, V


def rows(point, k, p, *, fixed=False):
    """One matrix row per exponent representative, or just exponent zero."""
    cols = modes(k)
    result = [[0]*len(cols) for _ in range(1 if fixed else p)]
    for w, T, U, V in terms(*point):
        v = [pow(T, i, p)*pow(U, j, p)*pow(V, l, p) % p for i, j, l in cols]
        for row in result:
            for j, x in enumerate(v):
                row[j] = (row[j] + w*x) % p
            w = w*(T+2*U) % p
    return result


def reduce_rows(matrix, p):
    a = [row.copy() for row in matrix]
    n = 0
    for j in range(len(a[0])):
        i = next((i for i in range(n, len(a)) if a[i][j] % p), None)
        if i is None:
            continue
        a[n], a[i] = a[i], a[n]
        inv = pow(a[n][j], -1, p)
        a[n] = [x*inv % p for x in a[n]]
        for i in range(len(a)):
            if i != n:
                a[i] = [(x - a[i][j]*y) % p for x, y in zip(a[i], a[n])]
        n += 1
        if n == len(a):
            break
    return n, a


def witnesses(points, k, p, *, fixed=False):
    matrices = list(zip(*(rows(pt, k, p, fixed=fixed) for pt in points)))
    n = len(modes(k))
    identity = [[int(i == j) for j in range(n)] for i in range(n)]
    for m, mat in enumerate(matrices):
        _, aug = reduce_rows([row + unit for row, unit in zip(mat, identity)], p)
        if [row[:n] for row in aug] != identity:
            raise ValueError(f"singular matrix at k={k}, m={m}")
        inverse = [row[n:] for row in aug]
        if p < 32:
            yield sum(value << (5*(i*n+j)) for i, row in enumerate(inverse)
                      for j, value in enumerate(row))
        else:
            yield [sum(v << (7*j) for j, v in enumerate(row)) for row in inverse]


def search(k, p, *, fixed=False):
    bound = 128 if fixed else 32
    if k < 0 or not 2 <= p < bound or any(p % i == 0 for i in range(2, p)):
        raise ValueError(f"expected K >= 0 and a prime P < {bound}")
    selected = []
    matrices = [[] for _ in range(1 if fixed else p)]
    for d in range(2, (p+1)//2):
        for b in range(1, d):
            for c in range(b+1, d+1):
                pt = b, c, d
                values = rows(pt, k, p, fixed=fixed)
                if all(reduce_rows(mat+[v], p)[0] == len(mat)+1
                       for mat, v in zip(matrices, values)):
                    selected.append(pt)
                    for mat, v in zip(matrices, values):
                        mat.append(v)
                    if len(selected) == len(modes(k)):
                        return selected
    raise ValueError(f"greedy search stopped at {len(selected)} independent rows")


def check():
    root = Path(__file__).resolve().parents[1] / "Research"
    sources = (["FourCrownSmall"]*5 + ["FourCrownNine"] + ["FourCrownMiddle"]*4
               + ["FourCrownTen", "FourCrownTwentyTwo"]
               + ["FourJoint" + s for s in (
                   "TwentyFour", "TwentySix", "TwentyEight", "Thirty", "ThirtyTwo",
                   "ThirtyFour", "ThirtySix", "ThirtyEight", "Forty",
                   "FortyTwo", "FortyFour", "FortySix", "FortyEight")])
    total = 0
    for k, name in enumerate(sources):
        path = root / f"{name}.lean"
        content = path.read_text(encoding="utf-8").split(f"namespace D{k}\n")[1]
        header, rest = content.split("theorem certificate", 1)
        match = re.search(r": (Fixed\.check|Joint\.verify|check) (\d+) (\d+) modes", rest)
        kind, p, n = match[1], int(match[2]), int(match[3])
        triples = [tuple(map(int, row)) for row in re.findall(
            r"⟨(\d+),(\d+),(\d+)⟩", header)]
        if len(triples) != 2*n or triples[:n] != modes(k):
            raise ValueError(f"incomplete list in {path.name}, k={k}")
        actual = list(witnesses(triples[n:], k, p, fixed=kind != "check"))
        if kind == "Fixed.check":
            expected = [int(re.search(r"def inverse : ℕ :=\s+(\d+)", header)[1])]
        else:
            values = list(map(int, re.findall(r"=> (\d+)$", header, re.M)))
            expected = [values] if kind == "Joint.verify" else values
        if actual != expected:
            raise ValueError(f"certificate mismatch in {path.name}, k={k}")
        total += len(actual)
        print(f"k={k} degree={2*k} size={n} prime={p} matrices={len(actual)}")
    print(f"Checked {total} matrices in {len(sources)} degrees")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--search", type=int, nargs=2, metavar=("K", "P"))
    options.add_argument("--fixed", type=int, nargs=2, metavar=("K", "P"))
    args = parser.parse_args()
    if args.search is None and args.fixed is None:
        check()
    else:
        k, p = args.fixed or args.search
        fixed = args.fixed is not None
        pts = search(k, p, fixed=fixed)
        print("modes", modes(k))
        print("points", pts)
        for m, value in enumerate(witnesses(pts, k, p, fixed=fixed)):
            print(m, value)
