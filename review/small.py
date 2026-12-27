"""Independent small-weight calculation in characteristic zero, standard library only.

Use the polynomial period identity and the insertion formula. Integer
elimination keeps track of row operations, so each dependency comes with a
preimage. No Lean code, packed table, expected rank, or finite-field test is used.
"""
from collections import Counter
from math import comb, gcd


def exponents(n):
    # Actual exponents are positive even integers adding up to n - 4.
    for a in range(2, n - 4, 2):
        for b in range(2, n - 4 - a, 2):
            for c in range(2, n - 4 - a - b, 2):
                d = n - 4 - a - b - c
                if d >= 2 and d % 2 == 0:
                    yield a, b, c, d


def period(u):
    a, b, c, d = u
    result = Counter({u: 1})
    for i in range(a + 1):
        term = (-1)**i * comb(a, i)
        result[i, a-i+b, c, d] -= term
        result[i+b, a-i, c, d] += term
    return result


def ihara(u, index):
    a, *tail = u
    row = Counter({index[u]: 1})
    for slot in range(3):
        for i in range(a + 1):
            coeff = (-1)**i * comb(a, i)
            x, y = tail[slot]+a-i, i
            for pair, sign in [([x, y], 1), ([y, x], -1)]:
                v = tuple(tail[:slot] + pair + tail[slot+1:])
                if v in index:
                    row[index[v]] += sign * coeff
    return row


def apply(v, matrix):
    out = Counter()
    for i, scale in v.items():
        for j, value in matrix[i].items():
            out[j] += scale * value
    return {j: x for j, x in out.items() if x}


def relations(rows):
    pivots, kernel = {}, []
    for i, row in enumerate(rows):
        left = {k: v for k, v in row.items() if v}
        right = {i: 1}
        while left:
            j = min(left)
            if j not in pivots:
                pivots[j] = left, right
                break
            a, b = pivots[j]
            scale, sub = a[j], left[j]
            for r, p in ((left, a), (right, b)):
                for key in r.keys() | p.keys():
                    val = scale*r.get(key, 0) - sub*p.get(key, 0)
                    if val:
                        r[key] = val
                    else:
                        r.pop(key, None)
            factor = gcd(*left.values(), *right.values())
            if factor > 1:
                for r in (left, right):
                    for k in r:
                        r[k] //= factor
        else:
            if not right or apply(right, rows):
                raise ValueError("Elimination lost a relation")
            kernel.append(right)
    return kernel


def check(n):
    basis = list(exponents(n))
    index = {u: i for i, u in enumerate(basis)}
    matrix = [ihara(u, index) for u in basis]
    space = relations([period(u) for u in basis])
    kernel = relations(matrix)
    images = []
    for v in space:
        image = Counter(apply(v, matrix))
        image.subtract(v)
        if apply(image, matrix):
            raise ValueError(f"Image outside the left kernel at weight {n}")
        images.append(image)
    if relations(images) or len(space) != len(kernel):
        raise ValueError(f"Isomorphism check failed at weight {n}")
    print(f"{n:3} {len(basis):5} {len(space):5} {len(matrix)-len(kernel):7} {len(kernel):6}")


if __name__ == "__main__":
    print("  N  rows dim W  rank E  dim K")
    for weight in [0, 10, *range(12, 29, 2), 29]:
        check(weight)
    print("Each image is in the left kernel. Independent images span it at the displayed weights.")
