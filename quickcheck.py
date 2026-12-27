"""Independent arithmetic checks for the proof, using only Python 3.10+.

Read the packed integers in FourData.lean. Check cosines using a separate
rational series calculation, the kernel bounds on continuous intervals,
and every rule of the contraction. Also expand the weight 18 example.
The Lean proof does not use this script or its output.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial
from pathlib import Path
import re

L, T, U = 65536, 10**7, 2**40
N = 60


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def decode():
    # Read and validate the decision tree, rather than trusting its leaf order.
    raw = (Path(__file__).resolve().parent / "FourData.lean").read_text(encoding="utf-8")
    parts = re.split(r"^def (\w+) \(i : Nat\) : Nat :=\s*", raw, flags=re.M)
    expected = dict(cosGuess=61, radiusExponent=60, lowerRow=60, upperRow=60, tableWord=360)
    result = {}
    for name, body in zip(parts[1::2], parts[2::2]):
        it = iter(body.split("end TasakaFour.Finite")[0].split())

        def read(low, high):
            v = next(it)
            if v == "if":
                require(next(it) == "i" and next(it) == "<", name)
                k = int(next(it))
                require(low < k < high and next(it) == "then", (low, k, high))
                a = read(low, k)
                require(next(it) == "else", name)
                return a + read(k, high)
            require(high == low+1 and v.startswith("0x"), (name, low, high))
            return [int(v, 16)]

        result[name] = read(0, expected[name])
        require(next(it, None) is None, name)
    require(set(result) == set(expected), "table names")
    return result


def unpack(data, width):
    out = []
    for n in data:
        require(n >> (16*width) == 0, "packed row is too wide")
        out.extend((n >> (16*j)) & 65535 for j in range(width))
    return out


def arc_dist(j, m):
    return abs((2*m - ((j+30) % 60 - 30)) % 120 - 60)


def dist(j):
    return min(j, N-j)


def trig_check(cosines):
    # Machin's formula and alternating series, independent of Lean's doubling scheme.
    def atan_inv(d):
        lo = sum(Q((-1)**k, (2*k+1)*d**(2*k+1)) for k in range(24))
        return lo, lo + Q(1, 49*d**49)
    a, b = atan_inv(5)
    c, d = atan_inv(239)
    low, high = 16*a-4*d, 16*b-4*c
    for k, approx in enumerate(cosines):
        x, dx = low*k/60, (high-low)*k/60
        # The cosine is 1-Lipschitz. Terms of its series decrease from term 1 on.
        lower = sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(16))
        upper = lower + x**32/factorial(32)
        require(approx-10 <= (1+lower-dx)*T and (1+upper+dx)*T <= approx+10, ("cos", k))
    print("Cosine enclosures: 61 rational series checks.")


def quadratic_bounds(cosines, radius, lower, upper):
    c0 = [max(0,c-10) for c in cosines]
    c1 = [min(2*T,c+10) for c in cosines]
    count = 0
    for j in range(N):
        k = dist(j)
        if k > 20:
            continue
        x0, x1 = 4*T-2*c1[max(0,k-1)], min(T,4*T-2*c0[k+1])
        require(0 <= x0 <= x1 and x0 < T, ("radius interval",j))
        require(x1*128**radius[j] <= T*127**radius[j], ("radial exponent",j))
        for m in range(N):
            dd = arc_dist(j,m)
            def q(p,c,x):
                return (p+L)*x*x + 2*p*(T-c)*x + (p-L)*T*T
            p, c = N*lower[N*j+m], c0[min(60,dd+2)]
            require(max(q(p,c,x0), q(p,c,x1)) <= 0, ("lower",j,m))
            if k >= 18 and dd > 2:
                p, c = N*upper[N*j+m], c1[dd-2]
                x = max(x0,min(x1,Q(p*(c-T),p+L)))
                require(q(p,c,x) >= 0, ("upper",j,m))
            count += 1
    print(f"Poisson kernel bounds: {count} angular interval pairs.")


@cache
def down(a):
    return U*127**a // 128**a


def check_table(data):
    rad = data["radiusExponent"]
    low, high = (unpack(data[key],N) for key in ("lowerRow", "upperRow"))
    trig_check(data["cosGuess"])
    quadratic_bounds(data["cosGuess"],rad,low,high)
    entries = unpack(data["tableWord"],600)
    rules, ht = [x//4096 for x in entries], [x%4096 for x in entries]
    nearby = [[m for m in range(N) if arc_dist(j,m) <= 2] for j in range(N)]

    def idx(a,b,c,d):
        return (((b-a)%N)*N + (c-a)%N)*N + (d-a)%N

    def bound(a,b,c,d):
        return down(ht[idx(a,b,c,d)])+1

    def chord(args, kept, replaced):
        base = args[kept]
        j = (args[replaced]-base)%N
        require(dist(j) <= 20, ("long chord",args,kept,replaced))
        edge = list(args)
        v = []
        for m in range(N):
            edge[replaced] = (base+m)%N
            v.append(ht[idx(*edge)])
        center = min(v[m] for m in nearby[j]) if dist(j)>=18 else 0
        gain = L*center
        for m,value in enumerate(v):
            weight = low if value >= center else high
            gain += weight[N*j+m]*(value-center)
        return down(rad[j] + max(0,gain)//L)+1

    def pair(a,b,c,d):
        return chord((a,b,c,d),0,1) + chord((b,a,c,d),0,1)

    def across(edge):
        return chord(edge,0,2) + chord(edge,2,0)

    def cost(r,a,b,c,d):
        if r == 0:
            return bound(a,c,b,d)+bound(a,d,c,b)
        if r == 1:
            return bound(b,c,a,d)+bound(b,d,c,a)
        if r == 2:
            for t in range(N):
                offsets = [(i-t)%N for i in (a,b,c,d)]
                if all(x%20<=1 for x in offsets) and {x//20 for x in offsets} == {0,1,2}:
                    return (3*U+4)//5
            raise ValueError(("cluster",a,b,c,d))
        if r == 3:
            require(dist((b-a)%N) < 20, "unsafe single")
            return pair(a,b,c,d)
        if r in (5,7):
            c,d = d,c
        if r in (4,5):
            j,k = (c-a)%N,(d-b)%N
            require(max(dist(j),dist(k)) < 20, "unsafe double")
            return across((a,b,c,d))+across((b,a,d,c))+4*(down(rad[j]+rad[k])+1)
        require(r in (6,7) and {a,b,c} == {0,20,40}, "triangle")
        return max(pair(a,b,c,d),pair(a,c,b,d)+bound(a,d,c,b),
                   pair(b,c,a,d)+bound(b,d,c,a))

    direct, tightest = 0, U
    for i, (r,h) in enumerate(zip(rules,ht)):
        b, cd = divmod(i,N*N)
        c, d = divmod(cd,N)
        if r >= 8:
            require(r <= 10, ("rule number",r))
            other = [(0,b,d,c),(b,0,c,d),(b,0,d,c)][r-8]
            k = idx(*other)
            require(rules[k] < 8 and ht[k] >= h, ("invalid reference",b,c,d))
        else:
            gap = down(h+1)-cost(r,0,b,c,d)
            require(gap >= 0, ("failed contraction",b,c,d,r,gap))
            direct += 1
            tightest = min(tightest,gap)
    print(f"All {len(entries)} relative cells: {direct} direct, {len(entries)-direct} by one permutation.")
    print("Rule counts 0 to 10:", [rules.count(r) for r in range(11)])
    print("Largest height", max(ht), "smallest slack in integer units", tightest)


def example():
    # Keys here are the actual exponents of x,y,z,w.
    p = {(8-2*i,2+2*i,2,2): (-1)**i*comb(3,i) for i in range(4)}
    period = Counter(p)
    for (a,b,c,d),value in p.items():
        for s in range(a+1):
            part = value*comb(a,s)*(-1)**s
            period[s,a-s+b,c,d] -= part
            period[s+b,a-s,c,d] += part
    require(not any(period.values()), "period identity")

    def apply(row, subtract_identity):
        poly = Counter() if subtract_identity else Counter(row)
        for (a,*tail),value in row.items():
            for i in range(3):
                for s in range(a+1):
                    positive = tail[:i]+[tail[i]+s,a-s]+tail[i+1:]
                    negative = tail[:i]+[s,tail[i]+a-s]+tail[i+1:]
                    poly[tuple(positive)] += value*comb(a,s)*(-1)**s
                    poly[tuple(negative)] -= value*comb(a,s)*(-1)**(a-s)
        return {u:v for u,v in poly.items() if v and all(x>0 and x%2==0 for x in u)}

    image = apply(p, True)
    require(image[(8,2,2,2)] == -1 and not apply(image,False), "Ihara image")
    print("Weight 18: period identity, image at (9,3,3,3) = -1, image times E = 0.")


if __name__ == "__main__":
    example()
    check_table(decode())
