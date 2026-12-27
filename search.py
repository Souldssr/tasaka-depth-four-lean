"""Find integer witnesses for FourCheck.lean. Python is outside the trust base.

The search uses rounded logarithms. Only the integer output is consumed
by Lean. Re-run with python -B search.py from this directory.
"""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
from pathlib import Path
import math
import numpy as np

N = 60
ANGLE = math.pi / N
B = 127 / 128
C = 10**7
L = 65536
P = 2**40
indices = np.arange(N)
signed = (indices + N//2) % N - N//2
gap = abs(signed)
# Enclose 1 + cos dπ/60. The enclosures are themselves checked in Lean.
cosines = np.rint((1+np.cos(ANGLE*np.arange(N+1)))*C).astype(np.int64)
cmin = np.maximum(0,cosines-10)
cmax = np.minimum(2*C,cosines+10)
smin = np.maximum(0,4*C-2*cmax[np.maximum(0,gap-1)])
smax = np.minimum(C,4*C-2*cmin[gap+1])
radial = np.floor(np.log(smax/C)/math.log(B)).astype(np.int64)
distance = abs(((2*indices[None,:]-signed[:,None])%(2*N))-N)
near = distance <= 2
tail = (gap >= 18) & (gap <= 20)

def kernel(r,c):
    return (1-r*r)/np.maximum(1e-15,1+r*r-2*r*c)

def kernels():
    """Return integer lower and upper bounds for the kernel divided by N."""
    lo = smin[:,None]/C
    hi = smax[:,None]/C
    u = cmin[np.minimum(N,distance+2)]/C-1
    v = cmax[np.maximum(0,distance-2)]/C-1
    lower = np.minimum(kernel(lo,u),kernel(hi,u))
    optimum = v/(1+np.sqrt(1-v*v))
    upper = kernel(np.clip(optimum,lo,hi),v)
    upper[near | ~tail[:,None]] = 0
    lower[gap>20,:] = 0
    return (np.floor(lower*L/N*.9999).astype(np.int64),
            np.ceil(upper*L/N/.9999).astype(np.int64))

low, high = kernels()

# All arrays below have axes (j,k,l), after translating i to 0.
b,c,d = np.indices((N,N,N))
zero = np.zeros_like(b)
def at(x,i,j,k,l):
    return x[(j-i)%N,(k-i)%N,(l-i)%N]

def swap(x):
    return at(x,b,zero,c,d)

def flip(x):
    return x.transpose(0,2,1)

def middle(x):
    return x.swapaxes(0,1)

def opposite(x):
    return at(x,c,d,zero,b)

def loghit(logs):
    # Replace slot 2 by the short difference with slot 1.
    a = logs.reshape(N,-1)
    out = low @ a
    for j in indices[tail]:
        m = np.min(a[near[j]],axis=0)
        out[j] = L*m + low[j] @ np.maximum(0,a-m) - high[j] @ np.maximum(0,m-a)
    return (radial[:,None]+np.maximum(0,out)//L).reshape(logs.shape)

def local_mask():
    ans = np.zeros((N,N,N),dtype=bool)
    for off in (0,1):
        x = (np.stack((zero,b,c,d))+off)%N
        ok = (x%20 <= 1).all(axis=0)
        for j in range(3):
            ok &= (x//20 == j).any(axis=0)
        ans |= ok
    return ans

local = local_mask()
safe = gap < 20
matching = safe[c] & safe[(d-b)%N]
equilateral = ((b==20)&(c==40)) | ((b==40)&(c==20))
# Integer power table with one unit of rounding upwards.
powers = np.array([P * 127**a // 128**a for a in range(4096)],dtype=np.int64)
upper = powers+1
inf = 32*P

def checks(A):
    W = upper[A]
    div = middle(W) + W.transpose(2,1,0)
    H = upper[loghit(A)]
    S = H + swap(H)
    G = middle(A)
    R = upper[loghit(G)] + swap(upper[loghit(swap(G))])
    D = middle(R + opposite(R)) + 4*upper[radial[c] + radial[(d-b)%N]]
    # If one of the three edges is short, expand that edge. Each of
    # the other two is estimated by this expansion and an outside edge.
    T = np.maximum(S,np.maximum(middle(S)+W.transpose(2,1,0),
                                  swap(middle(S))+swap(W.transpose(2,1,0))))
    T = np.where(equilateral,T,inf)
    D = np.where(matching,D,inf)
    return [div, swap(div), np.where(local,(3*P+4)//5,inf),
            np.where(safe[:,None,None],S,inf), D, flip(D), T, flip(T)]

def search():
    A = np.zeros((N,N,N),dtype=np.int64)
    for j in range(40):
        options = checks(A)
        best = np.minimum.reduce(options)
        ratio = np.max(best/powers[A+1])
        miss = np.count_nonzero(best > powers[A+1])
        print(f"{j:2d}  failed={miss:6d}  ratio={ratio:.7f}  max index={A.max()}")
        if miss == 0:
            # Prefer a cheap rule over a sharp one when both work.
            m = np.argmax(np.array(options) <= powers[A+1],axis=0)
            return A,m
        next_a = np.floor(np.log(best/(P*.985))/math.log(B)).astype(np.int64)
        A = np.maximum(A,np.minimum(1174,next_a))
    print(np.argwhere(best > powers[A+1])[:20])
    raise ValueError("no strict envelope")


def pack(values,width):
    acc = 0
    for j,v in enumerate(values):
        assert 0 <= v < 2**width
        acc |= int(v) << (width*j)
    return acc

def selector(name, entries):
    def rec(lo,hi,indent):
        if hi-lo == 1:
            return f"0x{entries[lo]:x}"
        mid = (lo+hi)//2
        gap = "\n"+" "*indent
        return (f"if i < {mid} then"+gap+"  "+rec(lo,mid,indent+2)
                +gap+"else"+gap+"  "+rec(mid,hi,indent+2))
    return f"def {name} (i : Nat) : Nat :=\n  {rec(0,len(entries),2)}\n\n"

def emit(A,rules):
    assert np.array_equal(A,swap(A)) and np.array_equal(A,flip(A))
    # A certificate pointer may only point to a direct proof, never to
    # another pointer. This is checked by the Lean boolean verifier.
    key = np.arange(N**3).reshape((N,N,N))
    small = np.minimum.reduce((key,swap(key),flip(key),flip(swap(key))))
    for rule,dest in enumerate([flip(key),swap(key),flip(swap(key))],8):
        rules[(dest==small)&(key!=small)] = rule
    print("with pointers",np.bincount(rules.ravel()))
    assert A.max() < 4096
    words = (A + 4096*rules).reshape((-1,10*N))
    txt = """import Std

/- Integer witnesses only. Generated by search.py and checked in Lean.
   No definitions in this file are taken on trust as bounds. -/
namespace TasakaFour.Finite

"""
    txt += selector("cosGuess",[int(x) for x in cosines])
    txt += selector("radiusExponent",[int(x) for x in radial])
    txt += selector("lowerRow",[pack(row,16) for row in low])
    txt += selector("upperRow",[pack(row,16) for row in high])
    txt += selector("tableWord",[pack(row,16) for row in words])
    txt += "end TasakaFour.Finite\n"
    Path("FourData.lean").write_text(txt,encoding="utf-8",newline="\n")

if __name__ == "__main__":
    A,m = search()
    print("rules",np.bincount(m.ravel()))
    print("symmetry", np.max(abs(A-swap(A))),np.max(abs(A-flip(A))))

    emit(A,m)
