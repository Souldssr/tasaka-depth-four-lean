"""Regenerate the example certificates with Python 3.10+, NumPy and python-flint.

Run in the project root with an output directory argument.
Lean checks each witness with FourLieCertificate.lean or FourTrimCertificate.lean.
"""
from math import comb
from pathlib import Path
import sys
import numpy as np

def tuples(n):
    return [(a,b,c,n-a-b-c) for a in range(n+1) for b in range(n-a+1)
            for c in range(n-a-b+1)]

def count(n):
    return sum(max(n-2*b-3*c-2,0) for b in range(n+1) for c in range(n+1))


from flint import nmod_mat

def expected(n):
    period = lambda k: sum((k-3-3*c)%2==0 for c in range(k//3))
    sq = sum(period(i)*period(n-i) for i in range(n+1))
    pal = 0 if n%2 else n//2+1
    diag = 0 if n%2 else period(n//2)
    return (comb(n+3,3)-pal)//4 - count(n) + (sq+diag)//2

def brackets(basis):
    # The eight terms in valueD, before cancellations.
    at={row:i for i,row in enumerate(basis)}
    ids=[i for i,(a,b,c,d) in enumerate(basis) if a<b and a<=min(c,d)]
    perm=[]
    for i in ids:
        a,b,c,d=basis[i]
        perm.append([at[t] for t in [(a,b,c,d),(c,b,a,d),(d,b,a,c),(d,c,a,b),
                                     (b,a,c,d),(c,a,b,d),(d,a,b,c),(d,c,b,a)]])
    return ids,np.asarray(perm).T

def product(basis, cols, prime, perm):
    # Act on the selected columns by Z, Y, X and D.
    at={row:i for i,row in enumerate(basis)}
    F=np.zeros((len(basis),len(cols)),dtype=np.int32)
    F[cols,range(len(cols))]=1
    for pos in range(3):
        G=F.copy()
        for i,row in enumerate(basis):
            a=row[pos]
            for j in range(pos+1,4):
                s=a+row[j]
                for x in range(s+1):
                    y=s-x
                    beta=(comb(2*a+2,2*y+2)-comb(2*a+2,2*x+2))%prime
                    if beta:
                        src=at[row[:pos]+row[pos+1:j]+(x,y)+row[j+1:]]
                        G[i] += beta*F[src]
        F = G%prime
    A=F[perm[0]]
    for i in range(1,8):
        if i<4:
            A+=F[perm[i]]
        else:
            A-=F[perm[i]]
    return A%prime

def pivots(A,prime):
    R,k=nmod_mat(A.tolist(),prime).rref()
    ans=[]
    j=0
    for i in range(k):
        while R[i,j]==0:
            j+=1
        ans.append(j)
        j+=1
    return ans

def witness(n,prime):
    basis=tuples(n)
    ids,perm=brackets(basis)
    r=expected(n)
    if not r:
        return [], np.zeros((len(basis),0),dtype=np.int32)
    order=sorted(range(len(basis)),key=lambda k:basis[k],reverse=True)
    for width in dict.fromkeys([min(len(basis),r*2+4*n),len(basis)]):
        cols=order[:width]
        A=product(basis,cols,prime,perm)
        piv=pivots(A,prime)
        if len(piv)==r:
            break
    else:
        return None
    rows=pivots(A[:,piv].T,prime)
    M=nmod_mat(A[rows][:,piv].tolist(),prime)
    V=M.inv()
    assert M*V==nmod_mat(np.eye(r,dtype=int).tolist(),prime)
    U=np.zeros((len(basis),r),dtype=np.int32)
    U[[cols[k] for k in piv]]=np.array(V.tolist(),dtype=np.int32)
    return [ids[i] for i in rows],U

def switch(name, cases, margin=0):
    assert cases
    if len(cases)==1:
        return cases[0][1].replace("\n","\n"+" "*(2*margin))
    cases = [pair for idx,pair in enumerate(cases) if idx==0 or pair[1]!=cases[idx-1][1]]
    if len(cases)==1:
        return cases[0][1].replace("\n","\n"+" "*(2*margin))
    i=len(cases)//2
    b=cases[i][0]
    a1=switch(name,cases[:i],margin+1)
    a2=switch(name,cases[i:],margin+1)
    return (f"if {name} < {b} then\n" + " "*(2*margin+4)+a1+
            "\n" + " "*(2*margin+2)+"else\n"+" "*(2*margin+4)+a2)

def tree(data, label=0):
    if label==3:
        assert len(data)==1
        return data[0][1]
    block={}
    for row,value in data:
        block.setdefault(row[label],[]).append((row,value))
    return switch("abc"[label],[(k,tree(v,label+1)) for k,v in block.items()])

def make(n):
    basis = tuples(n)
    for prime in [31,43,61,97,127,251,509,1021]:
        if prime < 2*n+5:
            continue
        cert=witness(n,prime)
        if cert is not None:
            break
    else:
        raise ValueError("No suitable modulus")
    rows,inv=cert
    r=len(rows)
    m=(1<<prime.bit_length())-1
    bound=4*prime*m
    for k in [1,2,3]:
        bound*=1+k*(n+1)*prime
    q=(1<<(bound//prime).bit_length())-1
    bound=max(bound,1+prime*q,m)
    w=max(2*prime.bit_length(),bound.bit_length())
    b=prime.bit_length()
    def pack(row):
        x=0
        for elt in reversed(row):
            x=(x<<b)+int(elt)
        return hex(x)
    data=[(t,pack(v)) for t,v in zip(basis,inv)]
    selected=[(k,"⟨"+",".join(map(str,basis[i]))+",rfl⟩") for k,i in enumerate(rows)]
    loc=f"N{2*n+12:03}"
    body=switch("i",selected) if selected else "⟨0,0,0,0,rfl⟩"
    table=tree(data)
    idx = "_" if r < 2 else ""
    args=" ".join(("_" if x+" < " not in table else "")+x for x in "abc")
    low = min((row[0] for row,v in zip(basis,inv) if v.any()), default=0)
    return f"""/-! Kernel-checked witness for weight {2*n+12}. -/
namespace TasakaFour.Packed.{loc}
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def pick ({idx}i : ℕ) : Quad {n} :=
  {body}

def dense ({args} : ℕ) : ℕ :=
  {table}

{proof(n,prime,w,m,q,r,low)}"""


def blocks(n):
    weight = 2*n+12
    if weight < 96:
        return 1
    if weight < 104:
        return 3
    return 4


def proof(n,prime,w,m,q,r,low):
    loc = f"N{2*n+12:03}"
    total = blocks(n)
    width = (r+total-1)//total
    b = prime.bit_length()
    # Store b-bit digits. Spread them into w-bit lanes for multiplication.
    bodyseq=[]
    for j in reversed(range(max(0,width-1).bit_length())):
        block=1<<j
        ww=w*block
        mask=((1<<(b*block))-1)*(((1<<(ww*((width+block-1)//block)))-1)//((1<<ww)-1))
        bodyseq.append(f"  let x := (x ||| (x <<< {(w-b)*block})) &&& {hex(mask)}")
    expand="\n".join(bodyseq)
    pre = f"""def expand (x : ℕ) : ℕ :=
{expand}
  x

"""
    if total == 1:
        return pre + f"""def data (a b c : ℕ) := expand (dense a b c)

theorem valid : verifyLie {prime} {w} {m} {q} {r} pick data = true := by decide +kernel

theorem iso : TasakaSpec.IsomorphismAt {2*n+12} :=
  certifiedLie {prime} {w} {m} {q} {r} pick data valid

#print axioms TasakaFour.Packed.{loc}.iso
end TasakaFour.Packed.{loc}
"""

    checks = []
    covers = []
    for offset in range(0,r,width):
        length = min(width,r-offset)
        args = f"{low} {prime} {w} {m} {q} {r} {offset} {length} pick (piece {offset})"
        checks.append(f"theorem part{offset} : Trim.validBlock {args} = true := by decide +kernel")
        covers.append(f"(Trim.checked {args} part{offset})")
    cover = covers.pop()
    for item in reversed(covers):
        cover = f"(Block.adjacent {item}\n    {cover})"
    tests = "\n\n".join(checks)
    return pre + f"""def piece (s a b c : ℕ) := expand ((dense a b c >>> ({b}*s)) &&& {hex((1<<(b*width))-1)})

{tests}

theorem iso : TasakaSpec.IsomorphismAt {2*n+12} :=
  Block.certified {prime} {r} pick (by decide +kernel)
    {cover}

#print axioms TasakaFour.Packed.{loc}.iso
end TasakaFour.Packed.{loc}
"""


if __name__ == "__main__":
    if len(sys.argv)<2:
        raise SystemExit("Usage: python generate.py OUT [WEIGHT ...]")
    dest = Path(sys.argv[1])
    dest.mkdir(parents=True, exist_ok=True)
    for weight in ([int(x) for x in sys.argv[2:]] or range(28,109,2)):
        if weight < 28 or weight % 2:
            raise SystemExit("Use even weights starting at 28. The first file covers 12 through 28.")
        n = (weight-12)//2
        parts = range(9) if weight == 28 else [n]
        filename = dest/f"W{weight:03}.lean"
        dep = "FourLieCertificate" if blocks(n)==1 else "FourTrimCertificate"
        code = f"import {dep}\n\n"+"\n".join(make(i) for i in parts)
        filename.write_text(code,encoding="utf-8",newline="\n")
        print(filename,len(code),flush=True)
