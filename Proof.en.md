# Injectivity of Tasaka’s map in depth four

[Home](README.en.md) · [Detailed proof in Chinese](Proof.zh.md) · [Definitions](FourStatement.lean) · [Verification](VERIFICATION.md)

## 1. The statement and the row convention

Fix $`N\in\mathbb N`$. Let $`S`$ consist of ordered quadruples of odd integers $`m_i\ge3`$ with sum $`N`$. Use the monomials $`x^{m-1}=\prod_i x_i^{m_i-1}`$ over the rationals. Write $`W`$ for the subspace satisfying

```math
P(x,y,z,w)=P(y-x,y,z,w)-P(y-x,x,z,w).
```

Let $`\pi(P)`$ be the row of coefficients. The [specification](FourStatement.lean) defines $`E=E_{N,4}`$ by taking coefficients of the polynomial insertion action. [FourEntries](FourEntries.lean) identifies each entry with the binomial formula used by the coefficient proof. In this convention the left kernel consists of rows $`v`$ satisfying $`vE=0`$.

**Theorem.** The map $`P\mapsto\pi(P)(E-I)`$ takes $`W`$ into the left kernel of $`E`$ and is injective, for every weight. If $`S`$ is empty both spaces vanish. Otherwise $`N=2n+12`$ and writing $`m_i=2u_i+3`$ gives nonnegative indices with sum $`n`$. This change of indices is a bijection.

The rest of the proof treats the nonempty case. We identify polynomials with coefficient rows whenever the indices are fixed.

## 2. What depth three supplies

Let $`V`$ have one basis vector in each odd weight at least three. Put $`\mathcal P\subset V^{\otimes2}`$ for the restricted period polynomials. Work in the weight-$`N`$ parts of

```math
A=\mathcal P\otimes V\otimes V,\qquad
B=V\otimes\mathcal P\otimes V,\qquad
D=V\otimes V\otimes\mathcal P.
```

Let $`X,Y,Z`$ act by the corresponding $`E`$ matrices on the last two, three and four positions. In particular $`Z=E`$ and $`A=W`$. With the first index fixed, [the depth-three isomorphism](Deps/TasakaThree.lean) gives $`\ker_L Y=BX`$. This uses surjectivity in depth three. The same decomposition gives $`B\cap D=0`$.

Here is the lifting step in depth three. Write $`U,W_3`$ for the two trailing matrices, and set $`T(abc)=bac+cab`$ on words of length three. The identities for the insertion action give
$`(I+T)(rW_3)=r+(Tr)U`$.
When $`rW_3=0`$, the row $`-Tr`$ is therefore a preimage under $`U`$ and belongs to $`\ker_L(UW_3)`$. By [the Brown kernel decomposition](Deps/BrownComplete.lean) its summand in $`V\otimes\mathcal P`$ is killed by $`U`$, leaving a preimage in $`\mathcal P\otimes V`$. The direct sum makes this preimage unique. The two depth-three map conventions differ by a sign.

For $`p\in A`$, [FourRelation](FourRelation.lean) gives

```math
p(Z-I)=-pY.
```

Thus a zero image implies $`p=bX`$ for some $`b\in B`$. It suffices to prove $`b=0`$.

## 3. A pair of unprojected operator identities

For a bivariate polynomial set

```math
(Rh)(s,t)=h(s,t)+h(s-t,s)-h(s-t,t).
```

Subscripts select argument positions. We know $`R_{23}b=0`$. Multiplication by $`X`$ is $`R_{34}`$ followed by projection to positive even exponents in the last pair. Since $`R_{12}p=0`$, the projection of $`R_{34}R_{12}b`$ vanishes. To recover the full relation one must control the omitted terms.

With the first pair fixed, the output is a combination of
$`s^{2i}t^{2j}+(s-t)^{2i}(s^{2j}-t^{2j})`$ for $`i,j\ge1`$. For such an output $`h`$, let $`S(s,t)=h(s,t)+h(t,s)`$. This sum is even in each variable and vanishes on the axes, so the projected equation forces $`S=0`$. The identity $`h(s,t)+h(t-s,t)=S(s,t-s)`$, together with the projected equation and the zero boundary values, now forces vanishing on an infinite arithmetic progression in the first variable for each nonzero second variable. See [BrownDouble](Deps/BrownDouble.lean) and Section 4 of the detailed proof.

The remaining statement is the [four-variable vanishing lemma](FourInjective.lean) on the restricted positive-even space.

```math
R_{23}b=0,\qquad R_{34}R_{12}b=0
\quad\Longrightarrow\quad b=0.
```

## 4. Six edge values

Applying the two overlapping relations shows that the difference between the two sides of

```math
b(t,x,y,z)=b(x,y,t,z)+b(x,y,z,t)
```

lies in $`B\cap D`$. It is therefore zero. Set $`f(x,y;z,w)=b(z,x,y,w)`$. The first pair is antisymmetric and the remaining pair symmetric. At each vertex the three outgoing values sum to zero. Define $`Lh(s,t)=h(s,t)-h(s-t,t)-h(s,s-t)`$. The [edge equations](FourEdge.lean) give two substitutions

```math
\begin{aligned}
 f(x,y;z,w)&=f(x-y,y;z,w)+f(x,x-y;z,w),\\[0pt]
 L_{xz}L_{yw}f&=0 .
\end{aligned}
```

The second equation allows two chords to be used at once. The vertex relation transfers estimates from one edge to the others.

## 5. From local bounds to a uniform contraction

Complexify the polynomial. If $`|f|\le M`$ on the unit torus, every exponent being at least two lets us factor out $`(xyzw)^2`$. The maximum modulus principle in each variable gives the bound $`M|xyzw|^2`$ on the closed polydisk. A single substitution would give $`2M|x-y|^2`$ when the chord has length at most one. This can exceed $`M`$. The argument keeps track of directions.

Divide directions modulo $`\pi`$ into 60 closed arcs, with arbitrary common origin. Put $`q=127/128`$. For a table of integer heights $`0\le H\le4095`$ indexed by three relative positions, write $`\mathcal E(M)`$ for this family of bounds, uniform over all choices of the origin and all points of the indicated arcs

```math
 |f(x,y;z,w)|\le M q^{H(j-i,k-i,l-i)} .
```

Differences of arc indices are taken modulo 60. To control a short chord $`u`$, freeze the other variables. The resulting polynomial has the form $`g(\zeta)=\zeta^2p(\zeta^2)`$. If its arc bounds are $`M q^{v_m}`$, the logarithmic Poisson inequality applied at $`u^2`$ for $`|u|\lt 1`$ yields

```math
 |g(u)|\le |u|^2M q^{\sum_m\mu_m v_m}.
```

Here $`\mu_m`$ are the Poisson masses of the arcs in the squared coordinate. [FourLog](FourLog.lean) and [FourAverage](FourAverage.lean) handle the integral estimate. [FourLocal](FourLocal.lean) and [FourSector](FourSector.lean) handle the geometry near equally spaced directions. All bounds used for the certificate are valid on whole closed cells.

The [integer verifier](FourCheck.lean) applies one of eight direct rules or cites a direct rule through symmetry. The latter cannot form a cycle. The [soundness proof](FourRules.lean) turns the checked inequalities into bounds with exponent at least $`H+1`$. There are 55,830 direct cases and 160,170 symmetry cases. [FourCells](FourCells.lean) collects the proofs from the 60 batches. The result is

```math
\mathcal E(M)\ \Longrightarrow\ \mathcal E(qM).
```

For $`S_b`$ the sum of absolute coefficients, take $`M_0=(S_b+1)q^{-4096}`$. Iteration bounds every torus value by $`M_0q^t`$ for every natural $`t`$. Hence all values vanish. [FourVanish](FourVanish.lean) returns to the coefficients. This proves $`b=0`$ and then $`p=0`$. The scan is over angle configurations. Its size is independent of the degree of the input.

## 6. Image and consequences

For $`p\in A`$, the slot identities in [FourSlots](FourSlots.lean) and depth-three identities on the first and last triples yield $`pYZ=0`$ in [FourImage](FourImage.lean). Since $`p(Z-I)=-pY`$, the image lies in the left kernel. [FourMatch](FourMatch.lean) and [FourAudit](FourAudit.lean) transport these conclusions to the polynomial specification.

Every $`b\in B\cap(A+D)`$ satisfies the same two unprojected relations, since $`R_{12}`$ and $`R_{34}`$ commute. Thus [this intersection vanishes](FourIntersection.lean) as well. The general image equality needs a further argument. [Open problems](OPEN_PROBLEMS.md) records the exact remaining statements.

## References

- K. Tasaka, [On linear relations among totally odd multiple zeta values related to period polynomials](https://arxiv.org/pdf/1402.3391v7#page=16), §3.3, Theorem 3.6. Read together with the [2019 corrigendum](https://doi.org/10.2206/kyushujm.73.219), *Kyushu Journal of Mathematics* 73, p. 219.
- J. Li, [The depth structure of motivic multiple zeta values](https://arxiv.org/pdf/1710.06135v4#page=15), Conjecture 5.3 and Proposition 5.4. This proof treats depth four in Conjecture 5.3.
- C. Dietze, C. Manai, C. Nöbel and F. Wagner, [Totally odd depth-graded multiple zeta values and period polynomials](https://arxiv.org/pdf/1708.07210v2#page=5), Theorem 3.2, equation (3.1), Conjecture 3.3 and Lemma 4.9. We use their row convention.
