# 尚待解决的问题 · Open problems

[项目首页](README.md) · [English](README.en.md) · [阶段成果](Status.zh.md) · [详细推导](Progress.zh.md)

**尚缺的是满射性。** 给定任意左核行，能否构造满足周期关系的原像？单射定理已经保证了原像一旦存在就唯一。[FourIsoCriterion](Research/FourIsoCriterion.lean) 的 `iso_iff_surj` 给出逐权重等价。

**The missing step is surjectivity.** The [polynomial statement](Research/FourIsoStatement.lean) asks for a unique preimage of each row in the left kernel. Existence is known for all odd weights and all weights through 109. The remaining matrix weights are $`110,112,\ldots`$.

## 1. 两项等价检验 · Exact criterion

在 [FourIsoAudit](Research/FourIsoAudit.lean) 中，`linear_iff_split` 证明

```math
\mathrm{LinearClaim}\quad\Longleftrightarrow\quad
\forall n\ge49,\quad \mathrm{TailTest}(n)\land\mathrm{DoubleTest}(n).
```

此处 $`N=2n+12`$。两个谓词的完整定义见 [FourDoubleCriterion](Research/FourDoubleCriterion.lean)。

| 待证命题 | 需要证明什么 |
|---|---|
| `TailTest n` | 证明每个满足 `Primitive v` 且 `C₄ n v = 0` 的行都满足 `Matched v`。这一步控制末两位对称化后的匹配。 |
| `DoubleTest n` | 若 `C₄ n (doubleRow v) = 0`，则 `doubleRow v` 属于 `relations n`。这一步要求双括号行由相邻周期关系生成。 |

A proof of both predicates at every remaining index is necessary and sufficient. An alternative exact criterion, `linear_iff_corner`, asks for $`\mathrm{skewRank}(n)\le\mathrm{combinedNeed}(n)`$ throughout the same range. It can be approached directly without the auxiliary polynomial equation.

## 2. 高次多项式 · A sufficient condition

[FourWallCriterion](Research/FourWallCriterion.lean) 证明次数低于 50 的齐次分量消失。对余下的偶次数 $`2k`$，已有

```math
\left(\forall k\ge25,\;\mathrm{NoResidue}(k)\right)
   \ \Longrightarrow\ \left(\forall n,\;\mathrm{DoubleTest}(n)\right).
```

完整六项方程见 [FourCrownSymmetry](Research/FourCrownSymmetry.lean)。目前缺少从任意辅助方程解返回原矩阵行的反向构造。即使高次消失成立，还需处理 `TailTest`。因此不能用次数 50 推算对应的矩阵权重。

The implication above is one-way. A nonzero solution of the auxiliary equation would require a separate lifting argument to refute a matrix claim. Conversely, eliminating all such solutions would still leave `TailTest`. The theorem `linear_of_tail_and_grade` makes both hypotheses explicit.

## 3. 系数问题 · The first unresolved coefficient

令 $`c_{ij}=[t^{2i}y^{2j}]g(t,1,y)`$。对齐次次数 $`2k`$ 的真解和 $`k\ge1`$，[首项关系](Research/FourLayerOrigin.lean)为

```math
6(c_{01}-c_{10})=(4k^2+7k+24)c_{00}.
```

因此对这些解，首项相等与 $`c_{00}=0`$ 等价。仍需要独立的消失理由。即使首项消失，也要排除从更高次项开始的非零解。

- [FourJetEquality](Research/FourJetEquality.lean) 在 $`k\ge21`$ 时把首项相等化成关于 $`A_{12}`$ 的等式。这里的 $`A_{ij}`$ 是 $`T=t^2,\ U=x^2-xy+y^2,\ V=(xy(x-y))^2`$ 展开中的系数，与 $`c_{ij}`$ 有别。
- [FourJetDetect](Research/FourJetDetect.lean) 已排除 $`A(T,U)+VB(T,U)+aV^2U^{k-6}`$ 形式的所有真解。仅保留次数有意义的项。
- [FourJetFinite](Research/FourJetFinite.lean) 的 `finite_obstruction` 表明，对任意 $`s`$ 个取样点和任意 $`k\ge27+96s`$，都有多项式通过指定的 [PartialTests](Research/FourJetLimit.lean) 和这些点值检验，同时 $`c_{00}=1,\ c_{01}\ne c_{10}`$。这些多项式违反完整方程。

The obstruction is specific to the listed partial tests and point evaluations. It rules out deriving the first equality from this fixed collection of data in all degrees. It leaves open other uses of the full equation, including identities that involve additional coefficients.

## 4. 如何核对新进展 · Reviewing a new result

[CheckIso.lean](review/CheckIso.lean) 展示了范围、量词和充分条件。任何推进都可以对照这三处命题，标明证明的是新权重、必要条件、充分条件或完整等价。若修改数值范围，还应同步更新有限证书、两个复验入口和核验记录。

A larger finite cutoff updates the verified range. A uniform result should indicate which quantified predicate it proves and whether it needs another hypothesis. The separate Brown rank problem has its own statement and requires its own argument.
