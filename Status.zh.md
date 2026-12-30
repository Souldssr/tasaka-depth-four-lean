# Tasaka 深度四矩阵猜想｜阶段成果

**全权重单射已证明，全权重同构仍未证明。** 全部奇权重和 $`N\le109`$ 已有同构证明。首个未覆盖的权重为 $`N=110`$。另一条多项式路线已排除次数低于 50 的非零齐次解。

[中文阶段报告（PDF）](output/pdf/Tasaka-depth-four-stage.zh.pdf) · [详细推导](Progress.zh.md) · [Lean 总入口](Research/FourIsoAudit.lean) · [公理报告索引](verification/declarations.tsv)

[返回首页](README.md) · [复验指南](VERIFICATION.md) · [开放问题](OPEN_PROBLEMS.md)

## 原命题和两条进度线

四个下标均为至少 3 的奇数，和为 $`N`$。在有理数域上，目标是证明限制偶周期多项式的映射

```math
 W_{N,4}\longrightarrow\ker_L E_{N,4},\qquad P\longmapsto \pi(P)(E_{N,4}-I)
```

为线性同构，其中 $`\pi(P)`$ 是系数行，左核由满足 $`vE_{N,4}=0`$ 的行组成。全权重已知每个像在左核内，且每个左核行至多有一个原像。尚缺每个左核行都有原像的全权重证明。

| 进度线 | 已核实范围 | 仍待解决 |
|---|---|---|
| 原矩阵的权重 $`N=2n+12`$ | 所有奇权重和 $`N\le109`$ 的同构，最高有非空下标集的已核实权重为 108 | $`n\ge49`$，即 $`N=110,112,\ldots`$ 的满射性 |
| 三元商多项式的齐次次数 $`2k`$ | $`k\le24`$ 全部判零，另有不限次数的特殊形式判零 | 一般情形 $`k\ge25`$，即 $`2k=50,52,\ldots`$ |

这两个门槛属于不同问题。**50 次不对应某个已确定的矩阵权重。**

## 证明之间的关系

1. [FourStatement.lean](FourStatement.lean) 定义单射命题，见 [FourAudit.lean](FourAudit.lean) 的 `TasakaSpec.solved`。[FourIsoStatement.lean](Research/FourIsoStatement.lean) 定义更强的 `TasakaSpec.LinearClaim`。在 [FourIsoCriterion.lean](Research/FourIsoCriterion.lean) 中，`iso_iff_surj` 把逐权重同构等价地化为满射性。
2. [FourChecked.lean](Research/FourChecked.lean) 的 `checked`、`checkedEquiv_apply` 给出已覆盖权重的证明。最高偶权重的证书是 [W108.lean](Research/Weights/W108.lean)。
3. [FourIsoAudit.lean](Research/FourIsoAudit.lean) 的 `linear_iff_split` 给出精确等价式

```math
 \mathrm{LinearClaim}\ \Longleftrightarrow\ \forall n\ge49,\quad \mathrm{TailTest}(n)\land\mathrm{DoubleTest}(n).
```

[FourDoubleCriterion.lean](Research/FourDoubleCriterion.lean) 定义这两个条件。`TailTest` 检验末两位对称化后的匹配，`DoubleTest` 检验核内双括号行是否属于相邻周期关系生成的空间。两项都尚无全范围证明。

4. [FourWallCriterion.lean](Research/FourWallCriterion.lean) 的 `double_of_twenty_five` 给出充分条件。若对每个 $`k\ge25`$ 证明 `NoResidue k`，就可推出所有 `DoubleTest`。再加上所需的 `TailTest`，由 `linear_of_tail_and_grade` 即得全权重同构。尚未证明任意三元解都能反向构造出原始矩阵行。
5. 原矩阵另有维数路线。`linear_iff_corner` 把剩余目标等价化为对所有 $`n\ge49`$ 证明 $`\mathrm{skewRank}(n)\le\mathrm{combinedNeed}(n)`$，无需先解决三元方程。

## 已证明的结构性结果

写 $`f=Fg`$，其中 $`F`$ 为 [FourCrownFactor.lean](Research/FourCrownFactor.lean) 中的 13 次公共因子。以下关于真解的结论均要求 $`g`$ 具备相应齐次不变性且满足[完整六项方程](Research/FourCrownSymmetry.lean)。置

```math
 T=t^2,\qquad U=x^2-xy+y^2,\qquad V=(xy(x-y))^2,\qquad
 g=\sum_{i+3j\le k} A_{ij}T^iU^{k-i-3j}V^j.
```

| 结论 | 证明入口 |
|---|---|
| 所有低于 50 次的齐次分量均为零 | [order_fifty](Research/FourWallCriterion.lean) |
| $`T^a\mid g`$ 且 $`2a\gt k+7`$，或 $`V^b\mid g`$ 且 $`10b\gt 3k+7`$，均推出 $`g=0`$ | [vanishing](Research/FourReflectQuotient.lean) 和 [vanishingV](Research/FourReflectDelta.lean) |
| 首个非零层受交换对称与一阶矩约束。二元对称部分若非零，其次数下界提高到 $`4q+10`$，其中 $`q`$ 为坐标轴的奇数消失阶下界 | [strict_four](Research/FourLayerStrict.lean) 和 [层间约束](Research/FourLayerCriterion.lean) |
| 对任意 $`k`$，形如 $`A(T,U)+VB(T,U)+aV^2U^{k-6}`$ 的齐次解必为零。次数不够的项省略 | [no_thin](Research/FourJetDetect.lean) |
| 联合收缩控制多个方向和一段连续弧。非零真解在弧端点的任意小邻域内，扣除任意固定的 $`cV^2`$ 后仍存在不符合仿射关系的三个样本 | [restrict_all](Research/FourJointRegion.lean) 和 [local_bend](Research/FourJetCurve.lean) |
| $`k=25`$ 时，充分判零条件从 108 个原始读数缩为 62 个，进一步可用 20 个不变式系数和 39 个原始读数 | [LowBlock](Research/FourReflectBlock.lean)、[Site](Research/FourLayerSites.lean)、[Short](Research/FourJetCriterion.lean) |

最后一行统计判零所需的数据量。这 59 个量是否必然全为零仍待证明。

### 首项等式的精确状态

记 $`c_{ij}=[y^{2j}][t^{2i}]g(t,1,y)`$。它与 $`A_{ij}`$ 一般不同。对 $`k\ge1`$，[first_relation](Research/FourLayerOrigin.lean) 给出

```math
 6(c_{01}-c_{10})=(4k^2+7k+24)c_{00}.
```

所以用 $`c_{00}=0`$ 证明首项相等无法独立消去首项。对 $`k\ge21`$，[第七层消元](Research/FourJetTrim.lean) 和 [iff_mixed12](Research/FourJetEquality.lean) 进一步给出

```math
 c_{01}=c_{10} \quad\Longleftrightarrow\quad
 A_{12}=-\mathcal L_{k-9}(C)/E(k-9),\qquad E(k-9)\ne0.
```

右边使用另外 13 个低层系数和 2 个差值，具体为 $`i+j \lt 7,\ j\ge2`$ 内除 $`(0,2),(1,2)`$ 外的 $`A_{ij}`$，以及 $`A_{52}-A_{25}, A_{43}-A_{34}`$。`rhs12` 定义了该表达式。**等价式已经证明，右边的系数关系尚未独立证明。** 即使得到首项相等，还需处理更高层。

### 有限取样不能补足哪些信息

[PartialTests](Research/FourJetLimit.lean) 只保留 16 个系数方程、配对、符号关系、部分联合收缩条件和对多项式形式的限制。它与 [JetTests](Research/FourJetCriterion.lean) 不同，后者保留完整方程。

* 对每个 $`k\ge24`$，[insufficient](Research/FourJetLimit.lean) 构造通过 `PartialTests` 而 $`c_{00}=1,\ c_{01}\ne c_{10}`$ 的多项式。
* [finite_obstruction](Research/FourJetFinite.lean) 和 `necessary_samples` 进一步证明，任意增加 $`s`$ 个六项方程点值，若 $`k\ge27+96s`$，仍有上述例子。因此，只靠这些条件推出首项相等，必须有 $`k \lt 27+96s`$。这个必要界没有最优性声明。
* 这些例子都违反完整六项方程，**不构成矩阵猜想的反例**。结论仅限制上述固定取样方法，未排除其他全局约束。

## 后续问题

[开放问题](OPEN_PROBLEMS.md)给出尚缺的量词与可以继续检查的 Lean 入口。完整编译、内核重放和独立算术核对的范围见[复验记录](review/README.md)。
