# Tasaka 深度四同构的工作记录

[首页](README.md) · [阶段成果](Status.zh.md) · [开放问题](OPEN_PROBLEMS.md)

> 本文按研究过程保留各阶段的局部记号和中间界限。当前范围以首节和 [FourIsoAudit.lean](Research/FourIsoAudit.lean) 为准。编译记录见[复验报告](review/README.md)。

## 原命题和已核实范围

以 [FourIsoStatement.lean](Research/FourIsoStatement.lean) 中的 `TasakaSpec.LinearClaim` 为目标。权重为 $`N=2n+12`$，每个下标写作 $`2i+3`$。若 $`N`$ 无这种表示，则指标集为空。[FourIsoCriterion.lean](Research/FourIsoCriterion.lean) 给出原多项式命题、线性同构、满射性和原始张量判据的等价。单射性已经对全部权重成立。

[FourChecked.lean](Research/FourChecked.lean) 已覆盖 $`N\le109`$ 及所有奇权重。2026-12-26，[108 的证书](Research/Weights/W108.lean) 通过 Lean 检查，使用素数 127 和四个长度 570 的块，给出所需的 2280 维秩下界。总入口 [FourIsoAudit.lean](Research/FourIsoAudit.lean) 已将剩余范围更新为 $`n\ge49`$，即 $`N=110,112,\ldots`$。下文各项从 $`n=48`$ 起的通用命题不变。

**最新结果**　[混合系数与有限取样的界限](#混合系数与有限取样的界限)把首项相等归结为 16 个混合量的一条等式，并统一排除了 $`A(T,U)+VB(T,U)+aV^2U^{k-6}`$ 这一整类齐次解。另已证明，仅靠这 16 个方程、配对、若干联合收缩条件和固定数目的额外取样，无法推出 $`c_{01}=c_{10}`$。构造的例子均违反完整六项方程。尚未排除全部 $`2k\ge50`$ 的齐次解，全权重同构仍未证明。

## 最高切片内积

令 $`H(x,y)=H(y,-x-y)`$ 是奇次数 $`n=2m+1\ge 3`$ 的二元齐次有理多项式。这里的 $`n`$ 局部表示次数。置

```math
 A=(x-y)(x+y)^4H,\qquad
 B=(x-y)(2x+y)(x+2y)(x^2+xy+y^2)H.
```

令 $`E`$ 表示保留偶指数，$`d=n+5`$，并定义

```math
 \langle f,g\rangle=\sum_{k=0}^{d} k!(d-k)!\,[x^ky^{d-k}]f\,[x^ky^{d-k}]g.
```

[FourHighestInner.lean](Research/FourHighestInner.lean) 中的 `highest_estimate` 和 `highest_positive` 分别给出

```math
 24\langle EA,EB\rangle \ge \langle A,A\rangle,\qquad H\ne0\Longrightarrow\langle EA,EB\rangle\gt 0 .
```

这涵盖此前试算中的 $`H=xy(x+y)R(x^2+xy+y^2,x^2y^2(x+y)^2)`$，只要 $`H`$ 齐次。$`B`$ 还是 $`A`$ 在三次循环下的和。

1. [FourFischer.lean](Research/FourFischer.lean) 用二项式展开证明线性换元的伴随公式。
2. 令 $`x=u+v,y=u-v`$，写 $`H(u+v,u-v)=\sum h_k u^k v^{n-k}`$。[FourFischerTilt.lean](Research/FourFischerTilt.lean) 证明
   $`\sum(2k-n)3^{n-k}k!(n-k)!\,h_k^2=0`$。
3. 记 $`X=u^4vH,\ Y=u^2v^3H,\ Z=v^5H`$。[FourFischerBound.lean](Research/FourFischerBound.lean) 与 [FourFischerMoment.lean](Research/FourFischerMoment.lean) 逐项估计后用上面的恒等式消去一次项，得到 $`6\|Y\|^2+\|Z\|^2\le20\|X\|^2`$ 和反射项所需的加权范数上界。
4. [FourFischerReflect.lean](Research/FourFischerReflect.lean) 与 [FourFischerPositive.lean](Research/FourFischerPositive.lean) 处理有符号反射投影 $`P`$，给出 $`3\langle PX,P(27X+6Y-Z)\rangle\ge2\|X\|^2`$。原坐标中保留偶指数对应交换 $`u,v`$ 的加号投影。

5. [FourHighestVanish.lean](Research/FourHighestVanish.lean) 以转置的循环换元和偶性证明正交。若 $`EA`$ 的循环和为零，则 $`H=0`$。

## 从核方程到最高切片

采用 [FourFaceConditions.lean](Research/FourFaceConditions.lean) 的假设，即 $`D=A+1`$，且在首位为 $`A`$、第二位为 $`D`$、末位为 $`D`$ 的三个面上，末两位可交换。定义

```math
 U_i(j,k)=q(i,D,j,k),\quad W_i(j,k)=q(i,j,k,D)-U_i(j,k),\quad
 F_k(i,j)=q(i,j,k,D)-q(j,i,k,D).
```

设 $`m`$ 最大且 $`U_m\ne0`$，$`s=n-D-m`$，$`c_i=\binom{2i+2}{2}`$（$`i\gt 0`$），
$`L_f(i,j)=\sum_{a \lt i}\binom{2i+2}{2a+2} f(a,i+j-a)`$。

- [FourFaceCut.lean](Research/FourFaceCut.lean) 用逐层下降证明 $`W_i(j,k)`$ 的支撑在 $`i\le m,j\le m+1,k\le m+2`$ 内。[FourTopSystem.lean](Research/FourTopSystem.lean) 给出 $`w=W_m,f=F_{m+1}`$ 的方程。两者分别在和为 $`s,s-1`$ 的对角线上，$`w`$ 在二元右核中，$`f`$ 反对称，且

```math
  c_{i+1}L_f(j+1,i)=c_{j+1}L_f(i+1,j),\qquad
  6\left(\frac{w(i,j+1)}{c_{j+1}}-\frac{w(j,i+1)}{c_{i+1}}\right)=6f(i,j)+L_f(i,j)-L_f(j,i).
```

- [FourTopPolys.lean](Research/FourTopPolys.lean) 用原指数的阶乘归一化，得到偶周期多项式 $`p`$ 以及对称循环多项式 $`J`$，使 $`E((x-y)J)=6x^4y^4p`$。若 $`f(0,s-1)=0`$，[FourHighestMatch.lean](Research/FourHighestMatch.lean) 证明 $`J`$ 被 $`(xy(-x-y))^4`$ 整除，商满足上面的内积消失条件。低次数直接计算。[FourTopEndpoint.lean](Research/FourTopEndpoint.lean) 的 `TopSystem.endpoint` 因此给出 $`f\ne0\Rightarrow f(0,s-1)\ne0`$。
- [FourLayerEnds.lean](Research/FourLayerEnds.lean) 的 `LastLayer.ends` 证明在 $`n\ge48`$ 时，这三个面若均对称，必有

```math
  D=A+1,\quad 3n+2\le 7D,\quad n=D+m+\ell+2,\quad
  3\ell\le m\lt A,\quad m+\ell+2\ge18 .
```

  $`U_0(\ell+1,m+1)\ne0`$，$`W_0(\ell,m+2)\ne0`$，且这两个非零项都是各自对角线上的首项。特别地，第一张活跃切片的编号已确定为零。本节 $`\ell=s-2`$，与旧引理 `LastLayer.sharp` 中的最小活跃编号含义不同。

## 把端点用于完整维数判据

[FourEndCost.lean](Research/FourEndCost.lean) 中的 `end_fits` 在旧测试的维数上界之外，为所有可能的端点保留了足够的维数。记录

```math
 q(0,\ell,n-D-\ell,D),\qquad
 0\le\ell\lt \lfloor(n+3)/7\rfloor,\quad
 \lceil(3n+2)/7\rceil\le D\le n+1-\lfloor3n/7\rfloor .
```

由第三个位置的支撑上界，实际端点处此数等于 $`W_0(\ell,m+2)`$。[FourEndLayer.lean](Research/FourEndLayer.lean) 证明三面对称时这批记录至少有一项非零。记 $`e`$ 为在原投影像空间上读取这些坐标的线性映射。

- [FourIsoAudit.lean](Research/FourIsoAudit.lean) 中 `linear_iff_end` 将全权重同构等价地化为对每个 $`n\ge48`$ 证明

```math
    \dim\ker e\ \le\ \mathrm{need}(n) - \operatorname{rank} e.
```

  这里使用实际的秩；记录之间若有依赖，不会多扣维数。
- [FourMaxSwap.lean](Research/FourMaxSwap.lean) 的 `end_failure` 证明若有反例，就有通过原测试和端点测试的非零向量，且满足下列二者之一。`max_swap_test` 给出用新测试控制其维数的充分条件。
  1. 末位为 $`D`$ 的面上，至少有一项交换最后两个位置后改变。
  2. $`B=C=D=A+1`$，首位为 $`A`$ 或第二位为 $`D`$ 的面上出现上述改变。

## 直接用末两位之差重建

以下几种判据各自独立。不能把不同测试的零条件同时加到一个向量上而忽略合并后的秩。

设 $`A_1,A_2,A_3`$ 为恒等变换减去相邻两位的交换。核方程写成 $`q=H A_1q+M A_2q+L A_3q`$，其中 $`H,M,L`$ 是三处二项式求和。[FourRecoverMixed.lean](Research/FourRecoverMixed.lean) 构造了 $`A_3M`$ 和 $`A_2H`$ 在相应反对称子空间上的左逆。给定 $`r=A_3q`$，先用 $`A_3H=HA_3`$ 恢复 $`A_2q`$，再恢复 $`A_1q`$，代回右端即可恢复 $`q`$。[FourRecover.lean](Research/FourRecover.lean) 的 `check_iff` 判定三个相邻差与重建值是否一致。[FourRecoverRank.lean](Research/FourRecoverRank.lean) 给出

```math
   \ker Z_n\simeq\ker(\mathrm{check}_n).
```

因此 `linear_iff_recovery` 中只需控制右侧维数。另一条充分条件是在该核中，若 $`r(a,b,c,d)+r(a,c,d,b)+r(a,d,b,c)=0`$ 则 $`r=0`$。[FourAltFaces.lean](Research/FourAltFaces.lean) 证明该循环条件推出 $`B\le D`$。

## 严格末位和第三位并列的分界

定义 $`F(i,j,k)=q(i,j,k,D)`$，$`P(i,j,k)=F(i,j,k)-F(j,i,k)`$，$`G(i,j,k)=F(k,j,i)-F(k,i,j)`$。
[FourLastTriangular.lean](Research/FourLastTriangular.lean) 和 [FourSortedLast.lean](Research/FourSortedLast.lean) 给出如下两式。

- 若 $`B \lt D`$，则 $`H=P+G`$ 满足 $`L_{H(\cdot,\cdot,y)}(a,x)=L_{H(\cdot,\cdot,x)}(a,y)`$。
- 若 $`C \lt D`$，则 $`L_{P(\cdot,\cdot,y)}(a,x)=L_{G(\cdot,\cdot,x)}(a,y)`$。

[FourTriangularDescent.lean](Research/FourTriangularDescent.lean) 给出通用下降引理。对有后一种关系的两个反对称张量，若在 $`i \lt j\le k+1`$ 上二者都为零，则都恒为零。取它们前两位中出现的最大值 $`m`$，令 $`x=m-1`$，等式右边全为零，左边只剩 $`i=a-1`$ 的一项。

[FourStrictRead.lean](Research/FourStrictRead.lean) 取每个 $`i\le j\le k \lt d`$、$`i+j+k+d=n`$ 的三个读数。它们为 $`q(i,j,k,d)`$ 以及在末位 $`d-1`$ 时 $`P,G`$ 在 $`(i,j+1,k)`$ 的值。[FourStrictPrice.lean](Research/FourStrictPrice.lean) 证明 $`n\ge48`$ 时总数至多为 $`K=\mathrm{countOOS}(n)`$。[FourStrictRank.lean](Research/FourStrictRank.lean) 把同构等价地化成测试在右核中留下的维数至多为 $`K`$ 减去测试的实际秩。若有反例，必有一个非零测试核向量满足以下条件之一。

1. $`A\gt D`$。
2. $`A\le D,\ C=D,\ B\ge D`$。
3. $`A\le D,\ C=D,\ B \lt D`$，且 $`P+G`$ 恒为零。

## 相差至少四的末位已经可以排除

这一节使用同一组读数处理严格末位和并列末位。令 $`H=P+G`$。若 $`B \lt D`$ 或 $`C \lt D`$，它满足上一节的三角方程，并且有 Jacobi 恒等式。记 $`m+1`$ 为 $`H`$ 非零项前两个指标的最大值。

- [FourTriJac.lean](Research/FourTriJac.lean) 证明 $`H(i,j,m+1)=0`$，$`H(i,m+1,j)=H(j,m+1,i)`$。上一片 $`f(i,j)=H(i,j,m)`$ 非零，并满足

```math
  L_f(i+1,j)=c_{i+1}H(i,m+1,j).
```

  因而 $`L_f(i+1,j)/c_{i+1}`$ 对称。按 $`(2i+2)!(2j+2)!`$ 归一化后的多项式满足偶周期方程。
- [FourTriQuarter.lean](Research/FourTriQuarter.lean) 证明任一具有这种对称矩的非零反对称切片，在 $`3i \lt j`$ 的区域必有非零项。若第一项在 $`i=\ell`$，对称性会给出另一端的 $`\ell`$ 个消失矩。若 $`4\ell\ge i+j`$，Pascal 子式就迫使整片为零。
- [FourBeforePeriod.lean](Research/FourBeforePeriod.lean) 证明了另一个周期方程。只需 $`B+1 \lt D`$，对每个 $`t`$ 令

```math
  f_t(i,j)=q(i,j,D-1,t)-q(j,i,D-1,t).
```

  就有 $`L_{f_t}(a+1,x)=-c_{a+1}q(x,a,D,t)`$，右侧去掉系数后对 $`x,a`$ 对称。这使得 $`C=D`$ 时，至少一张 $`f_t`$ 在 $`3i \lt j`$ 处非零。

[FourGapRead.lean](Research/FourGapRead.lean) 取以下读数，四元组的总和均为 $`n`$。

1. $`i\le j\le k,\ k+4\le d`$ 时的 $`q(i,j,k,d)`$。
2. $`i \lt j\le k+1,\ k+4\le d`$ 时的 $`P_d(i,j,k)`$，下标 $`d`$ 表示固定第四位。
3. $`3i \lt j,\ j+2\le k,\ 1\le d\le k+1`$ 时的 $`P_d(i,j,k)`$。
4. $`3i \lt j\le k+1,\ k+2\le d`$ 时的 $`H_d(i,j,k)`$。

第三组和第四组复用同一组编号，另给 $`k=j-1,j,j+1`$ 的边界留出位置。[FourGapCost.lean](Research/FourGapCost.lean) 给出 $`n\ge48`$ 时的总数上界 $`K`$。[FourGapClose.lean](Research/FourGapClose.lean) 证明读数全零时 $`D\le A+3`$。具体地，若 $`A+4\le D`$，则 $`B+3\le D`$，第三组排除 $`C=D`$，第四组迫使 $`H=0`$，第二组再由下降引理迫使 $`P=G=0`$，第一组与末面非零矛盾。

在上述测试的核中，第一位满足 $`3(a+3)\gt n`$ 的全部读数已足够重建向量，见 [FourGapRank.lean](Research/FourGapRank.lean)。`TasakaSpec.linear_iff_gap` 把全权重命题化为

```math
  \text{对每个 } n\ge48,\qquad
   \mathrm{viewRank}(n)\le \mathrm{countOOS}(n)-\mathrm{gapRank}(n).
```

这里 $`\mathrm{gapRank}`$ 是新测试限制在右核上的秩，$`\mathrm{viewRank}`$ 是剩余向量限制在上述首位区域后的秩。

## 改用周期分量后相差三也可排除

这一节换用一次新的线性测试 **record**，不预设上节的四组读数全零。

1. [FourRim.lean](Research/FourRim.lean) 在任意右核向量上证明，若 $`D\le k+2`$，则 $`q(x,y,k,D)=q(x,y,D,k)`$。这是因为总和 $`k+D`$ 的末对角线上至多有一对不等指标可能不对称，末位输入为零的方程就可以强制相等。特别地，若 $`C \lt D`$，末面 $`F`$ 在 $`k\ge D-2`$ 全为零。
2. 对 $`r\ge1`$，给定一张满足反对称和对称矩条件的切片，先读端点 $`f(r,0)`$，再将内部系数按原阶乘归一化后投影到二元周期空间。[FourPeriodCore.lean](Research/FourPeriodCore.lean) 通过在周期方程中取 $`y=-1`$ 并比较 $`x^{2j+2}`$ 的系数，证明端点为零时内部已经在该空间。[FourPeriodPacket.lean](Research/FourPeriodPacket.lean) 因而只需 $`1+\mathrm{periodDim}(r-2)`$ 个维数。这里使用自然数截断减法。
3. [FourPeriodRecord.lean](Research/FourPeriodRecord.lean) 对所有 $`r+k+d=n,\ r,d\ge1,\ 3r \lt 4(k+1)`$ 的 $`H_d(i,j,k)`$ 读取上述分量，$`i+j=r`$。同时读取 $`k+3\le d`$ 区域的有序 $`q(i,j,k,d)`$ 和 $`i \lt j\le k+1`$ 时的 $`P_d(i,j,k)`$。[FourPacketCost.lean](Research/FourPacketCost.lean) 用 $`\lfloor 7r/4\rfloor+d-1`$ 分组，每两组一起估计取整误差，证明从 $`n=48`$ 起读数总维数至多为 $`K`$。
4. [FourRecordTie.lean](Research/FourRecordTie.lean) 证明在该测试的核中，若 $`B \lt D`$ 或 $`C \lt D`$，则 $`H_D=0`$。由此排除 $`C \lt D`$，无需假设 $`A\le D`$。当 $`A+3\le D`$ 时，$`B+2\le D`$，且 $`H_t(i,j,D-1)=P_t(i,j,D-1)`$。此时读数也消去了前述周期切片，与 $`C=D`$ 矛盾。
5. [FourRecordPeak.lean](Research/FourRecordPeak.lean) 进一步证明当 $`B \lt D`$ 时，令 $`m+1`$ 为非零 $`P_D`$ 的前两个指标的最大值，则

```math
   q(m,k,D,i+1)=\binom{2i+4}{2}P_D(i,m+1,k).
```

   至少一处两边都不为零，且 $`k \lt m,\ i\le m\le\min(A,B)`$。第三位为 $`D`$ 的面上，前两位都不超过 $`m`$。

[FourRecordRank.lean](Research/FourRecordRank.lean) 给出新的反例必要条件。若满射性失败，可取一个满足

```math
   C=D,\quad B\le A+1,\quad D\le A+2,\quad n\lt 3(A+2),\quad \mathrm{record}(q)=0
```

的非零右核向量。在 $`A \lt D`$ 的情形，只剩下 $`D=A+1`$ 和 $`(A,B,C,D)=(A,A+1,A+2,A+2)`$。

## 两种括号同时消失的判据

对全部 $`d`$ 同时取 $`H_d(i,j,k)=q([[i,j],k]d)`$。[FourFrontZero.lean](Research/FourFrontZero.lean) 与 [FourJointZero.lean](Research/FourJointZero.lean) 证明，在右核中，下列三条等价。

- 对所有 $`i,j,k,d`$，有 $`H_d(i,j,k)=0`$ 且 $`q([[i,j],[k,d]])=0`$。
- 四重 Lie 括号全部被 $`q`$ 消去。
- 存在唯一对称二元核张量 $`p`$，使 $`q(a,b,c,d)=p(a,b,c,d)+p(a,c,b,d)+p(a,d,b,c)`$。

其中两项消失条件均为假设。尚不能只用其中一个条件推出结论。

## 末位超过首位时只剩三处并列

本节改用 **rimRead**。它与 **record** 独立，在同一张量上无需假定前一测试的任何一项为零。

[FourBoxRim.lean](Research/FourBoxRim.lean) 的交换律适用于任意支撑在 $`0,\ldots,D`$ 且 $`D\ge3`$ 的右核向量。一对相邻指标之和为 $`S`$，余下两指标为 $`x,y`$。若

```math
  4D \le 3S,\qquad 2D\le S+1+\min(x,y),
```

则交换这一对不改变系数。证明对 $`S`$ 下降。令 $`r=2D-S`$，当 $`r\ge3`$ 时至多有 $`\lfloor(r-1)/2\rfloor+1`$ 个不对称项，所需的初始矩中其余两对的和都大于 $`S`$，且余下的指标仍满足第二条不等式。

令 $`3d\gt n,\ s=n-d,\ l=\max(0,n+2-2d)`$。对 $`i+j+k=s`$，用以下三个读数族。

1. $`i \lt j,\ j\ge l`$，且 $`i\ge l`$ 或 $`i+2j+2\le2d`$ 时的 $`P_d(i,j,k)`$。
2. $`i\le j\le k,\ j\ge l`$ 时的 $`q(i,j,k,d)`$。
3. 令 $`r=i+j`$，只对 $`\max(0,s-d) \lt r\le\lfloor(4s+3)/7\rfloor`$ 取 $`H_d`$ 的端点与周期分量。

[FourOutside.lean](Research/FourOutside.lean) 与 [FourIsolated.lean](Research/FourIsolated.lean) 给出恢复过程。假设 $`A,B\le D`$ 且 $`B \lt D`$ 或 $`C \lt D`$。取 $`d=D`$，$`V(i,j,a)=q(i,j,D,a)`$ 对 $`i,j`$ 对称。由中间两位的最高对角线交换律，$`V(i,D-1,a)=0`$。将核方程作用在这一行得到

```math
  q(i,j,D,D)=q(i,D,j,D)=0 .
```

第三组读数迫使 $`H_D=0`$。于是 $`P_D(i,D,k)=0`$，且

```math
  V(x,y,a)=L_{P_y}(a,x)+L_{P_x}(a,y),\qquad P_y(i,j)=P_D(i,j,y).
```

按 $`y`$ 递增。若 $`S=n-D-y\ge D`$，取 $`0\le x\le \min(y,S-D)`$，此时 $`a=S-x\ge D`$，左侧为零，右侧第二项由归纳消去，或在 $`x=y`$ 时与第一项相等。得到了第一项的所有初始矩。由第一组读数和交换律，可能不对称的项只在

```math
 S-D+1\le i\le S-D+1+\min(y,S-D),\qquad i\lt j
```

内，故由 Pascal 子式得 $`P_y=0`$。若 $`S \lt D`$，直接由这些读数和交换律得零。于是 $`V=0`$，末面完全对称，第二组读数与交换律使它为零，矛盾。

[FourRimIndex.lean](Research/FourRimIndex.lean)、[FourFaceProbe.lean](Research/FourFaceProbe.lean) 和 [FourRimRead.lean](Research/FourRimRead.lean) 实现了共同线性映射。三个读数族的目标维数逐面为

```math
\begin{aligned}
&Q(s+1-2l)+m^2-Q(2m-l),\qquad m=(d-l)_+,\\[0pt]
&\min(\mathrm{countOS}(s+3), Q(s+2-2l)),\\[0pt]
&R(x)-R(\min(x,(s-d)_+)),\qquad x=\lfloor (4s+3)/7\rfloor ,
\end{aligned}
```

其中 $`Q(t)=\lfloor (t_+)^2/4\rfloor`$，$`R(t)=t+\mathrm{countOS}((t-2)_+)`$。[FourFrontPrice.lean](Research/FourFrontPrice.lean)、[FourSortPrice.lean](Research/FourSortPrice.lean) 用两个等差数列的平方和给出 $`n\ge90`$ 的多项式上界。[FourRimCost.lean](Research/FourRimCost.lean) 对 $`48\le n \lt 90`$ 在 Lean 内核中计算上式。首个 $`n=48`$ 的目标维数为 3150，$`K=3164`$。

[FourRimRank.lean](Research/FourRimRank.lean) 得到反例的必要条件。若 $`n\ge48`$ 且满射性失败，就存在非零核向量满足

```math
 \mathrm{rimRead}(q)=0,\quad n\lt 3A,\quad D\le A+1,\quad
 (A\le D \text{ 且 }B\le D)\Longrightarrow B=C=D.
```

特别地，$`A \lt D`$ 时仅余 **$`A+1=B=C=D`$**。在这组读数的核中，仅取首位 $`3a\gt n`$ 的坐标就能唯一恢复向量。

## 三处并列时必须出现的不对称

[FourCorner.lean](Research/FourCorner.lean) 的交点等式对任意支撑在 $`0,\ldots,D`$、$`D\ge3`$ 的右核向量成立。将同一个字母移过 $`(x,t,D)`$ 和 $`(x,D,t)`$ 并相减。对 $`t=D-1,D-2`$，外侧的项由最高两条对角线的交换律消去。余下的三角和给出

```math
  q(x,i,t,D)-q(x,t,i,D)=q(x,D,i,t)-q(x,D,t,i)
       \qquad(t=D,D-1).
```

特别地 $`q(x,i,D,D)+q(x,D,D,i)=2q(x,D,i,D)`$。

若 $`V(x,y,b)=q(x,y,D,b)`$ 关于前两位对称，则每个 $`U_x(i,j)=q(x,D,i,j)`$ 属于二元右核，逆向也成立。此时 $`q(x,D,D,i)=0`$，故 $`q(x,D,i,D)`$ 对 $`i,x`$ 对称。[FourCornerShort.lean](Research/FourCornerShort.lean) 证明它非零时 $`3i+3\le D,\ 3x+3\le D`$。例如若 $`D\le3i+2`$，在和为 $`D+i`$ 的对角线上，所有可能的较小指标都在 $`i,\ldots,2i`$，而前 $`i+1`$ 个矩均为零，矛盾。

在 **rimRead** 之外增加 [FourCornerRead.lean](Research/FourCornerRead.lean) 的交点读数。写 $`n=2h+e,\ e=0,1`$，则只需取

```math
   D=h-k,\qquad x=k-t,\qquad i=k+e+t,\qquad
   0\le t\le k,\quad 4k+3t+3e+3\le h.
```

[FourRimCost.lean](Research/FourRimCost.lean) 证明联合维数仍不超过 $`K`$。$`n=48`$ 时新增 13 项，总计 3163 项。此处解析上界从 $`n=96`$ 开始，以下用内核计算。[FourCornerDetect.lean](Research/FourCornerDetect.lean) 把交点消失接回原来的下降证明。

[FourCornerPeaks.lean](Research/FourCornerPeaks.lean) 和 [FourCornerRank.lean](Research/FourCornerRank.lean) 说明，若同构失败，可取非零向量满足 **combinedRead** 为零、$`3A\gt n`$，且有两种可能。

1. $`m=\max(A,B)\gt D`$，存在 $`q(m,i,j,k)\ne q(i,m,j,k)`$。
2. $`A\le D,\ B=C=D`$，存在 $`q(x,y,D,b)\ne q(y,x,D,b)`$。若 $`A \lt D`$ 则 $`D=A+1`$。

第二种情形等价地要求至少有一行 $`U_x`$ 不属于二元右核。两种情形合起来，只需读 $`P_d(i,j,k)`$ 在 $`i \lt j,\ d\gt 0`$ 且 $`n \lt 3j,\ k,d \lt j`$ 或 $`n \lt 3k,\ j,d\le k`$ 的位置，就能在联合测试核中恢复向量。

## 第三面出现差异时的最后一行

这一节仍用 **combinedRead**。设 $`A,B\le D`$ 且上节第二种情况成立。写

```math
 G(x,y,b)=q(x,y,D,b)-q(y,x,D,b),\qquad
 W_x(a,b)= U_x(b,a)+\mathrm{jump}(a,b,U_x).
```

在 [FourSideCap.lean](Research/FourSideCap.lean) 和 [FourSideComm.lean](Research/FourSideComm.lean) 中，

```math
 W_x(a,b)=\sum_{i\lt a}\binom{2a+2}{2i+2}G(i,a+x-i,b),\qquad
 G(x,y,b)=L_{H_y}(b,x)-L_{H_x}(b,y).
```

这里 $`H_y(i,j)=H_D(i,j,y)`$。若 $`A \lt D`$，有 $`U_x=0`$ 对所有 $`x+2\ge D`$ 成立，$`q(i,D,D,j)=0`$，且 $`q(i,j,D,D)=2q(i,D,j,D)=2q(j,D,i,D)`$。这些交点等式不要求 $`G=0`$。

[FourSidePeak.lean](Research/FourSidePeak.lean) 令 $`m`$ 是使 $`W_m\ne0`$ 的最大行号。这等价于 $`m+1`$ 是 $`G`$ 前两位出现的最大指标。$`H_D`$ 前两位的最大指标只能是 $`m+1`$ 或 $`m+2`$。令 $`f(i,j)=H_{m+1}(i,j)`$，$`g(i,j)=H_j(i,m+2)`$，则 $`f`$ 反对称，$`g`$ 对称，且

```math
 W_m(i+1,j+1)=c_{i+1}(L_f(j+1,i)-c_{j+1}g(j,i)).
```

[FourSidePanel.lean](Research/FourSidePanel.lean) 证明当 $`m+1 \lt D`$ 时 $`W_m`$ 对称当且仅当 $`f=0`$，此时 $`g`$ 非零且支撑在 $`i,j\le m`$，故 $`n\le D+3m+2`$。用到的周期读数已包含在联合测试中。

[FourSideBounds.lean](Research/FourSideBounds.lean) 中的 **CornerLimits.side_bounds** 给出 $`A \lt D`$ 情形的联合必要条件

```math
 A+1=B=C=D,\qquad m+3\le D,\qquad n\le D+3m+5,\qquad
 W_x=0\quad(x\gt m).
```

若 $`2D+m\le n`$，还必须有 $`U_m`$ 不对称。证明先由 $`U_m`$ 对称推出 $`W_m=U_m`$，再把 $`g`$ 的非零项送到交换律的适用区域，在此区域 $`q(m,D,i+1,j+1)=q(D,m,i+1,j+1)=0`$。

## 另一条独立路线，消去原向量

本节使用新的读数表。不能同时假设上一节的联合读数消失。记

```math
 F(i,j,k,d)=q([[[i,j],k],d]),\quad R(i,j,k,d)=q([i,j][k,d]),\quad
 W(i,j,k,d)=R(i,j,k,d)-R(k,d,i,j).
```

方括号表示张量代数中的交换子。由雅可比恒等式，$`W=F(i,j,k,d)-F(i,j,d,k)`$。在右核上，只要知道任意两对 $`i \lt j,\ k \lt d`$ 且至少一对的较小指标为正时的 $`W`$，就能恢复其余的 $`W`$。[FourCrossMoment.lean](Research/FourCrossMoment.lean) 的证明使用两次二项式矩。若另外去掉 $`R`$ 的交替部分，则得到 [FourCurvature.lean](Research/FourCurvature.lean) 的第一种判据。这一附加条件在下文不用。

对于 $`a+b+c+d=n,\ b \lt c \lt d`$ 的 $`K`$ 个槽，给每个无序对组 $`\{(i,j),(k,d)\}`$ 中的独立差分留一个槽，余下两类为 $`a \lt b \lt c \lt d`$ 和 $`a=b=0 \lt c \lt d`$。[FourPairFlags.lean](Research/FourPairFlags.lean) 至 [FourGridBudget.lean](Research/FourGridBudget.lean) 给出显式注入，余下槽足够容纳右核中所有四重括号为零的子空间的投影，以及

```math
 \sum_{s+t=n}p(s)b(t),\quad
 p(s)=\left\lfloor\frac{s+3(s\bmod 2)}6\right\rfloor,\quad
 b(t)=\begin{cases}1&t\le2\\\lfloor(t+2)/6\rfloor&t\ge3\end{cases}
```

个任意线性读数。这里 $`p(s)`$ 也等于 $`2u+3v+3=s`$ 的非负整数解数。这是 [FourGridProbe.lean](Research/FourGridProbe.lean) 中的 **grid_sufficient**。

选取 $`F(i,j,k,d)`$ 满足 $`i \lt p(i+j),\ k\le d,\ \lfloor(k+d)/2\rfloor-k \lt b(k+d)`$ 的值作为这批读数。若同构失败，则存在非零 $`F`$ 在这些点全为零，前两位反对称，前三位满足雅可比恒等式，末两位对称。写 $`L_g(a,x)=\sum_{i \lt a}\binom{2a+2}{2i+2}g(i,a+x-i)`$，对满足雅可比恒等式的三元张量写

```math
 (TK)(x,y,a)=K(x,y,a)-L_{K(\cdot,\cdot,y)}(a,x)+L_{K(\cdot,\cdot,x)}(a,y).
```

[FourDoubleShear.lean](Research/FourDoubleShear.lean) 和 [FourShearOutput.lean](Research/FourShearOutput.lean) 中

```math
 B(x,y,z,a)=T(F(\cdot,\cdot,\cdot,z))(x,y,a),\quad
 U(x,y,a,b)=T(B(\cdot,\cdot,\cdot,b))(x,y,a)
```

分别等于 $`-q(a[[x,y],z])`$ 和 $`\mathrm{two}(G_{xy})(a,b)`$，其中 $`G_{xy}(i,j)=q(ij[x,y])`$。$`T`$ 在这些张量上单射，故 $`U=0`$ 当且仅当 $`F=0`$。且对所有 $`r,a,b`$ 有 $`\mathrm{pair}(r,r,U(\cdot,\cdot,a,b))=0`$。

[FourWedgeInput.lean](Research/FourWedgeInput.lean) 和 [FourClosedShear.lean](Research/FourClosedShear.lean) 中令

```math
 M(i,j,y,a)=U(i,j,y,a)-B(i,j,y,a),\quad
 N(i,j,y,b)=M(i,j,y,b)+F(i,j,b,y)-B(i,j,b,y),
```

```math
 I(x,y,a,b)=L_{N(\cdot,\cdot,y,b)}(x,a)+L_{M(\cdot,\cdot,y,a)}(x,b),\qquad
 S_{xy}(a,b)=I(x,y,a,b)-I(y,x,a,b).
```

把 $`(\Lambda g)(x,y)=-g(x,y)-L_g(x,y)+L_g(y,x)`$ 作用在前两位，可得

```math
 (\Lambda U(\cdot,\cdot,a,b))(x,y)=\mathrm{two}(S_{xy})(a,b).
```

这是仅用 $`F`$ 写出的齐次方程。**system_failure** 已在 Lean 证明同构失败必推出上述系统有非零解。尚未证明该系统只有零解。

## 最高位置的三角方程和初始值

1. [FourHeadSplit.lean](Research/FourHeadSplit.lean) 和 [FourHeadExtend.lean](Research/FourHeadExtend.lean) 假设 $`W=0`$ 且 $`m=\max(A,B)\gt D`$。这时 $`q(m,\cdot,\cdot,\cdot)`$ 属于三元核，每个 $`q(i,m,\cdot,\cdot)`$ 属于二元核，两者之差关于末两位对称。记 $`P(i,j,k)=q(m,i,j,k)-q(m,j,i,k)`$，则

```math
   L_{P(\cdot,\cdot,b)}(a,x)=L_{P(\cdot,\cdot,a)}(b,x).
```

   若 $`P=0`$，这两个面都为零。令 $`p(i,j)=P(i,j,1)/6`$，则

```math
   \widetilde P(i,j,k)=\sum_{r\lt k}\binom{2k+2}{2r+2}\,p(i+r,j+k-1-r)
```

   也满足该方程，且 $`P-\widetilde P`$ 只可能支撑在 $`i,j\ge1,\ k\ge2`$。

2. [FourMarkedFace.lean](Research/FourMarkedFace.lean) 对任意并列情形取 $`m=\max(A,B,C,D)`$，仍设 $`W=0`$。令 $`P(i,j,k)=F(i,j,k,m)`$ 和 $`V(i,j,d)=q([[m,i],j]d)`$。已证

```math
   V(x,y,a)=-L_{P(\cdot,\cdot,y)}(a,x),\quad
   \mathrm{two}(q([m,x]\cdot\,\cdot))(a,d)=L_{V(\cdot,\cdot,d)-V^{\mathrm{op}}(\cdot,\cdot,d)}(a,x).
```

   因而所有首两位差 $`q([m,x]\cdot\,\cdot)`$ 属于二元核，当且仅当 $`P`$ 是三角 Jacobi 解。此处的对称是交换 $`x,y`$，与上一条中交换 $`a,b`$ 不同。

3. [FourTriGradient.lean](Research/FourTriGradient.lean) 证明每个三角 Jacobi 解的初始行满足 $`P(0,i+1,j)=P(0,j+1,i)`$，以及

```math
   P(i,j,k)-P(0,j,i+k)+P(0,i,j+k)
```

   仍满足同一组方程，且任意指标取零时消失。没有假设余项恒为零。

4. [FourPrefixTriangle.lean](Research/FourPrefixTriangle.lean) 和 [FourPrefixPeaks.lean](Research/FourPrefixPeaks.lean) 研究首两位对称的非零右核向量。此时对每个 $`d`$，$`q(k[i,j]d)`$ 都是三角 Jacobi 解，必有

```math
     A=B,\qquad C=A+1\le D,\qquad 3n\lt 7A+3D+4.
```

   令 $`f_d(i,j)=q(A,i,j,d)-q(A,j,i,d)`$，则
   $`L_{f_d}(i+1,j)=c_{i+1}\,q(i,j,A+1,d)`$。若 $`q(\cdot,\cdot,C,d)\ne0`$，则某个 $`3i \lt j\le A+1`$ 处 $`f_d(i,j)\ne0`$。

5. 对首两位反对称差 $`q([i,j]\cdot\,\cdot)`$ 都属于二元核且 $`W=0`$ 的情形，[FourPrefixResidual.lean](Research/FourPrefixResidual.lean) 抽取唯一的对称二元核张量 $`p`$。从 $`q`$ 中减去它的三种配对之和，所得余项 $`f`$ 仍在右核中，首两位对称，四重括号 $`F`$ 不变。

6. [FourPrefixFloor.lean](Research/FourPrefixFloor.lean) 和 [FourPrefixRow.lean](Research/FourPrefixRow.lean) 证明若首位小于 $`\ell`$ 时 $`f`$ 为零，则前三位均从 $`\ell`$ 起，末位从 $`\ell+1`$ 起。设 $`T(x,y,z)=f(\ell,x,y,z)`$，则 $`T`$ 在三元核中。定义

```math
   U(0,y,d)=T(y,0,d),\quad
   U(x+1,y,d)=U(x,y+1,d)+T(y,x+1,d)-T(x,y+1,d),
```

```math
   A(x,y,z)=T(x,y+1,z)-U(x,y+1,z)+U(x,y,z+1).
```

   已证 $`U(x,y,d)=f(x,y,\ell,d)`$，$`c_{\ell+1}A(x,y,z)=f(x,y,z,\ell+1)`$，从而 $`A`$ 的首两位对称，$`A(k,i,j)-A(k,j,i)`$ 满足三角 Jacobi 方程。若这一三元检验在各次数都只容许零解，则上述首两位对称余项为零。这是有前提的充分条件。

## 把每层三角方程化成周期多项式

[FourSeriesWeight.lean](Research/FourSeriesWeight.lean) 至 [FourSeriesTable.lean](Research/FourSeriesTable.lean) 已把周期关系从最高两层推广到每层，并处理了最后一个字母越过零的边界。

设 $`F`$ 是总次数 $`s`$ 的三角 Jacobi 解，$`v_j=1/(2j+2)!`$。令

```math
 Q_r=\sum_{i+j=r}v_i v_j F(i,j,s-r)x^{2i}y^{2j}\quad(0\le r\le s),\qquad Q_{s+1}=0.
```

额外一层成立的原因是二项式系数在完整对角线上对称，与反对称切片配对为零。定义

```math
 C_r(x,y)=\sum_{i+j=r}v_i v_j x^{2i}y^{2j}.
```

则有唯一的一列偶周期多项式 $`p_i`$，其次数为 $`2i`$，使

```math
 Q_r=\sum_{i=0}^r C_{r-i}p_i,\qquad
 p_i(x,y)+p_i(y,-x-y)+p_i(-x-y,x)=0,\qquad 0\le r\le s+1.
```

证明用移位差分逐次消去首项，$`C_0=1/4`$。`Chain.shorten` 每次去掉一层，同时保留两组切片之间的关系。

从 $`F`$ 减去 [FourTriGradient.lean](Research/FourTriGradient.lean) 中确定的初始行贡献。对余项，$`p_i`$ 在两坐标轴上都为零。令 $`w(i,j)=[x^{2i}y^{2j}]p_{i+j}`$，则 $`w(i,j)=-w(j,i)`$，还满足

```math
 \sum_{t=0}^j \frac{(2j+2)!}{(2j-2t+2)!}\, w(i,t)
 =
 \sum_{t=0}^k \frac{(2k+2)!}{(2k-2t+2)!}\, w(i,t),
 \qquad i+j+k=s+1.
```

`interior_table` 和 `gradient_of_table` 说明，如果具有上述对角线周期关系和行反射关系的表在 $`i+j\le s+1`$ 时全零，就有 $`F(i,j,k)=F(0,j,i+k)-F(0,i,j+k)`$。表的消失仍待证明，这个子问题本身也不等于完整的满射性。

## 三重对称矩与末位分离

[FourMomentRow.lean](Research/FourMomentRow.lean) 和 [FourSymmetricMoments.lean](Research/FourSymmetricMoments.lean) 证明了一条不依赖权重的分类。假设 $`P(i,j,k)`$ 在前两位反对称，满足 Jacobi，且

```math
   W(i,j,k)=L_{P(\cdot,\cdot,k)}(i+1,j)/c_{i+1}
```

对三个指标完全对称。那么 $`W(i,j,k)=W(0,0,i+j+k)`$。减去由轴值给出的解后，若 $`l`$ 是 $`P`$ 的第一个活跃行，则 $`P(l,j+1,k)=W(l,j,k)`$。在 $`L_{P(\cdot,\cdot,l)}(i+2,j)`$ 中，前 $`i`$ 项按归纳消失，末两项由 Jacobi 化为

```math
  \left(\binom{2i+6}{2i+2}-\binom{2i+6}{2i+4}\right) W(l,i,j+1)=0 .
```

对 $`i\gt 0`$ 该因子非零。第零行由轴值处理。

[FourConstantFace.lean](Research/FourConstantFace.lean) 至 [FourAxisBound.lean](Research/FourAxisBound.lean) 给出如下推论。若 $`q`$ 首两位对称且 $`D\ge C+2`$，则末面上同权重的全部系数相等，且

```math
   n\le A+D,\qquad D\le 2A+4,\qquad n\le 3A+4.
```

更一般地，设 $`b_i=-\sum_{0\le t \lt i-1}q(t,0,0,n-t)`$，则对 $`x+y+z+d=n,\ d\ge C+2`$，

```math
   q(x,y,z,d)=b_{x+z+1}+b_{y+z+1}-b_z-b_{x+y+z+2}.
```

在 $`d=C+1`$ 的面上，从 $`q`$ 减去右侧后得到前三个位置完全对称的张量。证明先验证由任意一元函数给出的右侧满足高位区域的核方程，再将差按 $`x+y+z`$ 递增，反复使用上面的三重对称矩分类。

[FourSeparatedLast.lean](Research/FourSeparatedLast.lean) 和 [FourGridNear.lean](Research/FourGridNear.lean) 回到网格测试。这里仅假设双括号消失，未预设首两位对称。令 $`m=\max(A,B,C)`$。若 $`d\gt m`$，双括号条件保证末位为 $`d`$ 时首两位对称，且 $`q([[[i,d],j],k])=q(k,j,i,d)`$。因此当 $`D\ge m+2`$ 时，末面仍为常数。用网格上一个点就可以排除此情形。于是当 $`n\ge48`$ 时，若同构失败，则存在一个网格测试核中的非零向量满足

```math
 D\le \max(A,B,C)+1,\qquad
 D\le A+2\quad\text{或}\quad A+3\le D\le C+1.
```

## 同时保留双括号条件并限制末位

[FourHighThird.lean](Research/FourHighThird.lean) 至 [FourThirdFailure.lean](Research/FourThirdFailure.lean) 证明了另一种选择读数的方式。同构若在 $`n\ge48`$ 失败，则同一个非零右核向量可以同时满足双括号消失、平凡部分的投影消失、下述两组读数和一个轴上系数为零，并满足 $`D\le A+3`$。它未必满足前面的网格坐标为零。

设 $`m\ge3`$ 且 $`A,B \lt m,\ C\le m,\ D\le m+1`$。以下几式为便于和实际的第三面比较，临时用 $`C`$ 表示这个上界 $`m`$。记 $`R(i,j,k)=q(k,i,j,C)-q(k,j,i,C)`$，$`V(i,j,a)=q(i,j,C,a)`$，$`S(i,j,k)=q(i,j,k,C+1)`$。由第三位置最大值及双括号条件，$`V`$ 对称于首两位，在末位为 $`C`$ 的面上首两位也对称，并且 $`S`$ 完全对称。因此

```math
 L_{R(\cdot,\cdot,k)}(a+1,x)
   =V(k,x,a+1)-c_{a+1}S(k,x,a)
```

对 $`k,x`$ 对称，$`R`$ 满足三角 Jacobi 方程。第一组按 $`r+k+d=n,\ r\ge1,\ k+3\le d,\ 3r\le4k+3`$ 对 $`q(k,[i,j],d)`$ 取周期分量和端点，$`i+j=r`$。由最高切片的四分之一估计，若再有 $`q(0,0,C-2,C+1)=0`$，第一组全零即推出 $`R=0`$，继而 $`V(k,x,a+1)=c_{a+1}S(k,x,a)`$。

由 [FourMiddleEnds.lean](Research/FourMiddleEnds.lean) 和 [FourThirdShort.lean](Research/FourThirdShort.lean)，先对中间两位之和至少为 $`2C-1`$ 的对角线应用一个矩，再对末两位之和为 $`2C-1`$ 的对角线应用两个矩。仅在其余两个指标都为零时需单独处理，故每个权重只额外记录一个数 $`q(0,0,k,k+3)`$，其中 $`2k+3=n`$。最后回到中间两位，可知 $`V(k,x,t), S(x,y,k),R(i,j,k)`$ 在 $`k+2\ge C`$ 时全为零。这正是上面第一组的范围足够的原因。

再假设 $`B+2\le C`$。令 $`P_k(i,j)=q([i,j],C-1,k+1)`$，则

```math
 L_{P_k}(i+1,j)=-c_{i+1}c_{k+1}S(j,i,k).
```

非零 $`S`$ 的每个活跃指标 $`k`$ 都伴随一个 $`3i\le j`$ 且 $`S(j,i,k)\ne0`$ 的点。对最大指标 $`k`$ 先用一次，对由此得到的 $`i`$ 再用一次，得 $`9r\le4k+9`$，其中 $`r=n-C-k`$。第二组取 $`r+k+d=n,\ r\ge1,\ k+3\le d,\ 9r\le4k+9`$ 时的 $`q([i,j],d-1,k+1)`$ 的内部周期分量和 $`q(0,r-1,k,d+1)`$。在 $`d=C`$ 时后者给出 $`P_k`$ 的端点，在 $`D\ge C+2`$ 时取 $`d=D-1,\ r=1`$ 还会检出非零常数末面。

两组外加一维的总维数至多为上节的网格维数。在估计的起点 $`n=48`$ 上，两组分别为 365、125 维，加一维共 491 维，网格为 499 维。下界和上界在 $`n\ge116`$ 时由三次多项式比较证明，更小的 $`48\le n \lt 116`$ 由 Lean 内核比较整数。

回到实际的第三位最大值 $`C`$。[FourThirdTie.lean](Research/FourThirdTie.lean) 至 [FourThirdFaces.lean](Research/FourThirdFaces.lean) 在同一测试下给出更强的结论。若 $`D\gt A,B`$，则 $`C \lt D`$。若进一步 $`D\ge A+2,B+2`$，必有

```math
 B+2=C+1=D,\quad A\in\{B-1,B\}.
```

此时 $`q(i,j,k,D)`$ 和 $`q(i,j,k,C)`$ 都对前三个位置完全对称，且

```math
 q(x,y,C,a+1)=c_{a+1}q(x,y,a,D),\qquad
 q(i,j,k,D)\ne0\Rightarrow \max(i,j,k)\le D-4 .
```

取 $`D\ge4`$ 即可应用这些引理。对于这里的 $`n\ge48`$ 以及末位为最大值，此条件由总和自动满足。

## 用三次二元作用改写四重括号

[FourPotential.lean](Research/FourPotential.lean) 至 [FourWordSystem.lean](Research/FourWordSystem.lean) 把网格路线中四重括号的封闭方程改写为只含一个张量和三次同种二元运算的方程。

对于满足雅可比、首对反对称及末对对称的 $`F`$，取

```math
 G(x,y,b,c)=\tfrac14(F(x,y,b,c)+F(x,b,y,c)+F(x,c,y,b)).
```

则 $`G`$ 末三位对称，四种首字母选法的值之和为零，且 $`F(x,y,b,c)=G(x,y,b,c)-G(y,x,b,c)`$。这个归一化唯一。

把 $`\mathrm{two}(g)(a,x)=g(x,a)-L_{g-g^\top}(a,x)`$ 依次用于第一位和第二、第三、第四位，得

```math
 G_1(x,a,b,c)=\mathrm{two}(G(\cdot,\cdot,b,c))(a,x),\quad
 G_2(x,a,b,c)=\mathrm{two}(G_1(\cdot,a,\cdot,c))(b,x),\quad
 T(a,b,c,d)=\mathrm{two}(G_2(\cdot,a,b,\cdot))(c,d).
```

则前面的封闭方程 `ClosedEq` **等价于** $`T([a,[b,[x,y]]])=0`$，这里按线性展开对每个词取 $`T`$ 的值。

`word_sufficient` 证明，要得到该权重的同构，足以证明满足下述条件的 $`G`$ 恒为零。它只支撑在总和为 $`n`$ 的位置，具有以上对称、归一化及四重括号消失条件，且其首两位之差在网格指定位置全为零。这是一个充分条件。这里的等价仅指对封闭方程的改写。

## 在三元和为零的平面上消除偶投影

[FourWordRotation.lean](Research/FourWordRotation.lean) 至 [FourPlaneEquivalence.lean](Research/FourPlaneEquivalence.lean) 给出封闭方程的另一种等价形式。对满足雅可比的 $`P`$ 和整数 $`a\ge0`$，定义

```math
 R_aP(i,j,k)=P(i,j,k+a+1)+P(j,k,i+a+1)+P(k,i,j+a+1)
```

及

```math
 \kappa P(u,v,a)=\sum_{i\lt u,\,j\lt v}
 \binom{2u+2}{2i+2}\binom{2v+2}{2j+2}
 R_aP(i,j,u+v-i-j-1).
```

$`R_aP`$ 对三位交替。把 $`\kappa P`$ 对 $`u,v`$ 的切片按阶乘归一化，得到

```math
 \frac{T(x,y,x+y)+T(x,y,x-y)}2,\quad
 T(x,y,z)=\sum_{i+j+k=r}
 \frac{R_aP(i,j,k)x^{2i+2}y^{2j+2}z^{2k+2}}{(2i+2)!(2j+2)!(2k+2)!}
```

其中 $`u+v=r+1`$。因为 $`T`$ 对末两位反对称且分别偶，在 $`z=x+y`$ 上可由该平均值唯一恢复 $`T`$。具体地，若平均值恒为零，则 $`T(x,y,x+y)=T(x,x+y,2x+y)`$。多项式的周期性使其在该平面上消失。因此 $`\kappa P=0`$ 当且仅当每个 $`T(x,y,x+y)`$ 恒为零。三角 Jacobi 方程蕴含 $`\kappa P=0`$。

写 $`F_1=\mathrm{first}\ F,\ F_2=\mathrm{output}\ F`$。把 $`F(\cdot,\cdot,\cdot,b)`$ 代入上式得到 $`T_{ab}(F)`$，约定 $`r`$ 固定。令

```math
 U_{ab}=T_{ab}(F)-T_{ab}(F_1)-T_{ba}(F_1),\quad
 L_{ab}(x,y)=\sum_{i+j=r+1}\frac{F_2(i,j,a,b)x^{2i+2}y^{2j+2}}{(2i+2)!(2j+2)!}.
```

则 `closed_iff_plane` 表明，对满足雅可比和末两位对称的 $`F`$，原封闭方程等价于对所有 $`r,a,b`$ 和 $`z=-x-y`$ 有

```math
 L_{ab}(x,y)+L_{ab}(y,z)+L_{ab}(z,x)=
 \mathrm{two}\big((i,j)\mapsto U_{ij}(x,y,z)\big)(a,b).
```

全部函数对每个变量都是偶的，Lean 中直接取 $`z=x+y`$。这里的等价不需要另外假设初始矩消失。

## 最高面的两个周期条件

在 [FourBoundaryCurve.lean](Research/FourBoundaryCurve.lean) 中，设右核张量满足双括号消失，且四个位置都不超过 $`m`$。令 $`P(i,j,k)=F(i,j,k,m)`$，

```math
 B_k(i,j)=q([i,j][k,m]),\qquad
 C_k(i,j)=q(k[i,j]m)-q(mk[i,j]).
```

由 [FourFaceAlternative.lean](Research/FourFaceAlternative.lean) 及边界方程，

```math
 \Lambda B_k(i,j)=\kappa P(i,j,k),\qquad
 (T P)(i,j,k)=B_k(i,j)-C_k(i,j).
```

这里 $`T`$ 是前文的三元变换，$`\Lambda g(i,j)=-g(i,j)-L_g(i,j)+L_g(j,i)`$。这两个恒等式允许最大值并列。把 $`B_k`$ 和 $`C_k`$ 的二元周期条件同时成立写为

```math
 \kappa P=0,\qquad \Lambda ((TP)(\cdot,\cdot,k))=0\quad\text{对每个 }k.
```

连同 Jacobi 条件，这是 Lean 中的 `Node`。若 $`A \lt m=D`$，则 $`C_k(i,j)=q(k[i,j]D)`$。一般不能把这两个周期条件当作自动成立。

在 $`m=\max(A,B)\gt D`$ 的分支，两个条件自动成立。此时 $`P=-q(m[[i,j],k])`$。[FourHeadWeight.lean](Research/FourHeadWeight.lean) 和 [FourHeadAlternative.lean](Research/FourHeadAlternative.lean) 证明

```math
 A=B=m,\qquad n\lt A+2C+D,\qquad
 i\gt C\Longrightarrow q(m,i,j,k)=q(i,m,j,k)=0.
```

关键是二元右核行 $`g`$ 若满足 $`c_{i+1}g(i,j+1)=c_{j+1}g(j,i+1)`$，则它为零。在假设前 $`i`$ 行消失时，二元方程给出 $`g(j,i+1)=c_{i+1}g(i,j+1)`$。代入后，$`c_{j+1}\gt 1`$ 迫使第 $`i`$ 行也为零。

## 具有一元差分形式的切片

[FourJet.lean](Research/FourJet.lean) 至 [FourJetNode.lean](Research/FourJetNode.lean) 证明一个无权重上限的消失定理。若 $`P`$ 满足上述两个周期条件及 Jacobi，在 $`i+j+k=s`$ 上有 $`P(i,j,k)=u_i-u_j`$，则除 $`s=3`$ 外，这条对角线上的 $`P`$ 为零。实际上此步只需第二个周期条件和 Jacobi。

**消元。** 令

```math
 S_k(i,j)=\sum_{r=0}^k\binom{2k+2}{2r}(u_{i+r}-u_{j+r}).
```

直接代入可得 $`T P(i,j,k)=S_k(i,j)`$。在 $`i+j+k=s`$ 上，$`\Lambda S_k=0`$。以 $`x^iy^j/(i!j!)`$ 为基，令 $`V(2i+2,2j+2)=u_i`$ 在 $`i+j=s+1`$ 上成立。奇指数处取零，轴值在取循环和时抵消。写 $`X=\partial_x,\ Y=\partial_y`$，则

```math
 ((X+Y)^{2m}+(X-Y)^{2m}-2X^{2m})V
```

反对称化后在正偶次处恰好给出 $`2S_{m-1}`$，其循环和为零。按 $`m`$ 排列的这些方程只含六个方向的偶阶导数。对其中 $`X,Y,X-Y,2X-Y,X-2Y`$ 的每个方向 $`L`$，将第 $`m+1`$ 个方程减去 $`L^2`$ 作用在第 $`m`$ 个方程上的结果。五次之后只剩下 $`X+Y`$ 方向，化简得到

```math
 4w_i-17w_{i+1}+4w_{i+2}=0,\qquad
 w_i=u_i-u_{s+1-i},\quad 1\le i\le s-2.
```

解为 $`w_i=c(4^i-4^{s+1-i})`$。

**整除性。** 置 $`v_i=2u_i-c4^i+2c4^{s+1-i}`$。二项式定理给出

```math
 2S_k(i,j)=v_i-v_j+c9^{k+1}(4^i-4^j).
```

在 $`(0,r)`$ 处取 $`\Lambda`$ 后，未知数 $`v_r-v_0`$ 的系数绝对值为 $`r(2r+3)`$。因此 $`D_r=\prod_{t=1}^r t(2t+3)`$ 清去前 $`r`$ 步的分母，且 $`D_r(v_i-v_0)\in c9^{s-r+1}\mathbb Z`$ 对 $`0\le i\le r`$ 成立。取 $`i=\lfloor s/2\rfloor,\ j=s+1-i`$。若 $`c\ne0`$，则

```math
 3^{2i}\mid D_j(4^j-4^i).
```

由 $`(2j+3)!=3\cdot 2^{j+1}(j+1)D_j`$ 及 Legendre 公式，右边的 3 进赋值至多 $`j+1`$。这与 $`s\ge8`$ 矛盾。小于 8 的情形逐一核对，$`s=3`$ 只要额外有 $`P(0,3,0)=0`$ 也会消失。

**剩余的三元问题。** [FourHeadInterior.lean](Research/FourHeadInterior.lean) 从 $`P`$ 中减去

```math
 P(0,j,i+k)-P(0,i,j+k).
```

差 $`U`$ 在三个坐标面全为零，满足 Jacobi，且 $`\kappa U=0`$。若首对的最大值严格超过末位，则要么 $`n=A+3,\ F(0,3,0,A)\ne0`$，要么 $`n-A\ge4`$，且存在上述非零 $`U`$ 支撑在 $`i+j+k=n-A`$ 上。此时的 $`U`$ 在 Lean 中称为 `Hollow`，尚未证明它必为零。

## 四个面的重建和任意层的校正项

[FourFaceRecovery.lean](Research/FourFaceRecovery.lean) 至 [FourMarkFailure.lean](Research/FourMarkFailure.lean) 将上面同时控制末位的第一组读数改为在同一区域读取 $`F(i,j,k,d)`$ 的周期分量。第二组、轴上的系数保留，并加上 $`-q((n-3)[[0,3],0])`$ 一个数。总数在 $`n=48`$ 时为 492，网格为 499。对所有 $`n\ge48`$，若同构失败，`mark_failure` 给出一个满足这些读数消失的非零右核向量，仍有双括号消失且四重括号不恒为零。

- 若 $`D \lt \max(A,B)`$，则 $`A=B`$ 且存在非零的 $`\mathrm{Hollow}(n-A)`$。新增系数排除了局部总和为 3 的例外。
- 若 $`A \lt D`$，则 $`B=D`$ 当且仅当 $`C=D`$。若 $`D`$ 同时比 $`A,B`$ 大至少 2，仍有 $`D=C+1=B+2`$。
- 在四个位置共同的上界 $`m\ge3`$ 处，令 $`T(x,y,a)=q(m,x,y,a),\ d_x(y,a)=q(x,m,y,a)-T(x,y,a),\ O(x,y,a)=F(m,x,y,a)`$。如果 $`P=F(\cdot,\cdot,\cdot,m)`$ 为零，则 $`T`$ 在三元右核中，每个 $`d_x`$ 在二元右核中，且

```math
   q(x,y,m,a)=T(x,y,a)+d_x(y,a)+d_y(x,a),\qquad
   q(x,y,a,m)=q(x,y,m,a)+d_a(x,y)-O(a,y,x).
```

  此时 $`O`$ 完全对称，支撑在三个位置均至多 $`m-3`$ 的区域。对于这些读数全零的向量，$`P=0`$ 等价于 $`q(x,y,m,a)-T(x,y,a)`$ 对 $`y,a`$ 对称。

[FourAllFaces.lean](Research/FourAllFaces.lean) 至 [FourBendLeading.lean](Research/FourBendLeading.lean) 的校正公式无需 $`m`$ 为上界。写 $`P_m=F(\cdot,\cdot,\cdot,m)`$，则

```math
 B(x,y,a,m)=\kappa P_m(x,y,a)-\kappa P_a(x,y,m)
   =\Lambda_{xy}q([x,y][a,m]),\qquad
 \Lambda_{am} B(x,y,a,m)=\Lambda_{xy} B(a,m,x,y).
```

若 $`F(x,y,a,m)\ne0`$ 必有 $`a+m\le t`$，则 $`a+m\ge t`$ 时 $`B(x,y,a,m)=0`$，$`x+y\ge t`$ 时 $`\Lambda_{am}B=0`$。在 $`a+m+1=t`$ 时取
$`g(i,j)=F(i,j,a+1,m)-F(i,j,a,m+1)`$，则

```math
 B(x+1,y+1,a,m)=c_{x+1} L_g(y+1,x)-c_{y+1} L_g(x+1,y).
```

## 四重括号末两位的支撑下界

从 [FourPascalReflect.lean](Research/FourPascalReflect.lean) 到 [FourLastLetter.lean](Research/FourLastLetter.lean) 的 `last_letter` 仅使用总和、Jacobi、末两位对称和封闭方程。若非零 $`F`$ 的最后一位至多为 $`h`$，则

```math
 n\le 7h.
```

这对网格测试和标记面测试都成立。这里的 $`h`$ 是括号 $`F`$ 的指标上界，可能小于 $`q`$ 的四个上界中的最大者。

假设 $`n\ge7h+1`$。令 $`G(x,i,j,k)`$ 在 $`x\gt h`$ 时等于 $`F(x,i,j,k)`$，其余取零。Jacobi 和末位上界保证 $`G`$ 末三位对称，且 $`\delta G=F`$。对 $`i+j+k\le n`$ 写
$`S(i,j,k)=G(n-i-j-k,i,j,k)`$。若四个输入均至少为 $`h`$，则

```math
 T(h+a,h+b,h+c,h+d)=A(a,b,c)=
 \sum_{i,j,k\le h}\binom{2(h+a)+2}{2i+2}\binom{2(h+b)+2}{2j+2}
 \binom{2(h+c)+2}{2k+2}S(i,j,k).
```

四重括号条件化为 $`A(a,b,c)=A(a,b,d)`$ 对 $`a+b+c+d=n-4h`$ 成立。

在 $`0\le a,b\le h`$ 上按 $`a+b`$ 递增证明 $`A(a,b,\cdot)`$ 的每个二项式系数都为零。若 $`a+b\le h`$，则反射区间长度至少为 $`2h+1`$。对最大可能的列 $`r`$ 取 $`2r+1`$ 次步长为 2 的差分。其余列全部消失，最高列的差分严格为正，反射却令两端的差分互为相反数。因此该列系数为零。若 $`a+b\gt h`$，则由对称性和归纳假设，左端前 $`a`$ 个、右端末 $`b`$ 个点均为零，能选出至少 $`h+1`$ 个不同的零点。用 Pascal 列独立性可得同一结论。对剩余两位再各用一次列独立性，得到 $`S=0`$。

## 稀疏周期与末位的联合估计

[FourThreePowers.lean](Research/FourThreePowers.lean) 至 [FourWedgeGap.lean](Research/FourWedgeGap.lean) 给出二元引理。设 $`f(i,j)`$ 反对称，在 $`i+j=r`$ 上满足 $`\Lambda f=0`$，且两指标都超过 $`h`$ 时为零。若 $`r\ge3h+2`$，则整个对角线为零。证明把三项关系写成多项式 $`A+B`$ 被 $`(X+1)^p`$ 整除，其中 $`A`$ 次数小于 $`k`$，$`X^p`$ 整除 $`B`$，且 $`\deg B+k \lt 2p,\ k \lt p`$。取 $`k`$ 阶导后，可同时利用 0 和 $`-1`$ 处的重数。

[FourAboveLast.lean](Research/FourAboveLast.lean) 至 [FourEndPeak.lean](Research/FourEndPeak.lean) 将这一引理用于四重括号。若 $`4h \lt n`$，在上节的记号下，

```math
 5h+2+a+b\le n
 \quad\Longrightarrow\quad
 \sum_{i,j\le h}\binom{2(h+a)+2}{2i+2}
                 \binom{2(h+b)+2}{2j+2} S(i,j,k)=0
 \quad(0\le k\le h).
```

设非零项的末位最大值为 $`h`$，末两位之和至多为 $`t`$。由 Pascal 子矩阵的可逆性，用 $`k=h`$ 处的非零切片得到

```math
 n\le3h+2t+1.
```

若还有网格读数为零且 $`n\ge48`$，则 $`\mathbf{7n\le44h+11}`$。反设不等式失败，令 $`p=7h+2-n,\ \ell=\lfloor h/2\rfloor+1`$。网格条件令 $`S(i,j,h)`$ 在 $`i \lt p,\ j\gt \ell`$ 的矩形上为零。对每个 $`j\gt \ell`$ 用列区间 $`[p,h]`$ 和前 $`h-p+1`$ 行做反演，然后对余下的 $`[0,\ell]^2`$ 再做两次反演，最高切片就会完全消失。

## 从每一层的误差重建深度三右核

[FourThreeDefect.lean](Research/FourThreeDefect.lean) 和 [FourThreeLaw.lean](Research/FourThreeLaw.lean) 中，若 $`P`$ 反对称并满足 Jacobi，令

```math
 D(P)(x,y,a)=\Lambda((TP)(\cdot,\cdot,a))(x,y)+\kappa P(x,y,a),
 \qquad
 W(x,y,a)=L_{(P-TP)_y}(a,x)-L_{(TP)_x}(a,y).
```

则 $`W([[x,y],a])=P(x,y,a)+D(P)(x,y,a)`$。而且 $`D(P)=0`$ 当且仅当存在唯一的深度三右核向量，其三重括号恰为 $`P`$。这个向量就是上述 $`W`$。

[FourLastStage.lean](Research/FourLastStage.lean) 至 [FourStageWeight.lean](Research/FourStageWeight.lean) 令 $`P_b(x,y,k)=\mathrm{first}\,F(x,y,k,b)`$，$`S_{xy}(a,b)=\kappa(F_b)(x,y,a)`$，记 $`S'`$ 为把 $`F`$ 替换成 $`\mathrm{first}\,F`$ 的结果。此处 $`F_b(x,y,k)=F(x,y,k,b)`$。封闭方程给出

```math
 D(P_b)(x,y,a)=S_{xy}(b,a)-S'_{xy}(b,a)+\mathrm{jump}(a,b,S_{xy}).
```

右边只由 $`F_d,\ d\gt b`$ 决定。这是严格的高层依赖性，见 `Above.error`。特别地，若 $`F`$ 的末位上界为 $`h`$，则每个 $`b\ge h`$ 皆对应一个深度三右核 $`W_b`$，其支撑满足 $`x+y+k+b=n`$，且 $`W_b([[x,y],k])=0`$ 对 $`k\gt h`$ 成立。这里包括 $`b=h`$。仍需控制不同 $`b`$ 所给的自由度。

## 首部严格大于末位时的支撑界

[FourShiftPascal.lean](Research/FourShiftPascal.lean) 至 [FourNodeRow.lean](Research/FourNodeRow.lean) 把总和为 $`s+1`$ 的 Split 形式用对称三角表 $`Z_{ij}`$ 表示，

```math
 P(i,s-i-a,a+1)=\sum_{k\le a}\binom{2a+4}{2k+2}Z_{ik}.
```

若这个表能由第一列唯一确定，则每个 Hollow 形式都满足 TriJac，且 Node 形式能由 $`TP-P`$ 在第三位为 1 的一行确定。表的唯一性仍待证明。这里用到一个无条件的分离引理，即同时满足普通周期条件和缩放周期条件的反对称二元形式必为零。

[FourSplitGaps.lean](Research/FourSplitGaps.lean) 至 [FourHeadThreeEighths.lean](Research/FourHeadThreeEighths.lean) 给出无条件估计。设非零 Split 形式 $`P`$ 的各指标上界为 $`C,C,D`$，其中 $`C\le D`$。设最小活跃第三位为 $`d+1`$，记 $`g(i,j)=P(i,j,d+1)`$，该行总和为 $`r`$。则 $`i \lt d`$ 时 $`P(i,j,k)=0`$，且

```math
 L_g(i,j)=c_{d+1}P(d,j+1,i).
```

于是 $`g(i,j)`$ 在 $`i \lt \max(d,r-C)`$ 时为零，$`g(i,j),L_g(i,j)`$ 在 $`j \lt \max(d,r-D)`$ 时均为零。下降阶乘矩的可逆性给出

```math
 2\max(d,r-C)+2\max(d,r-D)\lt r.
```

应用到满足 PairZero 的非零右核向量，若 $`\max(A,B)\gt D`$，则

```math
 A=B,\quad n\le A+2C,\quad 3n\le3A+4C+D+1,\quad 3n+4\le8A.
```

## 首部和末位共用同一组读数

[FourShortRows.lean](Research/FourShortRows.lean) 至 [FourJointRead.lean](Research/FourJointRead.lean) 使用双括号条件、平凡部分投影和一个轴上系数，另在每个 $`m=0,\ldots,n`$ 合并两组读数。记 $`s=n-m`$。

- 首部记 $`P(i,j,k)=q(m,i,j,k)-q(m,j,i,k)`$，读 $`i+j+d+1=s,\ 2\max(d,s-m-d)\le i \lt j`$ 的 $`P(i,j,d+1)`$。在首部严格超过末位时，最早活跃行的两个空段均至少为 $`L=\max(d,s-m-d)`$。读数全零会将半行压到 $`[L,2L-1]`$，而最初 $`L`$ 个反射矩全零，故整行消失。由此得到矛盾。
- 末位一组是在 $`d=m`$ 取 $`q([[i,j],k]d)`$ 的端点和周期分量，另一组是在 $`d=m+1`$ 取上面的第二组。若 $`A \lt m`$，第一组恰为标记面读数。若 $`D \lt m`$，两组全为零。
- 每层选一个维数等于两边维数最大值的有理向量空间，将两组读数分别单射进去再取差。故只要其中一边全零，另一边就全零。在假设 $`D \lt \max(A,B)`$ 时，已知 $`A=B`$，取 $`m=A`$ 即可排除。

[FourGridQuadratic.lean](Research/FourGridQuadratic.lean) 至 [FourJointBudget.lean](Research/FourJointBudget.lean) 证明所有 $`n\ge48`$ 的读数总数都在网格预算内。$`n=48`$ 时是 $`492+1\le499`$。至 $`n=143`$ 用内核直接归约整数，$`n\ge144`$ 用

```math
 n^3+90n\le216\#\mathrm{Grid}(n)+3n^2+216.
```

前 $`12m\le5n`$ 各层至多用 $`n(10m-3n)_+/100`$ 维，之后每层至多用 $`(s^2+4s+102)/20`$ 维。

[FourJointTies.lean](Research/FourJointTies.lean) 和 [FourJointNear.lean](Research/FourJointNear.lean) 的 **joint_near** 给出了适用全部剩余权重的归约。若同构失败，则存在一个双括号消失、四重括号不全为零的右核向量，满足上述合并读数为零，并且

```math
 A,B,C\le D\le A+3,\qquad A\lt D\Rightarrow(B=D\iff C=D),\qquad
 A+3=D\Rightarrow B+2=C+1=D.
```

对这个向量可以在 $`m\gt A`$ 使用标记面测试，在 $`d\gt A+1`$ 使用第二组。不能在 $`m=A`$ 将两边读数各自视为零。

## 首位和第二位分别配对

[FourSecondData.lean](Research/FourSecondData.lean) 至 [FourSeparateFailure.lean](Research/FourSeparateFailure.lean) 改进了合并读数。在首部严格更大且 $`m=A=B`$ 时，$`T(i,j,k)=q(m,i,j,k)`$ 属于三元右核。令 $`U(i,j,k)=q(i,m,j,k)`$，则 $`T-U`$ 对末两位对称。三元右核中末两位对称的向量只能是零，故有线性映射只用 $`U`$ 即能恢复 $`T`$。将上节末位两组读数分别与由 $`T,U`$ 得到的首部读数配对。这样一来，在 $`A \lt m`$ 时可用第一组，在 $`B \lt m`$ 时可用第二组。两种首部读数只在严格首部的假设下要求相同。

第二组中 $`r=1`$ 的端点改在上一层读取，并补上 $`q(0,0,0,n)`$。仍有 $`\mathrm{jointPrice}(n)+7\le\#\mathrm{Grid}(n)`$ 对每个 $`n\ge48`$ 成立，目前额外只用两维。

[FourSeparateLimits.lean](Research/FourSeparateLimits.lean) 和 [FourSeparateEnd.lean](Research/FourSeparateEnd.lean) 结合 **separate_failure** 证明，若同构失败，则存在满足双括号条件、四重括号非零的同一个向量，仍有 $`A,B,C\le D\le A+3`$，且

```math
 A\lt D\Rightarrow(B=D\iff C=D),\qquad
 D\ge\max(A,B)+2\Rightarrow B+2=C+1=D .
```

在 $`A,B \lt D`$ 时，最高末面完全对称。在后一种相隔至少 2 的情形，末两面均完全对称，
$`q(x,y,C,k+1)=c_{k+1}q(x,y,k,D)`$。非零的 $`q(x,y,k,D)`$ 满足每一项至多为 $`D-4`$，任意两项不同时为零，且 $`k+\min(x,y)+2\le D`$。

## 在四元和为零的超平面上用一个三元多项式表示

[FourSquareTensor.lean](Research/FourSquareTensor.lean) 至 [FourSquareFixed.lean](Research/FourSquareFixed.lean) 适用于网格路线的同一个 $`\mathrm{System}(n,F)`$。固定 $`b\ge0`$。把四个指数改为半次数，即 $`0`$ 表示常数，$`i+1`$ 对应原来的 $`i`$。令 $`E(i+1,j+1,k+1,0)=\mathrm{first}\,F(i,j,k,b)`$，
$`E(i+1,j+1,k+1,l+1)=F(i,j,k,l+b+1)`$，前三位中有 $`0`$ 则取零。构造

```math
 R_b(i,j,k,l)=E(i,j,k,l)-E(i,j,l,k)+E(k,l,i,j)-E(k,l,j,i).
```

它对前、后两对各反对称，交换整对时不变，前三位满足三项循环和为零的 Bianchi 恒等式。非零项只能有 $`i+j+k+l=n+3-b`$。

仍以 $`R_b(p,q,r,s)`$ 表示用 $`p^{2i}q^{2j}r^{2k}s^{2l}/((2i)!(2j)!(2k)!(2l)!)`$ 编码的多项式。由封闭方程推出当 $`x+y+z=0`$ 时

```math
 \sum_{\epsilon=\pm1}\sum_{\rm cyc} R_b(u,u+\epsilon x,y,z)=0.
```

这里需要完整保留边界项。固定 $`u^{2a+2}`$ 后，三个坐标面恰好给出 $`-\mathrm{wheel}(\mathrm{output}\,F)`$，内部项给出 $`\mathrm{two}(\mathrm{spread}\,F)`$。这正是前面的三元平面方程。

令 $`D(p,q,r,s)=(R_b(p,r,q,s)+R_b(p,s,q,r))/3`$，则
$`D(p,q,r,s)-D(p,s,r,q)=R_b(p,r,q,s)`$。四边形函数 $`Q(x,y,z)=D(x,y-z,x-y,z)`$ 满足深度三分解定理的对称性及 $`\mathrm{defect}\,Q=0`$。应用 $`\mathrm{BrownThree.Quad.decompose}`$，再对两种配对取差，边多项式完全消去。因此 **symmetric_plane** 给出，当 $`d=n+3-b\gt 0`$ 时存在 $`2d`$ 次齐次有理多项式 $`U_b`$，分别偶并且完全对称，使

```math
 p+q+r+s=0\quad\Longrightarrow\quad
 R_b(p,r,q,s)=U_b(p+q,p-q,r-s)-U_b(p+s,p-s,r-q).
```

它还满足 $`U_b(x,y,y)=U_b(y,x,x)`$ 及 $`U_b(x,x,x)=U_b(x,0,0)=U_b(0,x,x)=0`$。第一式由 $`(p,q,-p,-q)`$ 处的反对称性得到。沿各坐标分别在 $`1,x`$ 之间取差，三重差退化为 $`U_b(x,x,x)-U_b(1,1,1)`$，在 1 处导数为零，结合齐次性得到对角线消失。最后用 $`(p,-p,0,0)`$ 处的值。

## 四元平面表示的唯一性与重数

[FourSquareUnique.lean](Research/FourSquareUnique.lean) 证明 $`d\gt 0`$ 时上节的 $`U_b`$ 唯一。两个表示的差给出的顶点多项式 $`Q`$ 完全对称，还满足 $`Q(x,y,z)=Q(y-x,y,z)`$。与交换 $`y,z`$ 后的反射合成，得到周期 $`y-z`$，故第一位独立。由对称性和正次数得零。

[FourSquareAxis.lean](Research/FourSquareAxis.lean) 令 $`v(x,y)=U_b(x+y,x-y,x-y)`$，则

```math
 R_b(x,y,-x-y,0)=v(x,x+y)-v(y,x+y).
```

这张面全零当且仅当 $`U_b(x,y,y)`$ 恒零。

写 $`D(x,y,z)=(x^2-y^2)(y^2-z^2)(z^2-x^2)`$。[FourSquareRaise.lean](Research/FourSquareRaise.lean) 的 **plane_order** 证明

```math
 t^{2m}\mid R_b(x,y,-x-y-t,t)\quad\Longrightarrow\quad
 D^{2m}\mid U_b .
```

具体地，已经提出 $`D^k`$ 后，写余项为 $`V`$，其中 $`k=2j`$。置

```math
 B(x,y,t)=(x+t)^kV(2x+y+t,y+t,y-t),\qquad
 M=-64xy(x+y)(x+y+t).
```

则 $`R_b(x,y,-x-y-t,t)=t^k M^k(B(x,y,t)-B(y,x,t))`$。要再多消失两阶，$`B`$ 在 $`t=0`$ 的值和一阶导都必须对 $`x,y`$ 对称。由此 $`C(x,y)=(xy)^kB(x,y,0)`$ 满足 $`\partial_x C=\partial_y C`$，在 $`x=0`$ 又为零。故 $`V(x,y,y)=0`$，由偶性和全对称性可以再提出 $`D^2`$。

[FourSquareBottomLaw.lean](Research/FourSquareBottomLaw.lean) 的 **bottom_formula** 把这个估计用于同一个向量。若原来四个指标中有任一个小于 $`h`$ 则 $`F`$ 消失，对每个 $`b\le h\le n`$ 取 $`m=h-b`$，都得到 $`U_b=D^{2m}V_b`$。设 $`F_h(x,y,z)`$ 为 $`F(i,j,k,h)`$ 依上节方式的阶乘归一化，原指标 $`i`$ 对应 $`2i+2`$ 次，则

```math
 F_h(x,y,x+y)=(2m)!\,M(x,y,0)^{2m}
    \big(B_b(x,y,0)-B_b(y,x,0)\big)
```

其中 $`B_b`$ 用 $`V_b`$ 且 $`k=2m`$。左侧与 $`b`$ 无关。若 $`n+3-b \lt 6m`$，则 $`U_b=0`$，这是 `excessive_order` 的推论。这里消去的是这一层的平面表示，尚未消去原张量。

## 首位与末位相差三时的精确校正

[FourTransport.lean](Research/FourTransport.lean) 至 [FourGapDecomposition.lean](Research/FourGapDecomposition.lean) 延续前面的分开读数。设 $`A+1=B=m,\ C=m+1,\ D=m+2`$，并写 $`S(i,j,k)=q(i,j,k,D)`$，$`c_{i+1}=\binom{2i+4}{2}`$。定义对称于末两位的 $`Z`$ 与校正后的 $`E`$，

```math
 Z(x,a+1,d+1)=c_{a+1}c_{d+1}S(x,a,d),\qquad
 E(x,a,d)=q(x,m,a,d)-Z(x,a,d).
```

若末两位有零则取 $`Z=0`$。令 $`G(x,y,d)=q(x,y,m,d)-q(y,x,m,d)`$，$`H(i,j,k)=q([[i,j],k]m)`$。证明得到

```math
 \mathrm{two}(E_x)(a,d)=L_{G_d}(a,x),\qquad
 G(x,y,a)=L_{H_y}(a,x)-L_{H_x}(a,y).
```

后式对任意 $`m\ge\max(A,B)`$ 均成立。双括号条件让最后一个求和在取差时抵消，并不要求 $`m`$ 是末位最大值。于是全部 $`E_x`$ 属于二元右核、$`G=0`$ 和 $`H`$ 满足三角 Jacobi 方程等价。

令 $`I(P)(0,j,k)=0,\ I(P)(i+1,j,k)=c_{i+1}P(i,j,k)`$，以及

```math
 T(i,j,k)=q(A,i,j,k)-I(Z)(i,j,k)
 -I(E)(i,j,k)-I(E)(j,i,k)-I(E)(k,i,j).
```

则 $`I(Z)`$ 完全对称，且

```math
 (Z_3 T)(a,x,y)=-\mathrm{two}(I(E)_x)(a,y)-\mathrm{two}(I(E)_y)(a,x).
```

特别地，若 $`G=0`$，则 $`T`$ 属于三元右核。尚未推出 $`G=0`$，也未排除这时剩下的三元核与二元核分量。

## 同时限制末位最大值的两端

[FourEndBands.lean](Research/FourEndBands.lean) 至 [FourBandRadius.lean](Research/FourBandRadius.lean) 在分开的首末读数之外，再取低端子空间投影和高端末面。若自然数 $`r,t`$ 满足

```math
 9r\le n,\quad t\le n,\qquad
 \mathrm{jointPrice}(n)+1+3\binom{r+3}{3}+\binom{t+3}{3}
   \le \#\mathrm{Grid}(n),
```

则同构失败时的同一个 $`\mathrm{SeparateWitness}`$ 可选成

```math
 n+r\lt 3D,\qquad D+t\lt n.
```

低端使用 [FourEdgeRecord.lean](Research/FourEdgeRecord.lean) 对四个指标都不超过 $`\lfloor(n+r)/3\rfloor`$ 的子空间的维数界。高端按 $`i+j+k+l=t`$ 取 $`q(i,j,k,n-t+l)`$，其中包括已用的终点。

令 $`\mathrm{radius}(n)`$ 为 $`t=2r`$ 时符合上述不等式的最大 $`r`$。所有 $`n\ge48`$ 都能取 $`r=0`$，且 $`n\ge144`$ 时有 $`\mathrm{radius}(n)\ge\lfloor(n-90)/15\rfloor`$。**radius_failure** 的结论不限制任意右核张量，只对可选取的反例见证成立。

## 五个变量上的平移读数

本节与第 29、30 节同用一个满足 `System n F` 的四重括号数组。将 $`F`$ 按四个原指数的阶乘归一化，记所得函数为 $`f(x,y;c,d)`$。固定 $`c,d`$，写

```math
 Q(x,y,t)=f(x,y;c,d)+f(y,t;c,d)+f(t,x;c,d),
\qquad
 J(t;a,b;c,d)=\tfrac12\sum_{\epsilon=\pm1}
    (Q(a+\epsilon t,b,t)+Q(b+\epsilon t,a,t)).
```

[FourTriangleRecover.lean](Research/FourTriangleRecover.lean) 和 [FourPentagonRead.lean](Research/FourPentagonRead.lean) 证明，对每个固定的 $`s\ne0`$，只用 $`a+b=s`$ 的全部 $`J`$ 即可唯一确定这个二元多项式。若这些值全零，取 $`x+y+z=s`$，由非零步长的差分和反对称性，得到
$`Q(x,y,z)=Q(x+z,y+z,z)=-Q(s-x,s-y,-z)`$。
对另两位作同样的反射后合成，就有
$`Q(x+s,y-s,z)=Q(x,y,z)`$。于是 $`Q`$ 关于一条直线恒定，由反对称性在该平面全零。再把 $`Q(x,u-x,s-u)=0`$ 和 $`Q(-x,x-u,s+u)=0`$ 相减，就得到
$`f(x,s-u;c,d)-f(x,s+u;c,d)`$ 关于 $`x`$ 有周期 $`u`$，再用一次多项式周期性完成证明。因而如果同构失败，可以取 $`a+b+c+d=0`$ 使 $`J\ne0`$。

令 $`W=J(t;a,b;c,d)+J(t;c,d;a,b)`$。[FourJointExpansion.lean](Research/FourJointExpansion.lean) 在任意四元组上证明

```math
 W(t;a,b,c,d)-W(t;a,d,c,b)=
 \sum_{r=0}^{n+3} \frac{t^{2r+2}}{(2r+2)!} R_r(a,c,b,d).
```

[FourReadingSplit.lean](Research/FourReadingSplit.lean) 的 **decomposition** 进而在 $`a+b+c+d=0`$ 上得到

```math
 W(t;a,b,c,d)=V(t;a+b,a+c,a+d)+U(t;a+b,a-b,c-d).
```

对于每个 $`t`$，两个函数均关于末三位全对称且分别为偶。$`U`$ 可以取为第 29 节中 $`U_r`$ 以同一系数求和，仍满足该节的对角线和坐标轴条件。

[FourReadingBoundary.lean](Research/FourReadingBoundary.lean) 与 [FourPlaneCrease.lean](Research/FourPlaneCrease.lean) 证明

```math
 2W(t;0,s,c,d)=f(t,t+s;c,d)-f(t-s,t;c,d).
```

因此 $`s+c+d=0`$ 上左边全为零，等价于 $`x+y+c+d=0`$ 上 $`f`$ 全为零。若再假设四元平面上的全部 $`W`$ 为零，则当 $`s+c+d=0`$ 且 $`s\ne0`$，$`f(x,x+s+u;c,d)`$ 在 $`u=0`$ 的一阶导数也为零。此处用到 $`W`$ 对首变量分别偶，故 $`W(t;u,s-u,c,d)`$ 与 $`W(t;u,s+u,c,d)`$ 同时消失。

尚需证明原来的方程和预算内的读数足以消去单个 $`J`$。这里没有将 $`W=0`$ 或 $`U=V=0`$ 当成已经成立。

## 交替和为零的三元切片

这一节仅用第 5 节的交替测试。二元算子有一条加权正交性质。若 $`f`$ 在 $`i+j=s`$ 上满足 $`\mathrm{two}(f)=0`$，则对任意 $`g`$ 有

```math
 \sum_{i+j=s}
 \frac{(f(i,j)-f(j,i))\,\mathrm{two}(g)(i,j)}
 {(2i+2)!(2j+2)!}=0 .
```

[FourTwoOrthogonal.lean](Research/FourTwoOrthogonal.lean) 使用前面的阶乘转置公式证明此式。若再有
$`f(i,j)-f(j,i)=\mathrm{two}(g)(i,j)-\mathrm{two}(g)(j,i)`$，将两种顺序的求和相加即得平方和为零，因而 $`f=0`$。

设 $`W`$ 为非零三元右核向量，且完全交替和为零，令三处最大指标分别为 $`r,t,l`$。[FourThreeAlternation.lean](Research/FourThreeAlternation.lean) 与 [FourThreeAltPeaks.lean](Research/FourThreeAltPeaks.lean) 证明

```math
 r\lt l,\qquad t\le r+1,\qquad t\le l\le t+1.
```

证明中取 $`m=\max(r,l)`$。$`f(i,j)=W(m,i,j)`$ 属于二元右核，而 $`g(i,j)=W(i,j,m)`$ 给出上述反对称部分的等式，故第一位不能达到 $`m`$。若 $`t \lt l-1`$，则 $`W(i,j,l)`$ 对称，$`W(l-1,i,j+1)=c_{j+1}W(i,j,l)`$，与二元右核的缩放消失定理矛盾。另有 $`W(i,l,j)`$ 作为二元函数属于右核。

[FourAltFirstRow.lean](Research/FourAltFirstRow.lean) 把这个限制用于深度四。若 $`q`$ 通过交替测试且 $`B\le A`$，则 $`W(i,j,k)=q(A,i,j,k)`$ 正好满足上述条件，并且 $`r\le B,\ t\le C,\ l\le D,\ n\le A+r+t+l`$。因此这一分支有 $`n+1\le A+3D`$。这里未排除 $`B=A+1`$，也未证明所有这样的 $`W`$ 均消失。

## 三元内部项的双侧限制

这里继续第 20、21 节的首部问题。设 $`P`$ 是非零的 $`\mathrm{Hollow}(s)`$ 张量，即反对称、有 Jacobi 关系、支撑在 $`i+j+k=s`$、任一指标为零时消失且 $`\kappa P=0`$。设 $`i \lt m`$ 时 $`P(i,j,k)=0`$。[FourInteriorMoments.lean](Research/FourInteriorMoments.lean) 给出对每个 $`k\gt 0`$ 都成立的额外矩

```math
 L_{P_k}(y,x)=0\quad(x\lt m).
```

证明在 $`\kappa P(x+1,y,k-1)`$ 中只保留不含小首指标的一项，再对 $`x`$ 归纳。于是每个非零项有 $`4m \lt i+j`$，若首位上界是 $`A`$ 则还有 $`i+j+2m \lt 2A`$。[FourInteriorWidth.lean](Research/FourInteriorWidth.lean) 用相同的矩证明每个非零行都有 $`2m\le i \lt j`$ 的非零项，Jacobi 关系随即给出某个非零项的末位至少为 $`2m`$。

令 $`h`$ 为最大的非零末位。[FourCurvePeak.lean](Research/FourCurvePeak.lean) 在 $`\kappa P(x+1,y+1,h-1)`$ 中只留下两条边，推出

```math
 c_{x+1}L_{P_h}(y+1,x)=c_{y+1}L_{P_h}(x+1,y).
```

这个缩放周期条件对任何首对反对称且满足 Jacobi 和曲率方程的张量都成立。由第 26 节的分离引理，最高行不可能同时满足普通周期条件 $`\Lambda P_h=0`$。特别地，若 $`P`$ 是 Node，且 $`TP-P`$ 的末位至多为 $`d`$，则 $`P`$ 的末位也至多为 $`d`$。

[FourInteriorPeak.lean](Research/FourInteriorPeak.lean) 对去掉两轴并按阶乘重新缩放的最高行应用第 24 节的稀疏周期引理。若 $`i,j\gt h`$，由 Jacobi 关系有 $`P(i,j,h)=0`$。结合 [FourInteriorLimits.lean](Research/FourInteriorLimits.lean) 的 **Hollow.extreme** 得

```math
 2m\le h,\qquad h+4m\lt s\le4h,\qquad
 \exists i,j\quad i+j+h=s,\quad 3i\lt j,\quad P(i,j,h)\ne0.
```

因此 $`s\ge6m+1`$。取 $`m=1`$，非零 Node 现在只剩 $`s=3`$ 的端点情形和 $`s\ge7`$ 的非零内部项。尚未证明这样的内部项必为零。

## 从正偶指数恢复全部零次边界

这一节从原始矩阵的行出发。设 $`e_i(x)=x^{2i+2}`$，以 $`T_r`$ 表示从右向左连续作未投影的单字母 Ihara 插入。对 $`r=4`$，[FourEvenAverage.lean](Research/FourEvenAverage.lean) 的 $`\mathrm{original}(v)`$ 定义为 $`T_4(v)`$。令 $`E`$ 保留各变量均为偶次的所有项，包括指数 0。由于总次数为偶数，只需取八种符号的均值。令 $`\pi`$ 进一步要求各次幂严格为正。

[FourEvenInsertion.lean](Research/FourEvenInsertion.lean) 和 [FourEvenFactor.lean](Research/FourEvenFactor.lean) 用

```math
 P_i(x,y)=\tfrac12(e_i(x+y)+e_i(x-y))-e_i(x)-e_i(y)
```

把矩阵最后一步作用写成

```math
 e_i(w) f(x,y,z)
  +P_i(x,y)(f(x,z,w)-f(y,z,w))
  +P_i(y,z)(f(x,y,w)-f(x,z,w))
  +P_i(z,w)(f(x,y,z)-f(x,y,w)).
```

设 $`f_u`$ 为固定末变量 $`u`$ 后的函数。从恒等映射 $`\Theta_1`$ 出发，定义

```math
 (\Theta_r f)(x_1,\ldots,x_r)=
  (\Theta_{r-1} f_{x_r})(x_1,\ldots,x_{r-1})
  +\sum_{a=1}^{r-1}
  \big((\Theta_{r-1} f_{x_a})(x_{\widehat{a+1}})
      -(\Theta_{r-1} f_{x_{a+1}})(x_{\widehat a})\big).
```

帽号表示删去相应位置。[FourEvenExtension.lean](Research/FourEvenExtension.lean) 和 [FourEvenIntertwine.lean](Research/FourEvenIntertwine.lean) 在 $`r=2,3,4`$ 证明此变换把矩阵对应的插入变为保留零次项的插入。

[FourEvenRecover.lean](Research/FourEvenRecover.lean) 和 [FourEvenTrim.lean](Research/FourEvenTrim.lean) 给出对每个输入行 $`v`$ 都成立的两条恒等式，写 $`G=\mathrm{form}(C_4 v)`$，则

```math
 E T_4(v)=\Theta_4 G,\qquad \pi T_4(v)=G .
```

特别地，先令末变量等于零，再只保留其余三位的正偶次幂，得到
$`G(x,x,y,z)+G(x,y,y,z)+G(x,y,z,z)`$。
这说明只要 $`C_4 v=0`$，所有带零指数的全偶项也都自动为零。

[FourEvenCriterion.lean](Research/FourEvenCriterion.lean) 的 **global_iff_sign** 把全权重线性同构等价地化为下述命题。若 $`v`$ 的两种反洗牌都为零，且 $`E T_4(v)=0`$，则 $`v`$ 是相邻周期关系的线性组合。至此不再有零指数边界的障碍，但还没有消去含奇次项的部分或证明所需的关系空间等式。

## 五点的循环公式与交换对称

以下等式在任意对称边函数族 $`K_i(p,x)=K_i(x,p)`$ 上成立。把第 36 节原始插入中的 $`e_i(x_1)`$ 换成 $`K_i(p,x_1)`$，相邻差的幂换成 $`K_i(x_j,x_{j+1})`$，得到五点函数 $`\mathrm{whole}_K(v)`$。当 $`p=0`$，取 $`K_i(p,x)=e_i(p-x)`$ 得到原始插入，取 $`K_i(p,x)=(e_i(p-x)+e_i(p+x))/2`$ 得到全偶投影。后者的证明在 [FourGraphRoot.lean](Research/FourGraphRoot.lean)。

用 $`\triangle_{ab}`$ 表示 $`[a,b]`$ 的三点值，$`H_{abc}`$ 表示 $`[c,[a,b]]`$ 的四点值。前者交替，后者在循环及反向下不变，固定首点后三种循环排序之和为零。每次加入末字母 $`d`$，再按周界求值，删去顶点 $`i`$ 的系数为 $`K_d(i-1,i)-K_d(i,i+1)`$。[FourGraphFaces.lean](Research/FourGraphFaces.lean)、[FourGraphPerimeter.lean](Research/FourGraphPerimeter.lean) 和 [FourGraphDynkin.lean](Research/FourGraphDynkin.lean) 分别证明四点、五点公式以及从任意 primitive 行到嵌套括号的转换。

令

```math
 g(p,x;t,r,s)=\sum_{a,b,c,d}v_{abcd}K_d(p,x)
   (H_{abc}(p,r,t,s)-H_{abc}(x,r,t,s)).
```

由 [FourGraphCriterion.lean](Research/FourGraphCriterion.lean) 和 [FourGraphEdge.lean](Research/FourGraphEdge.lean)，primitive 行满足
$`4\,\mathrm{whole}_K(v)(p,x,y,z,w)=\sum_{\rm cyc5}g(p,x;z,y,w)`$。
因此在全偶的 $`K`$ 下，矩阵值为零等价于五点中任一点为零时此循环和消失。

[FourGraphSymmetry.lean](Research/FourGraphSymmetry.lean) 的 **symmetric_iff** 进一步给出充要条件。令

```math
 R(p,x;y,z,w)=g(p,y;x,z,w)+g(p,z;x,w,y)+g(p,w;x,y,z).
```

只需对任意 $`x,y,z,w`$ 有 $`R(x,y;0,z,w)=R(y,x;0,z,w)`$。证明先加总五点式末三位的六种排列，再从六个交换差反解两倍的五点式。此判据尚需证明满足它的 primitive 行都由相邻周期关系生成。

## 双括号的等边消去

本节只考虑 $`u=\sum v_{abcd}[[a,b],[c,d]]`$，即 **doubleRow**。对于两个有序三角形 $`A,B`$，令

```math
 \Omega_K(A;B)=\sum v_{abcd}\big(
    \triangle_{ab}(A)\triangle_{cd}(B)-
    \triangle_{cd}(A)\triangle_{ab}(B)\big).
```

[FourGraphDouble.lean](Research/FourGraphDouble.lean) 和 [FourDoubleRow.lean](Research/FourDoubleRow.lean) 证明

```math
 \mathrm{whole}_K(u)(p,x,y,z,w)
  =\sum_{\rm cyc5}\Omega_K(p,x,y;p,z,w).
```

以下假设 $`C_4 u=0`$。用 $`K^+`$ 表示全偶的边函数，$`K^-`$ 表示原本的差幂 $`e_i(x-y)`$。[FourDoubleRepeat.lean](Research/FourDoubleRepeat.lean) 在相邻两点取同一值时消掉四个三角形乘积，余下
$`\Omega_{K^+}(p,x,r;p,r,y)=0`$，条件是 $`p,x,r,y`$ 至少一个为零。

[FourDoubleArea.lean](Research/FourDoubleArea.lean) 将两种五点排序相加，消去在指定变量 $`a`$ 上两个因子同时变化的项。[FourDoubleReading.lean](Research/FourDoubleReading.lean) 因而对任意线性泛函 $`L`$，包括在 $`a`$ 取任意次的系数，给出下式。设 $`F(b,c;p,x,y)=L_a\Omega_{K^+}(a,b,c;p,x,y)`$，则

```math
 F(b,0;0,c,d)+F(c,0;0,b,d)
 -F(b,0;b,c,d)+F(c,0;b,c,d)
 +F(b,c;0,b,d)-F(b,c;0,c,d)=0.
```

现在在共边的情形取掉平均。[FourTriangleProject.lean](Research/FourTriangleProject.lean) 给出

```math
 2\triangle^+(0,x,y)=\triangle^-(0,x,y)+\triangle^-(0,x,-y),\quad
 \triangle^-(0,x,x-y)=-\triangle^-(0,x,y).
```

固定 $`x\ne0`$，若平均值为零，原多项式就有周期 $`x`$，又在 0 消失，所以恒零。[FourDoubleLift.lean](Research/FourDoubleLift.lean) 逐个三角形应用此法。[FourDoubleEdge.lean](Research/FourDoubleEdge.lean) 的 **equal_edge** 给出

```math
 (x-p)^2=(z-q)^2\quad\Longrightarrow\quad
 \Omega_{K^-}(p,x,y;q,z,w)=0 .
```

这里没有任何点必须取零。由各个三角形的交替性，九种边对的任意一对都可以使用。

[FourDoubleBoundary.lean](Research/FourDoubleBoundary.lean) 又证明 $`\mathrm{whole}_{K^-}(u)`$ 在相邻两点相等或隔一个位置的两点相等时为零。由循环性覆盖五点中任何两点相等。特别地，**double_boundary** 在原始 $`T_4(u)`$ 的全部四个坐标超平面上消去所有项，包括带奇次幂的项。目前仍缺从这些条件得到 $`\Omega_{K^-}=0`$ 的证明，还需处理双括号以外的 primitive 行。

## 一般四重括号在三点重合时的限制

不再假设 $`v`$ 是双括号。对任意 primitive 行，[FourTriplePoint.lean](Research/FourTriplePoint.lean) 证明

```math
 4\,\mathrm{whole}_K(v)(p,p,p,x,y)=
 \sum v_{abcd}
  (K_d(p,y)-K_d(p,x))(K_c(p,y)-K_c(p,x))\triangle_{ab}(p,x,y).
```

设 $`P(x,y)=T_4(v)(0,0,x,y)`$。取 $`p=0`$，两种边函数在乘积的前两项完全一样，故 $`C_4 v=0`$ 蕴含 $`P(x,y)=-P(x,-y)`$。[FourTripleSpecial.lean](Research/FourTripleSpecial.lean) 证明 $`P`$ 反对称，且即使不假设 $`C_4 v=0`$ 也有 $`P(x,2x)=0`$，因为等间距三点的三角形值为零。合在一起给出 $`y=0,\ \pm x,\ \pm 2x,\ \pm x/2`$ 时的消失。这些直线还不能覆盖任意二元输入。

## 从封闭方程唯一恢复原矩阵的右核分量

第 13 节的封闭方程实际上准确刻画右核中的四重括号值。设 $`F`$ 只支撑在 $`i+j+k+d=n`$，对前三位满足前两位反对称和 Jacobi，且对末两位对称。[FourWordCanonical.lean](Research/FourWordCanonical.lean) 的 **closed_unique** 证明

```math
 \mathrm{ClosedEq}(F)\quad\Longleftrightarrow\quad
 \exists !\,q,\quad Z_n q=0,\quad \mathrm{project}(q)=0,\quad
 q([[[i,j],k],d])=F(i,j,k,d).
```

这里 $`\mathrm{project}`$ 投影到右核中四重括号全部为零的子空间。这一等价无需假设任何网格读数。

具体地，[FourWordZero.lean](Research/FourWordZero.lean) 证明第 18 节的 $`T=\mathrm{word}(G)`$ 满足 $`T(0,a,b,c)=T(a,0,b,c)=T(a,b,0,c)`$。因此 $`T([a,[b,[r,0]]])=T(a,b,r,0)-T(a,b,0,r)`$，两倍的这个差就是 $`F=\delta G`$ 的初始矩。第 13 节的初始矩条件是封闭方程的推论。

[FourWordLift.lean](Research/FourWordLift.lean) 使用原有的维数配对定理，证明若列 $`w`$ 与所有 primitive 行经 $`C_4`$ 的像正交，就存在 $`Z_n`$ 的右核列与它在全部四重括号上相同。[FourWordBrown.lean](Research/FourWordBrown.lean) 将此法用于后面三位对称的 $`G`$，其 Brown 转置就是 $`T`$，其四重括号为 $`\delta G`$。取 $`G=\mathrm{normalize}(F)`$，[FourClosedRealized.lean](Research/FourClosedRealized.lean) 得到所需列，最后减去投影使列唯一。**WordSystem.system** 也补上了第 18 节中两个带读数系统之间的反向推论。

由此可以直接研究满足上述对称性的封闭方程解空间。若能把该空间维数控制在网格维数以内，就得到满射性。该界仍待证明。

## 封闭方程解空间的维数下界

[FourClosedSpace.lean](Research/FourClosedSpace.lean) 定义 $`\mathcal C_n=\mathrm{closedSpace}(n)`$ 为第 40 节中规范化右核列的四重括号像。**closed_mem** 证明它在对称和权重条件下与封闭方程的解空间相同。记 $`g_n=\#\mathrm{Grid}(n)`$，定义与第 13 节相同。

[FourClosedMeter.lean](Research/FourClosedMeter.lean) 将一个独立的网格向量与原始右核列同时放到 $`K=\mathrm{countOOS}(n)`$ 个位置上。联合映射的核必定有网格向量为零，剩下的是投影为零、双括号为零的右核列。由秩与零化度定理，[FourClosedBalance.lean](Research/FourClosedBalance.lean) 的 **closed_balance** 证明

```math
 \dim\ker Z_n+g_n\le K+\dim\mathcal C_n .
```

从原有的 $`\dim\ker Z_n\ge K`$ 得到对每个 $`n`$ 无条件成立的
$`\dim\mathcal C_n\ge g_n`$。
这也说明，如果只给封闭方程附加严格少于 $`g_n`$ 条齐次线性条件，就不可能证明所有解都为零。

**closed_sufficient** 证明 $`\dim\mathcal C_n\le g_n`$ 足以推出同构。此处不主张必要性。尚需给出这个反向不等式，或者在第 1 节的原始维数判据中证明足够的秩下界。

## 双括号中从退化边到共边的消失阶数

继续第 38 节的双括号分支。写 $`A(s,y;t,z)=\Omega_{K^-}(0,s,y;0,t,z)`$，其中 $`K^-_i`$ 是两点之差的偶次幂。令 $`k`$ 是任意正奇数。若 $`C_4(\mathrm{doubleRow}(v))=0`$，[FourEdgeVanishing.lean](Research/FourEdgeVanishing.lean) 的 **edge_factor** 证明

```math
 s^k\mid A(s,y;t,z)\quad\Longrightarrow\quad
 a^k\mid A(x-a,y-a;x,z).
```

这是多项式整除，允许其余变量任意取值。三角形的平移不变性和排列对称性允许对任意一对边使用。取 $`k=1`$ 恢复原有的共边消失。这里没有假设所有的 $`k`$ 同时满足左侧条件。

用 $`B(a,x,y,z)=A(x-a,y-a;x,z)`$，对 $`a,y,z`$ 独立改号求和。由 [FourEdgeMean.lean](Research/FourEdgeMean.lean)，结果是 $`8\,\Omega_{K^+}(a,x,y;0,x,z)`$。在五点等式中将这一项移到左边，右边四项都含一条从 0 到 $`a`$ 的边。[FourEdgeLoop.lean](Research/FourEdgeLoop.lean) 允许另一三角形也随 $`a`$ 变化，因而右边可被 $`a^k`$ 整除。

[FourEdgeMultiplicity.lean](Research/FourEdgeMultiplicity.lean) 的 **Correspondence.odd_order** 证明，对相应的反射、奇偶及交换关系，投影前后可被 $`a^k`$ 整除等价。若 $`B=a^i G`$，最低的偶数阶 $`i`$ 可用两个反射分别恢复。奇数阶 $`i \lt k`$ 则使用 $`i+1 \lt k`$ 及

```math
 G(a,x+a,y+a,z+a)=G(-a,x,z,y).
```

由此推出 $`f=G(0,\cdot,\cdot,\cdot)`$ 同时满足整体奇性、关于 $`y\mapsto x-y`$ 与 $`z\mapsto x-z`$ 的反对称性，以及

```math
 [a^1]\sum_{\epsilon,\eta=\pm1} f(x+a,\epsilon y+a,\eta z+a)=0.
```

[FourEdgeInjective.lean](Research/FourEdgeInjective.lean) 的 **drift_zero** 证明满足这四项的三元多项式恒为零。写 $`f=x^m g`$。由反射，把上述符号和改写成

```math
 (x+a)^m(x-a)^2 R(x-a,x+a,y+a,z+a),
```

其中 $`w^2R(w,x,y,z)`$ 是 $`g`$ 在 $`y,z`$ 两向同时移动 $`w`$ 的混合差分。取 $`a=xu`$，约去 $`x^{m+2}`$ 并延拓至 $`x=0`$，一次项给出 $`(m-2)R(0,0,y,z)=0`$。当 $`m\ne2`$，混合项和两轴条件给出 $`g(0,y,z)=0`$。当 $`m=2`$，整体奇性与两次反射给出同一结论。于是 $`f`$ 可被任意次的 $`x`$ 整除。

仍需排除退化边和共边都仅一阶消失的情形，并处理非双括号的 primitive 行。

## 封闭方程维数超过下界时的精确分解

记 $`r_n`$ 为 $`q\in \ker Z_n`$ 上全部双括号 $`q([[i,j],[k,d]])`$ 的秩，$`L_n=\dim\mathrm{lieRelations}(n)`$。由 Jacobi 恒等式，$`r_n`$ 也就是在四重括号像上对末两位取差的秩，即 **crossRank**。

[FourClosedCross.lean](Research/FourClosedCross.lean) 用第 40 节的规范化证明，这个差在四重括号像中的核恰为 $`\mathcal C_n`$。结合已有的维数配对，[FourClosedDefect.lean](Research/FourClosedDefect.lean) 给出

```math
 r_n+g_n\le L_n,\qquad
 \dim\mathcal C_n-g_n=(L_n-g_n-r_n)+(\dim\ker Z_n-K).
```

右边两项都非负。故第 41 节下界取等足以推出同构。若下界未取等，必须区分两项，只有第二项严格为正才会否定同构。

[FourIsoAudit.lean](Research/FourIsoAudit.lean) 中 **linear_iff_closed** 将全权重同构等价地化为对任意 $`n\ge49`$ 证明

```math
 \dim\mathcal C_n+r_n\le L_n .
```

这一条与第 1 节以及末节的等价判据均保留，不依赖网格读数对封闭方程解的单射性。

## 双括号的最高次项给出三个变量的方程

这里不用第 42 节的阶数假设。仍写 $`A(a,b;x,y)=\Omega_{K^-}(0,a,b;0,x,y)`$，假设 $`A\ne0`$ 且 $`C_4(\mathrm{doubleRow}(v))=0`$。

[FourLineDegree.lean](Research/FourLineDegree.lean) 选出对任意 $`b,x,y`$ 一致的最高次 $`k=\deg_a A`$。由反射 $`A(b-a,b;x,y)=-A(a,b;x,y)`$，[FourLineFacet.lean](Research/FourLineFacet.lean) 证明 $`k=m+1`$ 是奇数，且若

```math
 f(b,x,y)=-\tfrac k2[a^k]A(a,b;x,y),
```

就有 $`[a^m]A(a,b;x,y)=b f(b,x,y)`$。平移给出

```math
 [a^m]\Omega_{K^-}(a,b,c;p,x,y)=(b+c) f(b-c,x-p,y-p).
```

这里 $`f\ne0`$，关于首位奇，满足

```math
 f(t,-x,-y)=f(t,x,y),\qquad
 f(t,y,x)=f(t,x,x-y)=-f(t,x,y),\qquad f(x,x,y)=0 .
```

令 $`J(t;p,x,y)=\tfrac14\sum_{\epsilon,\eta=\pm1}f(t,x-\epsilon p,\eta y-\epsilon p)`$，

```math
 L(b,c;p,x,y)=\tfrac12((b+c)J(b-c;p,x,y)+(b-c)J(b+c;p,x,y)).
```

[FourCrownLead.lean](Research/FourCrownLead.lean) 证明这就是 $`[a^m]\Omega_{K^+}(a,b,c;p,x,y)`$。
因而有 $`L(b,c;0,b,c)=0`$，并且

```math
 L(b,0;0,c,d)+L(c,0;0,b,d)-L(b,0;b,c,d)+L(c,0;b,c,d)
 + L(b,c;0,b,d)-L(b,c;0,c,d)=0 .
```

[FourCrownCriterion.lean](Research/FourCrownCriterion.lean) 的 **leader_failure** 与 **double_of_leader** 将消去双括号分支中原始的 $`\Omega`$ 归结为证明这个三元方程只有零解。这里尚未证明三元方程的单射性，也没有假设全部 primitive 行都是双括号。

## 将余下权重分成两项检验

2026-12-26 更新。[FourIsoAudit.lean](Research/FourIsoAudit.lean) 的 **linear_iff_split** 已在 Lean 中证明

```math
 \mathrm{LinearClaim}\ \Longleftrightarrow\ \forall n\ge49,\quad \mathrm{TailTest}(n)\land\mathrm{DoubleTest}(n).
```

这两个条件见 [FourDoubleCriterion.lean](Research/FourDoubleCriterion.lean)。记 $`S=1+(34)`$ 为末两位对称化，$`D(r)`$ 为由双括号 $`[[a,b],[c,d]]`$ 给出的行。

* **TailTest** 要求每个满足 $`C_4v=0`$ 的 primitive 行 $`v`$ 都能找到首两位为周期关系、末两位对称的 $`a`$，使 $`S(v)=S(\operatorname{nest}(a))`$。这里 $`\operatorname{nest}`$ 在张量上作 $`[[ab,c],d]`$。
* **DoubleTest** 要求每个满足 $`C_4D(r)=0`$ 的双括号行都属于相邻周期关系生成的空间。

[FourDoubleSplit.lean](Research/FourDoubleSplit.lean) 证明 primitive 空间上 $`S`$ 的核恰为双括号行。匹配成功后，减去 $`\operatorname{nest}(a)`$ 就得到一条双括号行。[FourDoubleJoint.lean](Research/FourDoubleJoint.lean) 和 [FourDoubleTransfer.lean](Research/FourDoubleTransfer.lean) 证明未投影的双三角形面积恒零蕴含这条行属于关系空间。从而 **DoubleTest** 失败时，上节构造出的三元多项式确实非零。

## 公共因子、六项方程和齐次分解

[FourCrownFactor.lean](Research/FourCrownFactor.lean) 和 [FourCrownSymmetry.lean](Research/FourCrownSymmetry.lean) 给出无次数限制的分解 $`f=Fg`$，其中

```math
 F=xy(x-y)(x+y)(2x-y)(x-2y)\,t
   (t^2-x^2)(t^2-y^2)(t^2-(x-y)^2).
```

所有 13 个一次因子都由对称性和边界消失推出。消去多项式因子后，$`g`$ 关于 $`t`$ 偶，在 $`(x,y)\mapsto(-x,-y),(y,x),(x,x-y)`$ 下不变。保留上节的六项方程并代入 $`f=Fg`$，得到条件 **Residue**。配对方程可由六项方程推出。**leader_quotient** 是这两种三元表述的等价。

写

```math
 T=t^2,\qquad U=x^2-xy+y^2,\qquad V=(xy(x-y))^2,\qquad Q=T+2U.
```

[FourCrownAxes.lean](Research/FourCrownAxes.lean) 到 [FourCrownBasis.lean](Research/FourCrownBasis.lean) 证明任意满足上述不变性的 $`2k`$ 次齐次多项式由 $`T^iU^jV^\ell`$ 张成，其中 $`i+j+3\ell=k`$。证明先减去 $`t=0`$ 上的限制以除去 $`T`$，再从限制中减去 $`g(0,1,0)U^k`$，利用反射使三个零线的重数加倍，以除去 $`V`$。[FourCrownParts.lean](Research/FourCrownParts.lean) 证明缩放 $`(t,x,y)\mapsto u(t,x,y)`$ 后取 $`u`$ 的系数仍满足六项方程，非零解必有非零偶次齐次分量。

## 证书覆盖范围

[FourCrownProbe.lean](Research/FourCrownProbe.lean) 将六项方程乘以 8，消去两重平均的分母。用整数三元组取样，矩阵的列由 $`FQ^mT^iU^jV^\ell`$ 给出。模素数 $`p`$ 的右逆说明方阵的整数行列式非零，因而对任意复系数单射。对 $`m\gt 0`$ 用 $`1+((m-1)\bmod (p-1))`$ 代表指数，另查 $`m=0`$ 以覆盖 $`Q=0`$ 处。[FourCrownMod.lean](Research/FourCrownMod.lean) 只在矩阵条目中约化指数，未假定在有限域上处处为零的任意多项式恒等于零。

| $`k`$ | $`2k`$ | 列数 | 模数 | 额外因子 $`Q^m`$ |
|---|---|---|---|---|
| 0、1 | 0、2 | 1、2 | 23 | 任意 $`m\ge0`$ |
| 2、3 | 4、6 | 3、5 | 13、17 | 任意 $`m\ge0`$ |
| 4、5 | 8、10 | 7、9 | 23 | 任意 $`m\ge0`$ |
| 6 至 10 | 12 至 20 | 12、15、18、22、26 | 29 | $`m=0`$ |

[FourCrownLow.lean](Research/FourCrownLow.lean) 的 **angular_series** 还证明，对任一固定 $`k\le5`$，若 $`g=\sum_{m=0}^{M} Q^m A_m`$ 满足 **Residue**，各 $`A_m`$ 均为满足上述对称性的 $`2k`$ 次齐次多项式，则所有 $`A_m=0`$。$`M`$ 任意，系数可以是复数。对于 $`k=6,\ldots,10`$，[FourCrownMiddle.lean](Research/FourCrownMiddle.lean) 和 [FourCrownTen.lean](Research/FourCrownTen.lean) 检验各自完整的齐次空间。[FourCrownTenth.lean](Research/FourCrownTenth.lean) 的 **parts_through_twenty** 因此排除了任何解的前 11 个偶次齐次分量。

本阶段的 127 个矩阵的右逆均由 Lean 内核计算核对。在本子项目根目录运行 `python -B scripts/crown.py` 可以按未合并的 48 项独立复算，脚本输出不参与证明。

## 借鉴极化码研究中的收缩思路

这里借用的是先选辅助量、再分开缩放和方向的思路。常数由深度四方程本身给出。[FourCrownBound.lean](Research/FourCrownBound.lean) 证明对每个复数 $`u`$ 都有

```math
 27g(2u,4u,-u)+5g(2u,3u,-u)=16g(u,3u,-2u).
```

三条方向在 $`u=1`$ 的 $`Q`$ 值分别为 46、30、39。[FourCrownOscillation.lean](Research/FourCrownOscillation.lean) 已排除所有只依赖 $`Q`$ 的解。对任意非零齐次解，已有 $`k\ge11`$。在实椭球 $`Q=46`$ 上取样，[FourCrownSphere.lean](Research/FourCrownSphere.lean) 的 **sphere_contraction** 给出某个实点 $`P`$，满足 $`g(P)\ne0`$ 且

```math
 \lvert g(2,4,-1)\rvert\le
 \frac{16(39/46)^k+5(30/46)^k}{27}\lvert g(P)\rvert
 \lt \tfrac1{10}\lvert g(P)\rvert .
```

因此 $`\lvert g(P)-g(2,4,-1)\rvert\gt \tfrac9{10}\lvert g(P)\rvert`$。这是同一候选解在两个方向上取值之差的下界，不能据此推出整个椭球上的最大值为零。

[FourCrownThreshold.lean](Research/FourCrownThreshold.lean) 和总入口的 **linear_failure_sphere** 把这条必要条件接回原猜想。若全权重同构失败，则某个 $`n\ge49`$ 的 **TailTest** 失败，或存在满足上述限制的次数至少为 22 的齐次商多项式。这里的次数与权重 $`N`$ 是不同的参数。

## 三条方向的局限

[FourCrownExample.lean](Research/FourCrownExample.lean) 对这条思路作了反向检验。取 24 次齐次多项式

```math
  g_*=\prod_{(q,v)\in\{(46,1600),(30,576),(39,900)\}} (q^4TV-vQ^4).
```

它在 $`(1,0,0)`$ 非零，有所需的全部不变性，满足配对恒等式，并在三条取样射线上恒为零。因此它通过了上述收缩检验。在 $`(b,c,d)=(1,2,4)`$ 处，代入 $`Fg_*`$ 后的六项和却等于 $`55899474005610608832773764554424320000`$。它被完整方程排除。这个例子说明单独加强三条射线间的常数不足以完成证明，必须利用更多方向或来自矩阵行的其他限制。

## 多方向联合收缩与 42 次下界

2026-12-26 续。[FourJointCriterion.lean](Research/FourJointCriterion.lean) 的 **order_forty_two** 已证明，对于任意满足 **Residue** 的 $`g`$，在 $`g(ut,ux,uy)`$ 中取 $`u^d`$ 的系数，只要 $`d \lt 42`$ 就恒为零。奇次由对称性消去，偶次由以下证书和前一轮证书共同排除。这里 $`d=2k`$ 是商多项式的次数。

| 新排除的 $`d`$ | 矩阵列数 | 模数 |
|---|---|---|
| 22 | 30 | 31 |
| 24、26、28、30、32 | 35、40、45、51、57 | 127 |
| 34、36、38、40 | 63、70、77、84 | 127 |

这十个矩阵都取 $`m=0`$，覆盖各自的整个齐次空间。[FourJointPack.lean](Research/FourJointPack.lean) 把右逆的每一行按 128 进制存储，用 24 位分隔各个乘积的分量，并证明中间结果不会串位。[FourJointBands.lean](Research/FourJointBands.lean) 允许逐段检验各行。新增和既有证书共 137 个矩阵，[独立复算脚本](scripts/crown.py) 逐个重建右逆，与 Lean 文件中的数据一致。脚本可用 `python -B scripts/crown.py --fixed 12 127` 重新搜索 24 次的点表和右逆。最终秩结论由 Lean 内核核对。

### 先消元，再取范数

[FourJointSamples.lean](Research/FourJointSamples.lean) 和 [FourJointEliminate.lean](Research/FourJointEliminate.lean) 将原先的 $`(1,2,3)`$ 与 $`(2,3,1),(1,3,2),(1,2,4)`$ 三组取样联立。保持复数符号并利用配对条件，得到以下精确等式。简记 $`g_{abc}=g(a,b,-c)`$。

```math
\begin{aligned}
 3g_{341}+g_{132}&=0,\\[0pt]
 21g_{432}&=5g_{231}-24g_{132},\\[0pt]
 308g_{251}&=250g_{142}+20g_{231}-64g_{132}-90g_{342}.
\end{aligned}
```

第一式给出一个没有次数上限的系数限制。在展开
$`g=\sum a_{ij\ell}Q^m T^i U^j V^\ell`$ 中，系数满足

```math
 \sum_{ij\ell}\left(3\cdot51^m9^i21^j400^\ell
      +39^m1^i19^j900^\ell\right)a_{ij\ell}=0.
```

括号内严格为正。[FourJointSign.lean](Research/FourJointSign.lean) 的 **sign_change** 证明对复系数作任意实线性投影，若有正值，必有负值。特别地，非零系数全在同一个以过原点的直线为边界的开半平面内时，只可能有零解。该限制允许一般的混合符号，尚不足以排除它们。

### 同一上界下的离散点与连续区间

记 $`M=\max_{[-1,1]^3}|g|`$。这里改用实立方体，各个方向共用同一个最大值。对 $`k\ge18`$ 的非零齐次解，[FourJointWindow.lean](Research/FourJointWindow.lean) 与 [FourJointArc.lean](Research/FourJointArc.lean) 证明

```math
 \max\left\{
 |g(1/2,1,-1/4)|,\ |g(3/4,1,-1/4)|,\ |g(1,3/4,-1/2)|,\ |g(2/5,1,-1/5)|
 \right\}\lt M/1000.
```

在 $`1/4\le s\le1/2`$ 上，还有

```math
 |g(1,1-2s,-s)|=|g(1-2s,1-s,-s)| \lt M/10000.
```

这些界来自消元后的右边全部落在较小的立方体中，缩放时带出 $`2k`$ 次幂。

### 原多项式上的连续差分与最大值排除

取 $`f=Fg`$，$`D=2k+13`$，$`B=\max_{[-1,1]^3}|f|`$。两个最大值 $`M,B`$ 分别针对不同多项式。设 $`0\le b\le c`$、$`0 \lt H\le1`$、$`b+c\le H`$、$`1-b\le H`$。在六项方程中令 $`d=1-b`$，先保留同一直线上的两项。反射变换将其余各项的三个坐标的绝对值限制在 $`H`$ 以内。[FourJointStep.lean](Research/FourJointStep.lean) 和 [FourJointTransport.lean](Research/FourJointTransport.lean) 给出

```math
 \left|c f(c,c-b,-1)- b f(b,c-b,-1)\right|
 \le (7b+15c)H^D B.
```

因此只要 $`(7b+15c)H^D \lt c-b`$，就有 $`|f(c,c-b,-1)| \lt B`$。[FourJointSector.lean](Research/FourJointSector.lean) 证明当 $`D\ge47`$ 时，整个区域

```math
 b\ge1/10,\qquad c-b\ge1/10,\qquad b+c\le9/10
```

都不可能承载非零最大值。

固定 $`r\gt 0`$，逐步取 $`b=(j-1)r,c=jr`$。起点 $`f(r,r,-1)=0`$。[FourJointLadder.lean](Research/FourJointLadder.lean) 证明对任意整数 $`n\ge1`$，若 $`\max(1-r,(2n-1)r)\le H\le1`$ 且 $`H\gt 0`$，则

```math
 |f(nr,r,-1)|\le (11n+4)H^D B.
```

[FourJointRegion.lean](Research/FourJointRegion.lean) 合并上述条件，并验证 $`1\le n\le6`$ 时 $`(1/2,1/(2n),-1)`$ 也不可能承载非零最大值。所有这些不等式都对相应下界以上的任意次数成立。

### 与原矩阵的联系及未覆盖区域

[FourIsoAudit.lean](Research/FourIsoAudit.lean) 的 **linear_failure_network** 已证明，若全权重线性同构命题失败，则某个 $`n\ge49`$ 的 **TailTest** 失败，或存在满足 **NetworkFailure** 的商多项式。后者必须有 $`k\ge21`$，满足六项方程、椭球上的方向差下界及本节的联合限制。

现有估计仍允许最大值出现在未受控的方向。例如 $`b+c=1`$ 时上述差分估计必须取 $`H=1`$，幂次再高也不能使这个因子变小。取样点的个数有限，连续参数不等式也只控制部分区域，因此还不能断定全部高次齐次解恒零。

## 边界联合收缩与 50 次下界

2026-12-26 续。以下 $`2k`$ 表示齐次商 $`g`$ 的次数，$`D=2k+13`$ 表示 $`f=Fg`$ 的次数，$`F`$ 是强制因子 **shell**。原矩阵的权重仍写作 $`N=2n+12`$。

[FourWallCriterion.lean](Research/FourWallCriterion.lean) 中的 **order_fifty** 已证明，对任意满足 **Residue** 的商多项式 $`g`$，所有 $`d \lt 50`$ 的 **part d g** 均为零。奇次的消去只用对称性。新加入的四个偶次证书在模 127 下检验整个相应齐次空间，均取 $`m=0`$。

| $`2k`$ | 矩阵列数 | Lean 证书 |
|---|---|---|
| 42 | 92 | [D21.kill](Research/FourJointFortyTwo.lean) |
| 44 | 100 | [D22.kill](Research/FourJointFortyFour.lean) |
| 46 | 108 | [D23.kill](Research/FourJointFortySix.lean) |
| 48 | 117 | [D24.kill](Research/FourJointFortyEight.lean) |

[独立脚本](scripts/crown.py) 复算了 25 个次数参数下的 141 个矩阵。次数下界来自这些精确证书。下面的连续估计可以用于没有次数上界的情形。

### 换一对方向保留差分

旧取样在 $`b+c=1`$ 时只给出配对关系。现在从完整六项关系中保留首坐标同为 $`b+c`$ 的两项，交换取样参数的角色。设 $`0\le b\le c,\ d\ge0`$，并记

```math
 H_0(t,x,y)=|t|+\max(|x|,|y|,|x-y|),\qquad
 P=\max_{H_0\le 1}|f|.
```

[FourWallBounds.lean](Research/FourWallBounds.lean) 与 [FourWallJump.lean](Research/FourWallJump.lean) 给出

```math
 (c-b)|f(b+c,c,-d)-f(b+c,b,-d)|
 \le (10b+14c)\max(2c+b,2c+d)^D P
```

（右边半径为正时）。把同伴项也单独缩放，取 $`R=\max(2c+b,2c+d,2b+c+d)`$，得到

```math
 (c-b)|f(b+c,c,-d)|\le(9b+15c)R^D P .
```

当 $`0 \lt b \lt c,\ d\gt 0`$ 时，$`R \lt b+2c+d=H_0(b+c,c,-d)`$。因此每个这样的固定方向在次数足够高后不能达到这个归一化下的最大值。

### 边界两侧共用一个最大值

原边界在缩放后写成 $`(t,r,-1)`$，其中 $`t=(1+r)/2,\ 0\le r\le1`$。[FourWallGauge.lean](Research/FourWallGauge.lean) 另取

```math
 H(t,x,y)=18|t|+\max\{3(|x|+|y|),5|x|-3|y|,5|y|-3|x|\},
 \qquad M_H=\max_{H\le1}|f|.
```

本节的 $`M_H`$、上面的 $`P`$ 和前一节的立方体最大值 $`B`$ 分别定义。以下排除某方向的含义是 $`|f(t,r,-1)| \lt H(t,r,-1)^D M_H`$，假设 $`f\ne0`$。

令 $`b=\min(r,1-t)`$，$`c=\max(r,1-t)`$，则 $`t=b+c`$。在 $`0 \lt r \lt 1,\ r\ne1/3`$ 时 $`0 \lt b \lt c`$。令 $`L=H(t,r,-1)`$，左侧 $`L=14+6r`$，右侧 $`L=12+12r`$。[几何估计](Research/FourWallGeometry.lean) 与 [差分估计](Research/FourWallContraction.lean) 将同伴项、反射项和其余项的高度分别限制到 $`L-(c-b),L-3b,L-10b`$，得到

```math
 \frac{|f(t,r,-1)|}{L^D M_H}
 \le \frac{12(b+c)}{c-b}\left(1-\frac{10b}{L}\right)^D
      +2\left(1-\frac{3b}{L}\right)^D
      +\left(1-\frac{c-b}{L}\right)^D .
```

[FourWallUniform.lean](Research/FourWallUniform.lean) 的 **uniform** 证明，任意正整数 $`j`$ 满足

```math
 63j\le D,\qquad L\le120jb,\qquad L\le316j(c-b)
```

时，右边严格小于 1。[FourWallIntervals.lean](Research/FourWallIntervals.lean) 将其化为两个闭区间

```math
 \left[\frac{14}{120j-6},\frac{158j-14}{474j+6}\right]
 \quad\cup\quad
 \left[\frac{158j+12}{474j-12},\frac{60j-12}{60j+12}\right].
```

对剩余的 $`k\ge25`$，可取 $`j=1`$，即 $`[7/57,3/10]\cup[85/231,2/3]`$。两个端点 $`r=0,1`$ 处 $`f`$ 本身为零。取 $`j=\lfloor D/63\rfloor`$，若边界上的方向仍能达到最大值，则 **locate** 证明至少有一条成立

```math
 0\lt r\lt 2/(15j),\qquad |3r-1|\lt 12/(79j),\qquad 0\lt 1-r\lt 2/(5j).
```

该结论没有假设最大值必在这条边界上。

### 退化点上的系数和两次反射

在 $`r=1/3`$ 处 $`b=c`$，直接的配对差为零。将该点放大三倍为 $`(2,1,-3)`$，取 $`b=1-u,\ c=1+u`$，保留自由变量 $`d`$。[FourWallCenter.lean](Research/FourWallCenter.lean) 的 **response** 记为 $`R_f(d,u)`$。定义式只读取首坐标为 $`1-u,1+u,-2u`$ 的值。令

```math
 A(x,d)=f(2,x,d)+f(2,x,-d).
```

完整六项方程给出

```math
 R_f(d,u)=4u\big(A(1+u,d)-A(1-u,d)\big),\quad
 [u^{2i+2}]R_f(d,u)=8[u^{2i+1}]A(1+u,d).
```

[FourWallRecovery.lean](Research/FourWallRecovery.lean) 的 **recover_coeff** 证明，若左边的系数对所有 $`d,i`$ 消失，则 $`f=0`$。证明利用 $`A`$ 关于 $`x=0`$ 的偶性。系数消失又给出关于 $`x=1`$ 的对称性，因此 $`A`$ 有周期 2。多项式 $`A`$ 在 $`x=0`$ 为零，故处处为零。再利用 $`f`$ 的反射关系消去第二个平均，最后由齐次性从首坐标为 2 的切片恢复全体。固定 $`d=3`$ 时，所有这些系数消失已经能推出 $`f(2,1,-3)=0`$。

[FourWallWindow.lean](Research/FourWallWindow.lean) 的 **center_bound** 还给出，在 $`0\le u\le1/16,\ 3\le d\le49/16,\ D\ge63`$ 时

```math
 |R_f(d,u)|\lt 48^D M_H/2000.
```

这里 $`48=H(2,1,-3)`$。若 $`R_f`$ 在任意一个开矩形上恒为零，**recover_open** 可推出 $`f=0`$。

进一步沿第二个变量反射，记

```math
 K_f(u,v)=v\big(R_f(1+v,u)-R_f(1-v,u)\big).
```

[FourWallCross.lean](Research/FourWallCross.lean) 的 **cross_skew** 从 $`A(x,d)=-A(d,x)`$ 推出 $`K_f(u,v)=-K_f(v,u)`$。因此两组只含较小首坐标的读数之间存在精确等式。**recover_cross** 证明，对任意 $`\varepsilon\gt 0`$，只要 $`K_f`$ 在 $`0 \lt u \lt v \lt \varepsilon`$ 上恒为零，就有 $`f=0`$。证明先沿 $`v`$ 方向恢复 $`R_f`$，再使用上一段的判零定理。

[FourWallTriangle.lean](Research/FourWallTriangle.lean) 的 **triangle_bound** 先交换 $`u,v`$，使估计含有较小的因子 $`u`$。对 $`0 \lt u \lt v\le1/16`$ 有

```math
 |K_f(u,v)|\le 96u\,32^D M_H .
```

当 $`D\ge63`$ 时，右边小于 $`42^D M_H/4\,000\,000`$，其中 $`42=H(2,1,1)`$。所以对任何非零候选解和每个 $`0 \lt \varepsilon\le1/16`$，**triangle_signal** 都给出三角区内至少一个非零且满足上述小量界的读数。此处的 42 是高度，与商多项式次数无关。

### 传回原矩阵

[FourWallReduction.lean](Research/FourWallReduction.lean) 的 **noResidue_iff_triangle** 证明对每个 $`k`$，**NoResidue k** 等价于 **TriangleTest k**。后者要求对每个满足齐次性、对称性及六项关系的候选解，存在某个 $`\varepsilon\gt 0`$ 使 $`K_f`$ 在上述小三角区恒为零。实数或复数的非零读数可以任意小，指数上界没有提供这一恒零结论。

[FourIsoAudit.lean](Research/FourIsoAudit.lean) 的 **linear_failure_triangle** 已证明，若全权重同构失败，则某个 $`n\ge49`$ 的 **TailTest** 失败，或有满足 **TriangleFailure** 的齐次商多项式。在后一种情况下，必须有 $`k\ge25`$，前面的椭球、立方体、边界和两次反射的限制同时作用于同一候选解。

## 双重反射与低阶系数判据

这一节只使用任意次数的恒等式。令 $`g`$ 为满足 **Grade k** 和 **Residue** 的 $`2k`$ 次齐次商多项式，$`f=Fg`$，$`D=2k+13`$。定义

```math
 c_{ij}(g)=[y^{2j}]\big([t^{2i}]\,g(t,1,y)\big),\qquad
 B_k=\{(i,j)\in\mathbb N^2:2i\le k+7,\ 10j\le3k+7,\ i+3j\le k\}.
```

[FourReflectBlock.lean](Research/FourReflectBlock.lean) 的 **detect** 证明，若 $`B_k`$ 内的 $`c_{ij}(g)`$ 全为零，就有 $`g=0`$。[FourReflectInjective.lean](Research/FourReflectInjective.lean) 的 **determined** 把这一结论用于两个解的差，证明这组读数确定整个解。读数从原变量中提取，一般不等于 $`T^i U^{k-i-3j}V^j`$ 在不变式展开中的系数。

例如 $`k=25`$ 时，条件为 $`i\le16,\ j\le8,\ i+3j\le25`$，共 108 个位置。这是要控制的读数个数。尚未证明这些读数必为零。

### 由反射得到系数消失

[FourReflectPascal.lean](Research/FourReflectPascal.lean) 和 [FourReflectGap.lean](Research/FourReflectGap.lean) 证明如下插值引理。设

```math
 A(u)=(1+u)^{q+1}B(u)+(1-u)^{q+1}C(u)+u^q E(u)
```

其中 $`A`$ 为偶多项式，$`\deg A\le r+1`$，$`\deg B,\deg C\le r`$，$`E`$ 为任意多项式。若 $`q\gt 3r+3`$，则 $`A=0`$。对偶数 $`i \lt q`$，右边第 $`i`$ 个系数为 $`\binom{q+1+r}{i}P(i)`$，同一个 $`P`$ 的次数至多为 $`r`$。在 $`r+1 \lt i \lt q`$ 内有至少 $`r+1`$ 个可用的偶数，强迫 $`P=0`$。

若 $`f=t^q h`$，其中 $`h`$ 为 $`r`$ 次齐次多项式，将中心差分按 $`d`$ 提取系数，应用插值引理和关于 0、1 的两次反射。由 [FourReflectTransfer.lean](Research/FourReflectTransfer.lean) 的 **width_all**，只要 $`[y^j]h(t,x,y)`$ 不恒为零，就有 $`q+3j\le 3r+6`$。取最大的 $`t`$ 公因子后，$`h(0,1,y)`$ 非零。它的反演、反射和三个额外的根给出 $`3\deg_y h(0,1,y)\ge2r+3`$，故 $`q\le r+3`$。把 $`F`$ 中的 $`t`$ 算入 $`q`$，[FourReflectQuotient.lean](Research/FourReflectQuotient.lean) 的 **vanishing** 得出

```math
 T^a\mid g,\quad 2a\gt k+7\quad\Longrightarrow\quad g=0.
```

### 最高次系数的交换与对角线重数

设 $`f\ne0`$，$`p=\deg_y f`$，$`H(t,x)=[y^p]f(t,x,y)`$。镜像反对称性迫使 $`p`$ 为奇数，并确定下一项

```math
 [y^{p-1}]f=-\tfrac p2 xH.
```

[FourReflectLeading.lean](Research/FourReflectLeading.lean) 的 **leading_eq** 和 **transpose_eq** 证明，从六项关系提取 $`d^{p-1}`$ 后所得的二元方程对 $`H(t,x)`$ 和 $`H(x,t)`$ 都成立。因此 [FourReflectTransverse.lean](Research/FourReflectTransverse.lean) 中的插值和反射也可作用于 $`x`$ 方向。若 $`g=V^b h`$ 非零，则 $`f`$ 含 $`x^{2b+1}`$，且 $`p\ge4b+9`$。[FourReflectDelta.lean](Research/FourReflectDelta.lean) 的 **vanishingV** 由此得到

```math
 V^b\mid g,\quad 10b\gt 3k+7\quad\Longrightarrow\quad g=0.
```

还可对任意非零解考察 $`S(t,x)=H(t,x)+H(x,t)`$。[FourReflectPair.lean](Research/FourReflectPair.lean) 将二元方程化为

```math
 x\big((x+t)S(x,x-t)+(x-t)S(x,x+t)\big)
 =t\big((x+t)S(t,x-t)+(x-t)S(t,x+t)-2xS(t,x)\big).
```

若 $`t^q\mid S(t,x)`$，右边在 $`t=0`$ 至少有 $`q+3`$ 重零点。左边涉及两项之和。交换对称性使 $`S(x,x+t)`$ 的首个非零法向系数只能出现在偶次，此时两项相加不会抵消。[FourReflectDiagonal.lean](Research/FourReflectDiagonal.lean) 的 **diagonal_gain** 由此推出 $`t^{q+3}\mid S(x,x+t)`$。再用奇性和交换对称性，两坐标轴的重数至少是 $`q`$，两条对角线的重数至少是 $`q+3`$。[FourReflectMirror.lean](Research/FourReflectMirror.lean) 的 **mirror_top** 因而给出

```math
 S=0\quad\text{或}\quad 4q+6\le D-p .
```

总能取 $`q=1`$，故对角线上至少四重消失。若 $`D-p \lt 10`$，则 $`H`$ 必须反对称。这仍允许 $`H\ne0`$。

### 两个方向同时消元

[FourReflectSeparate.lean](Research/FourReflectSeparate.lean) 的 **separate** 证明更强的结论。若 $`2a\gt k+7,\ 10b\gt 3k+7`$，并且存在分解

```math
 g=g_T+g_V,\qquad T^a\mid g_T,\qquad V^b\mid g_V,
```

其中两项都是同次数的不变多项式，则 $`g=0`$。只要求总和满足六项关系。证明利用

```math
 \deg_y(Fg_T)\le 2(k-a)+12 \lt 4b+9 \le \deg_y(Fg_V)
```

排除 $`g_V\ne0`$ 的情况。这里第一项可能为零，此时直接使用第二项的最高次系数。否则由于严格的次数间隔，$`Fg`$ 与 $`Fg_V`$ 的最高次系数完全相同，故能将总和的二元方程与第二项的 $`x`$ 因子结合。剩下的 $`g_T`$ 再由首变量的消元定理排除。

取 $`a=\lfloor(k+7)/2\rfloor+1,\ b=\lfloor(3k+7)/10\rfloor+1`$。[FourReflectStrip.lean](Research/FourReflectStrip.lean) 和 [FourReflectBlock.lean](Research/FourReflectBlock.lean) 证明，若 $`c_{ij}`$ 在 $`B_k`$ 内全为零，就能构造上述分解。关键是每次剥去 $`V^j`$ 后，$`x=1`$ 上的 $`y^{2j}`$ 系数恰为商在 $`y=0`$ 处的值。再沿 $`T`$ 方向依次取出常数项并除以 $`t^2`$。归纳只在符号次数上进行，不依赖新增的有限次数证书。

[FourReflectCriterion.lean](Research/FourReflectCriterion.lean) 给出 **NoResidue k** 与 **CoefficientTest k** 的等价。由 [FourIsoAudit.lean](Research/FourIsoAudit.lean) 的 **linear_failure_reflection**，若全权重同构失败而所有剩余的 **TailTest** 成立，则存在同一个 $`k\ge25`$ 和非零 $`g`$，同时通过已有的椭球、联合收缩、边界、三角区测试与上述最高次系数限制，且 $`B_k`$ 内至少有一个非零系数。**linear_of_tail_and_reflection** 允许只对这些候选解证明低阶系数消失。

原猜想的表述可参见 [Conjecture 3.3](https://arxiv.org/pdf/1708.07210#page=5)，相关消失猜想见 [Conjecture 4.4](https://arxiv.org/pdf/1710.06135#page=11)。本节引理在项目内独立证明，不把这些猜想作为公理。

## 首个非零层与混合系数消元

本节的结论对任意次数给出，不扩大逐次验算的范围。仍取 $`T=t^2,\ U=x^2-xy+y^2,\ V=(xy(x-y))^2`$。对于 $`g`$ 同时假设 **Grade k g** 和 **Residue g**，后者包括六项方程。下文用 $`c_{ij}`$ 表示上一节定义的原始读数。

### 首个非零层的方程

把 $`i+3j\le k`$ 的读数按 $`m=i+j`$ 分层。假设第 $`m`$ 层以前的读数全为零，即 **Before k m g**，其中 $`m\le k`$。[FourLayerModes.lean](Research/FourLayerModes.lean) 通过依次取 $`t=0`$、除以 $`T`$ 以及提取 $`V`$ 因子，证明此时 $`g`$ 可用 $`i+j\ge m`$ 的不变式单项式 $`T^i U^{k-i-3j} V^j`$ 表示。[FourLayerBand.lean](Research/FourLayerBand.lean) 得到

```math
 H_m(t,x)=[y^{2(k-m)+9}](Fg)
 =-2tx(t^2-x^2)\sum_{i+j=m} t^{2i}x^{2j}c_{ij}.
```

更高的 $`y`$ 次幂全消失。同层中 $`i+3j\gt k`$ 的项也为零。[FourLayerLaws.lean](Research/FourLayerLaws.lean) 把上一节的二元方程和反射约束同时传到 $`H_m`$。[FourLayerMoment.lean](Research/FourLayerMoment.lean) 提取对角线法向的二次项，得到

```math
 \sum_{i+j=m}(j-i)c_{ij}=0.
```

若该层只有一个非对角位置未确定，其他非对角位置全为零，这一个也必为零。

### 四条直线的次数下界再提高四次

令 $`S(t,x)=H_m(t,x)+H_m(x,t)`$，$`r=2m+4`$。若奇数 $`q`$ 满足 $`t^q\mid S`$，则

```math
 \boxed{\ S=0\quad\text{或}\quad 4q+10\le r\ } .
```

[FourLayerStrict.lean](Research/FourLayerStrict.lean) 的 **strict_four** 对所有满足该二元方程、两变量分别为奇函数的偶次齐次二元多项式均成立。

旧下界为 $`4q+6`$。在 $`r=4q+6+2e,\ e=0,1`$ 时，[FourLayerEdge.lean](Research/FourLayerEdge.lean) 的 **rigid** 证明唯一可能的形式为

```math
 S(t,x)=C(tx)^q(x^2-t^2)^{q+3}(t^2+x^2)^e.
```

取 $`C=[t^q]S(t,1)`$ 后，减去右边，余项的两条坐标轴零点重数均增至至少 $`q+2`$，两条对角线仍至少有 $`q+3`$ 重零点。四条直线的总重数已超过 $`r`$，所以余项为零。

将二元方程代入 $`(1,2)`$ 得 $`10S(1,2)+2S(2,3)=S(1,3)`$。若 $`C\ne0`$，就要求

```math
 270\cdot6^q5^e+250\cdot30^q13^e=512\cdot24^q10^e.
```

[FourLayerUneven.lean](Research/FourLayerUneven.lean) 证明，当 $`q\ge5`$ 时左边第二项已严格大于右边，而 $`q=1,3`$ 直接代入也不成立。因此两种余项全部排除。

由 [FourLayerOuter.lean](Research/FourLayerOuter.lean) 的 **strong_outer**，在第 $`m`$ 层只须核对 $`4i+5\le m`$ 的交换等式 $`c_{i,m-i}=c_{m-i,i}`$，就能推出整层交换对称。特别地，首个非零层若在 $`m\le4`$，它自动对称。对称仍允许该层非零。

### 可以只保留哪些读数

[FourLayerSites.lean](Research/FourLayerSites.lean) 把交换对称与 [FourLayerDual.lean](Research/FourLayerDual.lean) 的两个方向消元结合起来。在 $`i+3j\le k,\ 3m\le2k+7,\ m=i+j`$ 的位置中，按下表从上到下取第一个适用条件。

| 所在层 | 保留位置的条件 |
| --- | --- |
| $`k+5 \lt 2m`$ | $`i\le3j+7`$ |
| $`3k+7 \lt 10m`$ 且 $`5m+7 \lt 2k`$ | $`j\le3i+7`$ |
| 其余 | $`i\le j`$ 或 $`3j+4 \lt i`$ |

这些位置构成 **Site k**，全部落在旧集合 $`B_k`$ 内。由 **sparse_detect** 和 **sparse_unique**，这些系数若全为零，解就为零。两个解在这些位置相等也必然相同。$`k=25`$ 时按定义计数，原有 108 个位置，当前保留 62 个，其中前四层占 6 个。尚未证明这 62 个读数自动消失。

### 从六项方程直接消元

[FourLayerOrigin.lean](Research/FourLayerOrigin.lean) 的 **first_relation** 不要求前层消失。对每个 $`k\ge1`$，取六项方程在 $`(b,c)=(1,2)`$ 处的 $`d^{2k+6}`$ 项，得到

```math
 6(c_{01}-c_{10})=(4k^2+7k+24)c_{00}.
```

因此 $`c_{00}=0`$ 等价于 $`c_{01}=c_{10}`$。应用上一小节的强交换引理到 $`m=1`$ 已要求 $`c_{00}=0`$，所以这里还需要独立的论证。

定义扣除同一行纯 $`U`$ 幂贡献后的混合读数

```math
 D_{ij}=c_{ij}-c_{i0}[y^{2j}](1-y+y^2)^{k-i}.
```

对 $`k\ge4`$，若 $`j\gt 0,\ i+j \lt 4`$ 的六个 $`D_{ij}`$ 都为零，[FourLayerBridge.lean](Research/FourLayerBridge.lean) 的 **four_zero** 证明 $`i+j \lt 4,\ i+3j\le k`$ 的原始读数都为零。对于 $`k\ge25`$，这给出十个系数同时消失。更高层可以有任意项。

证明从 $`g`$ 中减去 $`\sum_{i=0}^3 c_{i0}T^i U^{k-i}`$。[FourLayerProject.lean](Research/FourLayerProject.lean) 证明，余项不会影响下面四个读数。在 $`(1,2)`$ 取 $`d^{2k+6},d^{2k+4},d^{2k+2}`$ 的系数，在 $`(1,3)`$ 取 $`d^{2k+2}`$ 的系数。四个读数都乘以 5。[FourLayerDiff.lean](Research/FourLayerDiff.lean) 和 [FourLayerColumn.lean](Research/FourLayerColumn.lean) 证明，把参数写成 $`n=k-3`$ 后，四个基函数对应的每个矩阵元的八阶差分恒为零。[FourLayerCode.lean](Research/FourLayerCode.lean) 通过精确整数插值核对八个初值，继而得到对全部 $`n`$ 成立的恒等式。[FourLayerInvert.lean](Research/FourLayerInvert.lean) 在消去后三个未知量时，首个未知量的系数为

```math
 4800(2k+7)(2k+5)(2k+3)^2
 (10k^6+45k^5+678k^4+5647k^3+41432k^2+134252k+122064).
```

此式严格为正，其余三个未知量可依次解出。整个论证只验证固定大小的恒等式，无须逐个齐次次数构造秩证书。

### 只用混合系数判零与局部收缩

[FourLayerMixed.lean](Research/FourLayerMixed.lean) 的 **mixed_detect** 对所有 $`k\ge9`$ 证明

```math
 \left(\forall\, i,j\in\mathbb N,\quad j\gt 0,\quad i+3j\le k,\quad 3(i+j)\le 2k+7,\quad i\le3j+7
       \ \Longrightarrow\ D_{ij}=0\right)\ \Longrightarrow\ g=0.
```

这里 $`i,j`$ 均取非负整数。前四层用上述消元。若首个非零层满足 $`m\ge4`$，对该层的 $`j\gt 0`$ 有 $`D_{ij}=c_{ij}`$，因为相同行的 $`c_{i0}`$ 已在前层消失。沿 $`t`$ 的反射界与一阶矩等式排除剩余的可能性。

特别地，所有形如 $`\sum_{i=0}^k a_i T^iU^{k-i}`$ 的解都为零。[FourLayerCriterion.lean](Research/FourLayerCriterion.lean) 的 **no_TU_all** 把 $`k\ge9`$ 的统一推导与已有的低次判零合并，覆盖所有 $`k`$。非零解必须真正依赖 $`V`$。

[FourLayerLevel.lean](Research/FourLayerLevel.lean) 和 [FourLayerJoint.lean](Research/FourLayerJoint.lean) 还给出这种依赖在收缩弧端点附近的表现。令 $`M`$ 是 $`|t|,|x|,|y|\le1`$ 实立方体上 $`|g|`$ 的最大值。由脊线关系 $`g(2,1,0)=g(0,1,-1)`$，有 $`|g(2,1,0)|\le M`$。若 $`g\ne0`$ 且 $`k\ge9`$，对每个 $`L\gt M,\ \varepsilon\gt 0`$，均存在 $`2 \lt t \lt 2+\varepsilon,\ 0 \lt y \lt \min(1,\varepsilon)`$，使

```math
 P=(1,1/t,y/t),\qquad Q=(1,\sqrt{1-y+y^2}/t,0),\qquad
 g(P)\ne g(Q),\qquad
 \max(|g(P)|,|g(Q)|)\lt L/t^{2k}\lt L/4^k.
```

两点的 $`T,U`$ 相同，$`V(P)\gt 0,\ V(Q)=0`$。若某个开矩形中两点的值总相等，按 $`t,y`$ 依次应用一元多项式恒等原理，就会得到全部所需的 $`D_{ij}=0`$。这里的严格上界尚不能推出相等，邻域半径也没有与 $`k`$ 无关的下界。

### 连接原矩阵命题

[FourLayerCriterion.lean](Research/FourLayerCriterion.lean) 中的 **noResidue_iff_sparse**、**noResidue_iff_layers**、**noResidue_iff_mixed** 分别给出原始稀疏读数、前四层混合读数加其余稀疏读数、纯混合读数的判零等价。三者在 $`k\ge25`$ 都适用。

[FourIsoAudit.lean](Research/FourIsoAudit.lean) 的 **linear_failure_layer** 证明，若全权重矩阵同构失败，则有 $`n\ge49`$ 的 **TailTest** 失败，或存在同一个 $`k\ge25`$ 和非零 $`g`$，满足 **LayerTests** 且不满足 **Combined**。后一分支同时保留六项方程、双重反射、首层矩等式、混合系数非零、边界和局部收缩变化条件。**linear_of_tail_and_local_layers** 允许只对这些受限候选解证明 **Combined**。

## 混合系数与有限取样的界限

下文中 $`g`$ 的齐次次数为 $`2k`$，矩阵权重仍记为 $`N=2n+12`$。本节不增加逐次秩证书。

### 用不变式展开分离混合系数

[FourJetExpansion.lean](Research/FourJetExpansion.lean) 和 [FourJetHomogeneous.lean](Research/FourJetHomogeneous.lean) 给出双向表示

```math
 g=\sum_{i+3j\le k} A_{ij}T^iU^{k-i-3j}V^j,\qquad
 T=t^2,\quad U=x^2-xy+y^2,\quad V=(xy(x-y))^2 .
```

记 $`m=i+j`$ 为层号。原始读数 $`c_{ij}=[y^{2j}][t^{2i}]g(t,1,y)`$ 一般不同于 $`A_{ij}`$。**before_iff** 证明两种坐标中前 $`m`$ 层同时消失等价。若更低层已消失，第 $`m`$ 层的两种读数才可直接等同。**same_low** 还证明，两个多项式在前 $`m`$ 层的原始读数相同，则这几层的不变式系数也相同。

### 从十六个六项方程读数恢复首项

取 $`r=k-9`$，暂设 $`k\ge9`$。用 [FourCrownProbe.lean](Research/FourCrownProbe.lean) 的 **test** 表示原六项和的 8 倍。在 $`(b,c)=(1,z)`$ 处读取

```math
 1135134000 [d^{2(k-m)+8}]\,\mathrm{test}(Fg,1,z,d),\qquad
 1\le m\le7,\qquad 2\le z\le 1+\lfloor (m+1)/2\rfloor .
```

每层分别有 $`1,1,2,2,3,3,4`$ 个读数，共 16 个。[FourJetSignal.lean](Research/FourJetSignal.lean) 证明 $`i+j\ge8`$ 的项对它们没有贡献。选出以下 16 列

```math
 (i,0)\ (0\le i\le7),\qquad (i,1)\ (0\le i\le6),\qquad (0,2).
```

[FourJetSlope.lean](Research/FourJetSlope.lean) 到 [FourJetCode.lean](Research/FourJetCode.lean) 证明所选矩阵元对 $`r`$ 的十六阶差分恒为零。于是 $`r=0,\ldots,15`$ 的初值能确定对所有 $`r`$ 成立的多项式。初值用 $`2^{300}`$ 为进位基数，先证明展开系数绝对值之和不超过 $`2^{264}`$，再读出带符号的整数系数。[FourJetMatrix.lean](Research/FourJetMatrix.lean) 和 [FourJetInvert.lean](Research/FourJetInvert.lean) 核对矩阵和整系数多项式行组合。消元后的主元均有正的常数项和非负的系数，故对所有 $`r\ge0`$ 可逆。可用带有 python-flint 的 Python 在此目录运行 `python -B scripts/jet.py`，直接在 $`\mathbb Z[d]`$ 展开 48 项并独立复算[系数表](scripts/jet.py)。Lean 证明不调用脚本。

[FourJetOrigin.lean](Research/FourJetOrigin.lean) 的 **recovery** 给出

```math
 D(r)A_{00}+\mathcal L_r(A)=0,\qquad D(r)\ne0.
```

这里 $`D`$ 是第一个主元，$`\mathcal L_r`$ 是先去掉选出的 16 列，再按 [FourJetPivotA.lean](Research/FourJetPivotA.lean) 的 **comb0** 合并读数得到的线性泛函。它只涉及 $`i+j \lt 8,\ j\ge2,\ (i,j)\ne(0,2)`$ 内的至多 20 个系数。

当 $`k\ge21`$ 时，第七层全部在支撑内。[FourJetTop.lean](Research/FourJetTop.lean) 的 **swap** 证明在这一层交换 $`i,j`$ 后，两列互为相反数。令 $`\widetilde A`$ 仅在第七层扣去 $`A_{\min(i,j),\max(i,j)}`$。[FourJetTrim.lean](Research/FourJetTrim.lean) 的 **origin16**、**iff16** 给出

```math
 D(r)c_{00}+\mathcal L_r(\widetilde A)=0,\qquad
 \boxed{c_{01}=c_{10}\ \Longleftrightarrow\ \mathcal L_r(\widetilde A)=0}.
```

右侧只用下列 16 个量，不含 $`c_{00},c_{01},c_{10}`$

```math
 \{A_{ij}:i+j\lt 7,\ j\ge2,\ (i,j)\ne(0,2)\},\qquad
 A_{52}-A_{25},\quad A_{43}-A_{34}.
```

前一组有 14 个量。若这 16 个量分别为零，**seven_layers** 还推出所有 $`i+j \lt 7`$ 的读数均为零，且第七层交换对称。只要求线性组合为零是更弱的条件。

[FourJetFreeColumn.lean](Research/FourJetFreeColumn.lean) 的 **factor_ne** 证明 $`A_{12}`$ 在这条等式中的系数 $`E(r)`$ 对所有 $`r\ge0`$ 都非零。令 $`C`$ 为在 $`\widetilde A`$ 中将 $`A_{12}`$ 置零所得的数组。[FourJetEquality.lean](Research/FourJetEquality.lean) 的 **mixed12**、**iff_mixed12** 得出

```math
 c_{01}=c_{10}\quad\Longleftrightarrow\quad
 A_{12}=-\mathcal L_r(C)/E(r).
```

这给出了不预设首项消失的等价目标。右边的相等关系仍需证明。

### 统一排除含一次 V 和特定二次 V 的解

[FourJetDetect.lean](Research/FourJetDetect.lean) 的 **no_thin** 对所有 $`k`$ 成立。若解可写作

```math
 g=A(T,U)+V B(T,U)+aV^2U^{k-6},
```

则 $`g=0`$。其中 $`A,B`$ 分别齐次为 $`k,k-3`$ 次，$`a`$ 为常数，次数不够的项省略。因而任何非零解必须含 $`T^iV^j`$ 中 $`j\ge2`$ 且 $`(i,j)\ne(0,2)`$ 的项。这个结论覆盖所有次数，但限制了多项式的形状。

更精确地，$`k\ge9`$ 时只需证明以下两组 $`A_{ij}`$ 为零。

* $`i+j \lt 8,\ i+3j\le k,\ j\ge2,\ (i,j)\ne(0,2)`$。
* $`i+j\ge8,\ i+3j\le k,\ j\ge2,\ 3(i+j)\le2k+7,\ i\le3j+7`$。

第一组消失时，**eight_layers** 通过 16 列消元使前八层全部消失。假如首个非零层在 $`8\le m\le11`$，[FourJetLate.lean](Research/FourJetLate.lean) 把一阶矩和二元方程在 $`(1,2)`$ 的取值联立，解出仅剩的两项。对于 $`m\ge12`$，沿 $`t`$ 的反射界直接覆盖这两项。这就证明了 **detect**。

也可在第八层及以后继续使用原始稀疏读数 **Site**。[FourJetCriterion.lean](Research/FourJetCriterion.lean) 的 **Short** 在 $`k=25`$ 时保留 20 个不变式系数和 39 个原始读数，共 59 个。此前 **Site** 用 62 个原始读数。这是充分判据所需的数目，尚未证明这些量必为零。

### 同一条收缩弧上的三点限制

在 $`U=1`$ 上取 $`X(y)=1/\sqrt{1-y+y^2}`$、$`Y(y)=yX(y)`$，令 $`w(y)=V(X(y),Y(y))`$。[FourJetCurve.lean](Research/FourJetCurve.lean) 的 **local_zero** 证明，若在 $`2 \lt t \lt 2+\delta,\ 0 \lt y \lt \delta`$ 上有

```math
 g(t,X(y),Y(y))=a(t)+b(t)w(y)+c\,w(y)^2
```

且 $`c`$ 为常数，则解为零。证明先用介值定理在 $`w`$ 方向得到开区间，再两次使用多项式恒等原理。

由 **local_bend**，对任何非零解、任何 $`L\gt M,\ \varepsilon\gt 0`$，存在 $`0 \lt \delta\le\varepsilon`$，使同一个邻域满足以下两项条件。其一，对每个常数 $`c`$ 都存在同一个 $`t`$ 下的三个样本，参数为 $`0,x,y`$，使扣除 $`c\,w^2`$ 后的值不满足关于 $`w`$ 的同一条仿射关系。其二，对邻域内所有 $`2 \lt t \lt 2+\delta,\ 0\le y \lt \delta`$ 有

```math
 |g(1,X(y)/t,Y(y)/t)|\lt L/t^{2k}\lt L/4^k .
```

这里 $`M`$ 为商多项式在实立方体上的最大模。这个局部条件记作 **ArcTest**。

### 为什么首项等式仍不能从局部读数推出

[FourJetComplete.lean](Research/FourJetComplete.lean) 的 **complete** 证明，任选其余系数后，选出的 16 个系数有唯一的补法，能使全部 16 个读数为零。[FourJetFreedom.lean](Research/FourJetFreedom.lean) 的 **free_origin** 还证明，允许额外调整 $`A_{12}`$ 后，$`A_{00}`$ 可取任意复数。令 $`A_{00}=1`$ 就得到 $`c_{01}\ne c_{10}`$，即使除 $`A_{12}`$ 之外的未选混合项全为零。

在配对面 $`t=x+y`$ 上，

```math
 4U^3=27V+9TU^2-6T^2U+T^3 .
```

[FourJetRidge.lean](Research/FourJetRidge.lean) 的 **ridge_extension** 证明，只要 $`k\ge3m`$，就能保持 $`i+j \lt m`$ 的所有 $`A_{ij}`$ 不变，同时令 $`g(x+y,x,y)=0`$ 对所有 $`x,y`$ 成立。每次用上式换掉一个 $`U^3`$，右边每项的层号都至少增加一。再用 [FourJetInterpolate.lean](Research/FourJetInterpolate.lean) 的 **adjust** 控制配对面以外的若干点。校正项含 $`T^m`$ 和因子 $`(T-U)^2(4U-T)-27V`$，因而不改变低层和配对面。

[FourJetLimit.lean](Research/FourJetLimit.lean) 的 **PartialTests** 精确列出所保留的条件，包括齐次不变性、16 个系数方程、完整配对等式、符号关系 $`3g_{341}+g_{132}=0`$、不属于上述已排除的形式，以及同一个最大值下的 **JointSmall**、**ArcSmall**、**ArcTest**。**solution_tests** 证明任何 $`k\ge24`$ 的非零真解均满足这些条件。**insufficient** 证明对每个 $`k\ge24`$ 都有通过这些检验的多项式，满足 $`c_{00}=1,\ c_{01}\ne c_{10}`$，且违反完整六项方程。具体而言，记 $`g_{abc}=g(a,b,-c)`$，[FourJetRays.lean](Research/FourJetRays.lean) 中的例子使

```math
 308g_{251}=250g_{142}+20g_{231}-64g_{132}-90g_{342}
```

的左边为 0，右边为 250。这些例子只说明所列必要条件的局限，并非原猜想的反例。

### 任意有限个额外取样的必要下界

[FourJetRealize.lean](Research/FourJetRealize.lean) 的 **any_samples** 允许任意指定 $`s`$ 个复三元组 $`(b,c,d)`$，并任意指定所有 $`i+j \lt m`$ 的原始读数。只要

```math
 k\ge 3m+48s,\qquad k\ge14+96s ,
```

就存在一个 $`2k`$ 次齐次不变多项式，实现这些读数，在配对面上恒零，在指定的 $`s`$ 个点上六项和均为零，但完整六项和不恒为零。这里的指定值只针对原始读数，未要求它们通过 16 个系数方程。

证明分为三步。

1. [FourJetPoints.lean](Research/FourJetPoints.lean) 将每个六项方程点值展开为 48 项。令 $`P`$ 为配对面因子乘上每个非轴取值点 $`p`$ 对应的 $`U(p)T-T(p)U`$。当 $`T(p)=0`$ 时，$`F`$ 已经为零。得到 $`P(0,1,0)\ne0`$，且 $`FP`$ 在全部这些取值点为零。
2. [FourJetUnit.lean](Research/FourJetUnit.lean) 的 **unit_lift** 按 $`i+j`$ 及 $`i`$ 依次消元。乘以 $`P`$ 后，每个校正项在所需位置的系数都乘以同一个非零数 $`P(0,1,0)`$，并保持之前的读数不变。
3. 令 $`\deg P=2d,\ a=k-d`$。[FourJetPerturb.lean](Research/FourJetPerturb.lean) 使用原有的双重反射定理。当 $`a\gt d+7`$ 时，$`PT^a`$ 若为真解，就会迫使 $`P(0,1,0)=0`$。所以从构造的多项式中减去 $`PT^a`$ 之前和之后至少有一个不是真解。两者保持相同的低层和指定的零点。

[FourJetFinite.lean](Research/FourJetFinite.lean) 的 **finite_obstruction** 再加入三个取值方向，利用配对面控制第四个方向，并采用已构造的前八层数据。于是对任意 $`s`$ 个取样点，若 $`k\ge27+96s`$，则仍有多项式同时满足 **PartialTests**、这 $`s`$ 个点上的六项方程、$`c_{00}=1`$ 和 $`c_{01}\ne c_{10}`$，并且不满足 **Residue**。因此 **necessary_samples** 给出必要条件

```math
 \boxed{\quad k\lt 27+96s\quad}
```

适用范围是只从 **PartialTests** 和额外 $`s`$ 个六项和的点值推出首项等式的论证。常数来自未去重的 48 项展开，未主张最优。这个界没有排除更高层的整组系数恒等式、其他全局反射约束或来自矩阵行的额外限制。

### 矩阵同构入口

[FourJetCriterion.lean](Research/FourJetCriterion.lean) 的 **noResidue_iff_jets** 证明 $`k\ge9`$ 时 **JetTest** 与 **NoResidue** 等价。[FourIsoAudit.lean](Research/FourIsoAudit.lean) 的 **linear_failure_jet** 证明全权重同构若失败，则有 $`n\ge49`$ 的 **TailTest** 失败，或出现同一个 $`k\ge25`$ 的候选解，满足 **JetTests** 而不满足 **Short**。这里 **JetTests** 保留完整六项方程、双重反射和原有的联合收缩条件，强于上面的 **PartialTests**。**linear_of_tail_and_jets** 和 **linear_of_tail_and_short** 分别给出两条充分路线。

## 尚需解决

沿 **linear_of_tail_and_jets** 的充分路线，仍需证明每个 $`n\ge49`$ 的 **TailTest**，以及每个 $`k\ge25`$ 的 **JetTest**。后者等价于 **NoResidue**。对完整六项方程的解，尚未独立证明 $`c_{01}=c_{10}`$。即使先证出这个等式，还需控制其余层。优先研究随 $`k`$ 变化的整层系数方程如何约束 $`A_{12}`$ 与更高混合项。固定数量的附加点值对上述 **PartialTests** 不够。齐次判零足以推出 **DoubleTest**，未知每个三元解是否都能来自原始矩阵行。原矩阵的有限权重检查范围仍为 $`N\le109`$ 和全部奇权重。

此外还可以直接研究原先的维数界。

`TasakaSpec.linear_iff_corner` 将全权重同构等价地化为

```math
  \operatorname{skewRank}(n)\le K-\operatorname{combinedRank}(n)\qquad(n\ge49).
```

这里用的是联合读数限制在右核上的实际秩。尚需控制第三个面的不对称、首位或第二位更大的情况，或直接证明剩余的维数界。
