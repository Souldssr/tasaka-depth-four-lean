# Tasaka 映射在深度四的 Lean 证明

**中文** · [English](README.en.md) · [证明 PDF](output/pdf/Proof.zh.pdf) · [独立命题](FourStatement.lean) · [复验报告](review/README.md) · [Apache-2.0 许可证](LICENSE)

**对每个权重，Tasaka 映射均为单射。** 对全部奇权重和 $`N\le 109`$，还证明了同构。首个未覆盖的权重是 **110**。本项目尚未证明全权重满射性或 Brown 深度四矩阵的精确秩。

在有理数域上，用 $`\pi(P)`$ 表示多项式的系数行，左核由满足 $`vE=0`$ 的行组成。研究的映射为

```math
\eta_{N,4}\colon W_{N,4}\longrightarrow\ker_L E_{N,4},
\qquad P\longmapsto\pi(P)(E_{N,4}-I).
```

下标是总和为 $`N`$ 的有序奇数四元组，每一项至少为 3。空间 $`W_{N,4}`$ 中的单项式指数为各下标减一，并满足周期关系

```math
P(x,y,z,w)=P(y-x,y,z,w)-P(y-x,x,z,w).
```

单射意味着每个像唯一确定原多项式。未决的满射问题是左核中的每一行能否都写成这种像。[Li 猜想 5.3 与命题 5.4](https://arxiv.org/pdf/1710.06135#page=15)和 [Dietze 等人式 (3.1)、猜想 3.3](https://arxiv.org/pdf/1708.07210#page=5)给出了相应的文献背景。

## 从哪里开始

| 想核对的结论 | Lean 声明 | 入口 |
|---|---|---|
| 原多项式版本的良定义性和全权重单射 | `TasakaSpec.solved : TasakaSpec.Claim` | [定义](FourStatement.lean) · [证明](FourAudit.lean) |
| 三个相邻周期子空间的交 | `TasakaFour.middle_intersection` | [FourIntersection](FourIntersection.lean) |
| 每个偶权重 $`N\ge18`$ 的显式非零例子 | `TasakaSpec.Example.nonzero` | [Nonzero](examples/Nonzero.lean) |
| 已覆盖权重内每一行的原像存在且唯一 | `TasakaSpec.checked` | [同构定义](Research/FourIsoStatement.lean) · [证明](Research/FourChecked.lean) |
| 剩余问题的两项等价检验 | `TasakaSpec.linear_iff_split` | [FourIsoAudit](Research/FourIsoAudit.lean) |
| 三元商多项式次数低于 50 的齐次分量消失 | `order_fifty` | [FourWallCriterion](Research/FourWallCriterion.lean) |

`Claim` 和 `LinearClaim` 是不同命题。后一项要求全权重同构。表中 50 指另一条证明路线中的多项式次数，与矩阵权重 110 分属两个问题。

**一个可手算的例子**　取 $`N=18`$ 和 $`P=x^2y^2(x^2-y^2)^3z^2w^2`$。像在 $`(9,3,3,3)`$ 处的系数为 $`27-3\cdot15+3\cdot6-1=-1`$。该权重有 20 个下标，矩阵秩为 19，左核和周期空间均为一维。[整数消元脚本](review/small.py)直接由定义核对这些数值。

## 快速复验

先用 Python 3.10 或更高版本运行三组独立算术检验。仅用标准库，Windows 可将 `python3` 换成 `python.exe`。

```sh
python3 -B review/small.py
python3 -B quickcheck.py
python3 -B scripts/crown.py
```

安装 Git 和 [elan](https://github.com/leanprover/elan) 后，在仓库根目录执行下列命令。首次获取工具链和 mathlib 缓存需要联网。

```sh
lake exe cache get
lake build
lake env python3 -B review/audit.py
```

默认编译深度三依赖和单射证明，共 149 个库模块。检查脚本另行编译原命题、交空间、使用示例和调用方测试。完整构建还包括 719 个研究模块。[自动验证](.github/workflows/verify.yml)将完整构建设为手动选项。

本版已在本地完成 **868 个模块的干净构建**和 [Lean 空内核重放](verification/fresh.txt)，分别用时约 3 小时 20 分和 3 小时 26 分。另由 [Nanoda](verification/nanoda-core.txt) 独立检查 `FourAudit` 的 17 个核心声明及其依赖，共 62,439 个声明。Nanoda 的验证范围仅限核心。详见[运行记录](verification.txt)和[复验指南](VERIFICATION.md)。Windows 用户可用 [Verify.ps1](Verify.ps1) 运行隔离复验。

```lean
import FourAudit
import FourIntersection

example : TasakaSpec.Claim := TasakaSpec.solved
#print axioms TasakaSpec.solved
#print axioms TasakaFour.middle_intersection
```

## 为什么有限证书能处理所有权重

证明把零核问题转成四变量消失问题。两类代换和圆盘上的 Poisson 估计把一组分区上界同时乘以 $`127/128`$。证书核对的是 $`60^3=216\,000`$ 组相对角度区间。每一组都有覆盖连续区间的估计，次数始终任意。反复收缩使多项式恒为零。另有一组[有限权重证书](Research/Weights)用于同构问题，其覆盖范围有明确上限。

- [中文证明](Proof.zh.md) · [English proof outline](Proof.en.md) · [贡献与文献](CONTRIBUTIONS.md)
- [阶段报告 PDF](output/pdf/Tasaka-depth-four-stage.zh.pdf) · [同构研究摘要](Status.zh.md) · [详细推导](Progress.zh.md) · [开放问题](OPEN_PROBLEMS.md)
- [全部模块](verification/modules.tsv) · [全库公理表](verification/axioms.tsv) · [同构总入口声明](verification/declarations.tsv) · [文件校验清单](SHA256SUMS)

## 来源与引用

| 文献位置 | 与本项目的关系 |
|---|---|
| K. Tasaka，[原文 §3.3、定理 3.6](https://arxiv.org/pdf/1402.3391v7#page=16)与 [2019 年勘误，期刊第 219 页](https://doi.org/10.2206/kyushujm.73.219) | 勘误指出原单射证明有误，修订后的定理保留映射的良定义性。这里独立证明深度四的良定义性和单射性。 |
| J. Li，[猜想 5.3、命题 5.4，第 15 页](https://arxiv.org/pdf/1710.06135v4#page=15) | 命题 5.4 给出深度三单射性。[主定理](FourAudit.lean)解决猜想 5.3 的深度四情形。 |
| C. Dietze、C. Manai、C. Nöbel、F. Wagner，[式 (3.1) 与猜想 3.3，第 5 页](https://arxiv.org/pdf/1708.07210v2#page=5) | 这里采用该文的行向量约定。猜想 3.3 要求同构，深度四的全权重满射性[仍然开放](OPEN_PROBLEMS.md)。 |

**代码来源。** [Deps](Deps) 收录 [Brown 深度三仓库的提交 8b25e30](https://github.com/Souldssr/brown-depth-three-lean/tree/8b25e30492a972ffb4e55a508ea86581831b00d2) 中的 57 个源文件，以及本项目的 [Tasaka 深度三同构](Deps/TasakaThree.lean)。复验时无需另行克隆。其他文献、贡献与 AI 辅助范围见[贡献说明](CONTRIBUTIONS.md)。

**如何引用。** 引用[中文证明](Proof.zh.md)或[英文提纲](Proof.en.md)，请用 [BibTeX](CITATIONS.bib) 中的手稿条目并注明定理号。引用 Lean 代码与证书，请用 [CITATION.cff](CITATION.cff) 或软件条目，并附声明名。两种情况都请注明实际使用的提交或版本号。

作者为 [Souldssr](https://github.com/Souldssr)。代码和文档采用 [Apache License 2.0](LICENSE)（`Apache-2.0`）。[GitHub 公式规范与推送前检查](GITHUB_MATH.md)

Copyright 2026 Souldssr
