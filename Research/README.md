# 同构研究 · The isomorphism problem

[项目首页](../README.md) · [English](../README.en.md) · [问题清单 / Open problems](../OPEN_PROBLEMS.md)

本目录包含 **719 个库模块**，与仓库外层的 149 个核心模块共用同一套定义。Lake 将本目录作为 `TasakaFourIso` 的源码根目录，Lean 中直接使用 `import FourIsoAudit`。在仓库根目录执行命令。

This directory is the source root of the `TasakaFourIso` library. Import `FourIsoAudit` directly. Run the commands in the [verification guide](../VERIFICATION.md) from the repository root. The 719 modules here rely on the same 149 core modules that prove injectivity.

## 先核对量词 · Start with the quantifiers

| 问题 / Question | 文件 / Read first | 判断依据 / What to check |
|---|---|---|
| 原像的存在唯一性 / Unique preimages | [FourIsoStatement](FourIsoStatement.lean) | `IsomorphismAt N` 与 `LinearClaim` |
| 已证范围 / Verified range | [FourChecked](FourChecked.lean) | `N ≤ 109 ∨ N % 2 = 1` |
| 未决范围 / Remaining range | [FourIsoAudit](FourIsoAudit.lean) | `linear_iff_remaining` 的条件 `49 ≤ n` |
| 两项检验 / Exact split | [FourDoubleCriterion](FourDoubleCriterion.lean) | `TailTest` 与 `DoubleTest` 必须同时成立 |
| 次数与权重 / Degree and weight | [FourWallCriterion](FourWallCriterion.lean) | `double_of_twenty_five` 只推出 `DoubleTest` |
| 低阶与混合系数 / Coefficients | [FourJetEquality](FourJetEquality.lean) | `iff_mixed12` 是等价式 |
| 取样下界 / Sampling bound | [FourJetFinite](FourJetFinite.lean) | `finite_obstruction` 的例子违反完整方程 |

## 证书 · Certificates

[Weights](Weights) 中有 41 个证书文件。[W028](Weights/W028.lean) 合并了 12 至 28 的偶权重。其后每个文件处理一个偶权重，直至 [W108](Weights/W108.lean)。最后一项使用模 127 的四个块，每块 570 列，给出所需的 2,280 维秩下界。这些大文件由程序生成，Lean 检验其中的整数运算。

There are 41 weight files. The first covers even weights from 12 through 28. Each subsequent file handles one even weight through 108. To inspect the verification logic, start with [FourLieCertificate](FourLieCertificate.lean), [FourBlockCertificate](FourBlockCertificate.lean) and [FourTrimCertificate](FourTrimCertificate.lean). Large witness files can be regenerated outside the checkout by [reproduce.py](../review/reproduce.py).

**查看大文件 / Viewing large files**　GitHub 网页暂不预览从 `W084.lean` 到 `W108.lean` 的 13 份偶权重证书。打开对应文件后选择 **Raw** 即可查看原文，也可下载或克隆仓库。

GitHub limits the inline preview of these 13 certificates. Use **Raw** on the file page or open a local checkout. [View the raw weight-108 certificate](https://raw.githubusercontent.com/Souldssr/tasaka-depth-four-lean/main/Research/Weights/W108.lean).

[中文摘要](../Status.zh.md) · [完整研究笔记](../Progress.zh.md) · [全部模块索引](../verification/modules.tsv) · [声明索引](../verification/declarations.tsv)
