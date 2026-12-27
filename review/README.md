# 复验报告 · Verification report

[中文首页](../README.md) · [English](../README.en.md) · [复验命令 / Commands](../VERIFICATION.md) · [运行记录 / Run record](../verification.txt)

## 核对结论 · What the files claim

**全库干净构建已通过。** 868 个模块从空目录编译，复用的项目目标数为 0。构建用时 12,016.9 秒。所有源码快照、编译对象哈希和模块日志均已与发布目录核对。[完整日志](../verification/build.txt)保留逐模块结果。

| 检查 / Check | 实际覆盖范围 / Coverage | 结果 / Result |
|---|---|---|
| [Lean 空内核重放](../verification/fresh.txt) | `FourIsoAudit` 及其全部传递导入 | 通过，12,339.2 秒 |
| [公理审计](../verification/axioms.tsv) | 全库 3,004 次查询，1,615 个不同声明 | 通过，同名声明的所有报告一致 |
| [Nanoda 独立类型检查](../verification/nanoda-core.txt) | `FourAudit` 的 17 个声明及其依赖，共 62,439 个声明 | 通过，含导出用时 1,065.8 秒 |

Nanoda 全库试跑因内存压力中止。本版仅报告已通过的核心独立复验。**全库的 1,615 个名称是公理查询范围**，其中包含有前提的命题。

Lean replay covered the complete import closure. The independent Nanoda result is limited to the core. A separate library-wide Nanoda attempt was discontinued due to memory pressure. The 1,615 names identify the axiom queries, which serve a different purpose.

请先读 [FourStatement](../FourStatement.lean) 和 [FourIsoStatement](../Research/FourIsoStatement.lean)。前者只导入 mathlib，用有理多项式的代换和取系数定义原命题。后者从同一组定义构造线性同构目标。

- [FourAudit](../FourAudit.lean) 给出 `TasakaSpec.solved : Claim`。对每个权重，像属于左核，且限制映射单射。
- [FourChecked](../Research/FourChecked.lean) 给出 `checked N h : IsomorphismAt N`。前提 `h` 是 `N ≤ 109 ∨ N % 2 = 1`。
- [FourIsoAudit](../Research/FourIsoAudit.lean) 给出等价归约和充分条件。请检查 `linear_iff_split` 和 `linear_of_tail_and_grade` 的完整类型。通过编译不意味着归约中的开放前提也已成立。

Read the domains, the direction of multiplication and the quantifiers in the two specifications first. [Check](Check.lean) states the left-kernel and uniqueness results directly in matrix notation. [CheckIso](CheckIso.lean) instantiates weights 108 and 111 and checks the hypotheses of the remaining reductions. No library file imports the review directory.

## 如何读证据 · Evidence map

| 核查内容 / Test | 记录 / Evidence | 作用 / Interpretation |
|---|---|---|
| 源码范围 / Sources | [modules.tsv](../verification/modules.tsv) | 868 个库模块的文件名、源码 SHA-256、直接导入数与公理查询数 |
| 全库公理 / Axiom sets | [axioms.tsv](../verification/axioms.tsv) | 每个受查声明一行。末列列出所有查询所在的模块及行号，空表 `[]` 表示不依赖公理 |
| 核心 / Core | [FourAudit](../verification/FourAudit.txt) · [FourIntersection](../verification/FourIntersection.txt) | 17 个主入口声明，另有交空间推论 |
| 完整入口 / Extended target | [FourIsoAudit](../verification/FourIsoAudit.txt) · [declarations.tsv](../verification/declarations.tsv) | 1,412 条公理报告，其中 1,260 个名称还列入脚本的必查集合 |
| 后续研究 / Selected reductions | [判零](../verification/FourJetCriterion.txt) · [系数](../verification/FourJetEquality.txt) · [取样](../verification/FourJetFinite.txt) | 记录每条结论所用的公理，具体假设须回到命题类型 |
| 独立算术 / Arithmetic | [小权重和角度](../verification/arithmetic.txt) · [重新生成](../verification/regeneration.txt) | 有理秩与区间算术核对，以及整数表和 41 份权重证书的独立再生成 |
| 调用方检查 / Consumers | [核心](../verification/core-consumers.txt) · [全库](../verification/consumers.txt) | 重新读入构建结果、核验文件与报告、编译库外用例 |
| 构建 / Builds | [隔离编译](../verification/build.txt) · [Lake](../verification/lake.txt) | 两个独立构建目录，共用版本固定的外部依赖 |
| 整理后的 Lake 入口 / Final layout | [Lake 与调用测试](../verification/lake-layout.txt) | 在新目录结构下复用同一次独立 Lake 核心构建的对象，再次核对默认构建入口和调用测试 |
| 内核重放 / Kernel | [Empty-environment replay](../verification/fresh.txt) | 从空 Lean 内核环境重放完整入口的导入闭包 |
| 核心独立复验 / External checker | [17 个目标](../verification/nanoda-core-targets.txt) · [Nanoda 日志](../verification/nanoda-core.txt) | `review/audit.py` 核对清单、其 SHA-256、目标数量、公理和结束状态。重新运行检查器的步骤见[复验指南](../VERIFICATION.md) |

The number of modules differs from the number of statements. The 3,004 explicit axiom queries across the library refer to 1,615 distinct declarations. The 17 and 1,412 entry-file counts overlap. A theorem with hypotheses can pass an axiom check. The type determines the scope of its conclusion.

The last column of [axioms.tsv](../verification/axioms.tsv) gives every query as `module:line`. Use [modules.tsv](../verification/modules.tsv) to locate each module. Of the 1,615 named declarations, 1,603 used all three permitted axioms, seven used only `propext` and `Quot.sound`, two used only `propext`, and three used none.

## 可信范围 · Trust and limits

- `verify.py` 的构建目录包含重新写入的 Lean 源码、输出和模块日志。独立复验读取这些对象时优先使用此次构建目录，避开旧项目缓存。mathlib 与其依赖使用固定提交的现有缓存。
- 仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。角度总表 `all_checked` 与核函数表 `kernel_checked` 必须没有公理依赖。[审计测试](test_audit.py)覆盖目标被删、重复报告、意外公理和纯计算声明被加入公理等情形。
- [Scheduler tests](test_schedule.py) cover all 868 modules under four different concurrency settings and test the memory limits on large certificates.
- Checking the archived list and log does not replay the proof terms. To repeat the independent check, build the core and run [check_export.py](../check_export.py) with `--module FourAudit`.
- GitHub Actions 配置随仓库提供。这里的复验记录来自本地运行。无论自动验证是否通过，文献对应、数学解释及优先权均须另行判断。

The integrity manifest checks file contents. It carries no author signature. Raw object files, external packages, temporary search results and large proof-term exports are excluded from the release.
