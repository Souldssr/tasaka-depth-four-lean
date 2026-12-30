# 复验指南 · Reproducing the results

[首页](README.md) · [English](README.en.md) · [本版复验报告 / Run report](review/README.md)

## 选择范围 · Choose a target

| 入口 / Target | 库模块 | 实际核查的内容 / Scope |
|---|---:|---|
| `FourAudit` | 149 | 深度三输入、四变量消失、全权重单射及交空间推论 / Injectivity for every weight and the adjacent-space intersection |
| `FourChecked` | 218 | 有限权重同构与空指标情形 / Checked isomorphism cases and empty index sets |
| `FourIsoAudit` | 868 | 上述证明及所有研究模块 / Entire library, including conditional statements and remaining reductions |

`verify.py --module FourAudit` 同时编译 `FourIntersection`。库外的 [Nonzero](examples/Nonzero.lean)、[Check](review/Check.lean)、[CheckIso](review/CheckIso.lean) 和 [Export](review/Export.lean) 分开使用，不计入 868。完整复验也不改变数学命题的前提。`TasakaSpec.LinearClaim` 仍未证明。

For the quick route, use sections 1 and 2. To repeat the 868-module build and Lean kernel replay, follow sections 1, 3 and the first part of section 4. The optional Nanoda check in section 4 covers the core only. The Python driver explicitly includes `FourIntersection` when checking `FourAudit`. Examples, consumer tests and the export driver are outside the library count.

## 1. 文件与算术 · Files and arithmetic

在仓库根目录运行。以下命令只依赖 Python 3.10 以上的标准库，不需要 Lean 和网络。Windows 可用 `python.exe` 代替 `python3`。

```sh
python3 -B review/files.py
python3 -B review/test_audit.py
python3 -B review/test_schedule.py
python3 -B review/audit.py --inventory-only
python3 -B review/small.py
python3 -B quickcheck.py
python3 -B scripts/crown.py
```

- [files.py](review/files.py) 读取 [SHA256SUMS](SHA256SUMS)。在 Linux 上还可使用 `sha256sum --check --quiet SHA256SUMS`。文本采用 LF 换行。核对时请保留检出的原始字节。
- 直接运行 `review/files.py` 还会离线核对 Markdown 公式。发布前请对实际提交执行[GitHub 公式检查](GITHUB_MATH.md)。Running `review/files.py` also checks math syntax offline. Before publishing, check the exact commit. Online preview is opt-in.
- [test_audit.py](review/test_audit.py) 在内存中构造缺项、重复、额外公理等情形，检查审计程序会拒绝不合格的报告。
- [audit.py](review/audit.py) 的 `--inventory-only` 选项核对模块、公理与声明索引，并将 Nanoda 核心清单与源码和归档日志比对。此命令不启动证明项重放。
- [test_schedule.py](review/test_schedule.py) checks both Lake package layouts and simulates the complete dependency graph with five worker configurations, including the isolated weight certificates used in CI.
- [small.py](review/small.py) 直接展开周期方程和插入作用，用整数行消元计算小权重下的有理秩和原像。它同时检验左核包含、像的独立性与维数。
- [quickcheck.py](quickcheck.py) 检查权重 18 的算例、61 个余弦区间、2,460 个核函数区间对和 216,000 组相对角度。
- [crown.py](scripts/crown.py) 复算 $`k=0,\ldots,24`$ 共 25 个偶次数的 141 个证书矩阵。

Run from the checkout root. These commands need only the Python 3.10+ standard library. They verify the byte manifest, calculate small rational ranks, check all angular cells and recompute the low-degree certificates. They supplement the Lean proof. No Python result is an axiom of the library.

## 2. 标准构建 · Default Lake build

使用 Git、[elan](https://github.com/leanprover/elan) 和 Python。保留 [lean-toolchain](lean-toolchain)、[lakefile.toml](lakefile.toml) 和 [lake-manifest.json](lake-manifest.json) 的版本。首次获取外部依赖需要联网。请在普通的干净检出中运行。

```sh
lake exe cache get
lake build
lake env python3 -B review/audit.py
```

`lake build` 的默认目标是 `TasakaFour`，包含 58 个先决模块和 91 个核心模块。`review/audit.py` 核对两套源码清单和已保存的公理报告，并在当前环境中实际检查两个核心入口、算例和调用方命题。该命令没有编译 719 个扩展模块。

The default build covers the 149-module core. The audit reads the inventory of the full release, recompiles the two core entry files, and checks the nonzero example and [consumer assertions](review/Check.lean). To build the extension via Lake, use `lake build TasakaFourIso` followed by `lake env python3 -B review/audit.py --module FourIsoAudit`. For finer control over memory, use section 3.

## 3. 隔离构建 · Isolated build of all 868 modules

固定 Lean 4.35.0-rc3，提交 `470d5ce1400764999581fd26d5d72b00d990b0f4`。mathlib 提交为 `c55e6e786f49471c72fbddbec5415808896aec1e`。已有这套依赖的完整编译缓存时可以离线运行。若从零准备外部依赖，先执行 `lake exe cache get`。构建输出必须位于仓库外，首次运行时目录不存在。

从本仓库运行 Lake 时，mathlib 和其他依赖平放在 `.lake/packages` 下。使用单独检出的 mathlib 时，依赖通常位于其内部的 `.lake/packages`。编译、复验和核心导出共用同一套路径规则，并按锁定清单选择依赖。

The following commands use the cached **external** dependencies only. The driver stages a new source tree, supplies an explicit Lean search path, treats warnings as errors and audits each module's reported axioms. It rejects an existing output directory unless `--resume` is supplied. A resumed run is incremental. Use a new directory for a clean result. Weights 62 through 80 run at most one weight certificate at a time. Weights from 82 upward run alone, after independent work has drained. Use `--weight-jobs 1` to serialize the smaller certificates as well. Avoid running other heavy jobs alongside the highest weights.

本次在 32 GiB 内存的 Windows 机器上运行。早期并发检查两个较大的权重时发生过内存不足。最终的隔离构建使用 4 个工作进程、1 个权重证书并发名额，并将权重 82 起的大证书逐一独占运行。权重 108 单独用时 1,038.2 秒。建议将完整重放和导出复验分开执行。

### POSIX shell

```sh
lake exe cache get
BIN="$(lean --print-prefix)/bin"
MATHLIB="$PWD/.lake/packages/mathlib"
WORK="$(mktemp -d)"
python3 -B verify.py --module FourIsoAudit --jobs 3 --weight-jobs 1 \
  --lean-bin "$BIN" --mathlib "$MATHLIB" --out "$WORK/clean"
python3 -B review/recheck.py --module FourIsoAudit --lean-bin "$BIN" \
  --mathlib "$MATHLIB" --build-run "$WORK/clean"
```

### Windows PowerShell

Windows also has a [PowerShell driver](Verify.ps1). Pass the pinned Lean binaries directory as `-LeanBin`, a compiled mathlib checkout as `-Mathlib`, and a new external directory as `-OutDir`. Select `-Module FourIsoAudit -KernelReplay` to check all 868 modules and their imports with Lean. Adding `-Nanoda` runs the 17-root core check after those steps.

请将 `$env:TEMP` 指向空间足够的项目外临时目录。将 `$env:LEAN_BIN` 和 `$env:MATHLIB_DIR` 分别指向工具链目录和已编译的 mathlib。以下示例完成文件校验、算术复算、全库干净编译、调用方测试和 Lean 空内核重放。若只需核心构建，可将 `FourIsoAudit` 改为 `FourAudit`。安装独立检查器后可追加 `-Nanoda`。两种构建下该选项均只检查核心的 17 个具名声明及其依赖。

```powershell
$work = Join-Path $env:TEMP ('Tasaka-' + [guid]::NewGuid().ToString('N'))
.\Verify.ps1 -LeanBin $env:LEAN_BIN -Mathlib $env:MATHLIB_DIR -OutDir $work -Module FourIsoAudit -KernelReplay
```

也可按下列步骤分别执行。请在两种方式中任选一种。

使用已有依赖时，可以把 `$bin` 和 `$mathlib` 直接指向相应的工具和库目录。以下命令假设已安装 elan，并在项目根目录运行。

```powershell
$env:TMP = $env:TEMP
$env:LEAN_NUM_THREADS = '2'
lake exe cache get
$bin = Join-Path (lean --print-prefix) 'bin'
$mathlib = (Resolve-Path '.lake\packages\mathlib').Path
$work = Join-Path $env:TEMP ('Tasaka-' + [guid]::NewGuid().ToString('N'))
$clean = Join-Path $work 'clean'
python.exe -B verify.py --module FourIsoAudit --jobs 3 --weight-jobs 1 --lean-bin $bin --mathlib $mathlib --out $clean
python.exe -B review/recheck.py --module FourIsoAudit --lean-bin $bin --mathlib $mathlib --build-run $clean
```

完整目标在 [FourIsoAudit](Research/FourIsoAudit.lean) 打印 1,412 条声明的公理报告，部分声明带有数学前提。全库有 3,004 处显式 `#print axioms`，去重后为 1,615 个名称。这些数字包含重复入口，不应相加。[模块表](verification/modules.tsv) 记录各模块的源码哈希和直接依赖数量。

[全库公理表](verification/axioms.tsv) 列出每个名称依赖的公理和每次查询的位置。`--inventory-only` 可用源码复核查询位置，并比对两个主入口的归档报告。以 `FourIsoAudit` 为目标运行完整的 `review/recheck.py` 会从 868 份编译日志逐项核对全部公理集合。维护者可在同一构建环境中为 `review/audit.py` 同时传入 `--module FourIsoAudit --build-run DIR --write-index` 来重新生成三份索引。

[recheck.py](review/recheck.py) uses the selected stage first in `LEAN_PATH`. It compares the staged sources to the checkout, verifies each compiled object against its recorded hash, reads the module logs, and runs the consumers. [CheckIso](review/CheckIso.lean) tests the cutoff, the odd-weight branch and both quantified hypotheses of the sufficient route.

## 4. 内核与独立实现 · Kernel and independent implementation

### Lean kernel

```sh
python3 -B review/recheck.py --kernel --module FourIsoAudit \
  --lean-bin "$BIN" --mathlib "$MATHLIB" --build-run "$WORK/clean"
```

```powershell
python.exe -B review/recheck.py --kernel --module FourIsoAudit --lean-bin $bin --mathlib $mathlib --build-run $clean
```

`leanchecker -v --fresh FourIsoAudit` 从空环境重放入口及所有传递导入。单射目标可把上面的 `FourIsoAudit` 改为 `FourAudit`，检查器会再单独重放 `FourIntersection`。这一步仍使用 Lean 的内核。

### 可选的 Nanoda 核心复验 · Optional core replay

使用包含 `leanexport` 和 `nanoda_bin` 的工具目录。[Nanoda](https://github.com/ammkrn/nanoda_lib) 独立检查导出的证明项及其依赖。可直接使用第 3 节的完整构建目录。若只想生成核心编译对象，在新目录中运行第 3 节的 `verify.py` 和 `review/recheck.py` 时选用 `--module FourAudit`。导出到仓库外的新目录，复验前后比较导出文件的 SHA-256。

本版使用 Nanoda 0.4.17、3 个工作线程和 3.1.0 格式的证明项导出。[目标清单](verification/nanoda-core-targets.txt)的 17 个名称全部匹配，含依赖共检查 62,439 个声明。[核心复验日志](verification/nanoda-core.txt)保留了目标清单和导出文件的 SHA-256。默认工作线程数为 1，可用 `--jobs` 或 PowerShell 的 `-NanodaJobs` 调整。

Use the isolated build from section 3 or a core build produced with `--module FourAudit`. The recorded run used three workers. The examples below use one worker to reduce memory use. Each invocation needs a new output directory.

```sh
python3 -B check_export.py --module FourAudit --jobs 1 \
  --lean-bin "$BIN" --mathlib "$MATHLIB" \
  --build "$WORK/clean/build" --out "$WORK/nanoda-core"
```

```powershell
python.exe -B check_export.py --module FourAudit --jobs 1 --lean-bin $bin --mathlib $mathlib --build (Join-Path $clean 'build') --out (Join-Path $work 'nanoda-core')
```

The archive contains a successful Nanoda record for the core only. The experimental full-library export helper [Export.lean](review/Export.lean) remains available for research. A separate attempt to check the full export was discontinued because of memory pressure. The release workflow never selects this experiment.

Only `propext`, `Classical.choice` and `Quot.sound` are permitted as axioms. The table checks `TasakaFour.Finite.all_checked` and `TasakaFour.Finite.kernel_checked` must be axiom-free. An axiom report does not remove hypotheses in a theorem's type. Check the actual statement and the [open problems](OPEN_PROBLEMS.md) before interpreting a result.

## 5. 可选证书再生成 · Optional regeneration

Lean 直接检验已提交的整数证书。只有重新搜索和生成证书需要 NumPy 和 python-flint。本次使用 Python 3.10、NumPy 2.2.6、python-flint 0.9.0。请在独立环境中安装，保留 Python 的断言检查。

```sh
python3 -B review/reproduce.py --out "$WORK/witnesses"
```

```powershell
python.exe -B review/reproduce.py --out (Join-Path $work 'witnesses')
```

[reproduce.py](review/reproduce.py) runs [jet.py](scripts/jet.py), [search.py](search.py) and [generate.py](scripts/generate.py) in a new directory and compares the resulting bytes. Pass `--weights 28 30` for a shorter trial. The first weight file handles all even weights from 12 to 28. Running `search.py` directly in the checkout would overwrite `FourData.lean`. Differences in floating-point search can lead to different candidates, which still require Lean checks.

## 6. 持续集成 · CI

[工作流](.github/workflows/verify.yml)默认检查文件、声明索引、算术及 149 个核心模块。手动触发时 `full` 选择完整构建，`replay` 增加内核重放。每次提交的远端结果见 [GitHub Actions](https://github.com/Souldssr/tasaka-depth-four-lean/actions/workflows/verify.yml)，本地复验记录见 [verification.txt](verification.txt)。

GitHub 全库检查使用 `--jobs 3 --isolate-weights`。普通模块最多并行三个，41 个权重证书逐个独占运行。每个任务从新目录开始，先编译 176 个公共依赖，再分别检查 `Weights.W108` 和 `Weights.W094`，随后完成 `FourChecked` 和 `FourIsoAudit`。同一任务的后续步骤用 `--resume` 复核并沿用前面步骤生成的对象。最后的审计核对全部 868 个模块的源码、对象哈希和公理日志，并检查调用示例。

工作流根据临时虚拟机的磁盘余量分配最多 32 GiB 交换空间，支持时启用 zswap 和 cgroup v2。后者将编译进程组的内存限制在 12 GiB，为运行器服务留出空间。每分钟记录内存使用情况。本地运行 `verify.py` 时也可选择 `--isolate-weights`，脚本本身不修改系统的内存设置。

Ordinary pushes and pull requests check the 149-module build. Each full job starts in a new directory. The stages share only the outputs of that job through `--resume`, with separate steps for weights 108 and 94. A final audit checks all 868 modules. The build runs each weight certificate alone and reserves up to 32 GiB of temporary swap on the hosted runner. Where available it uses zswap and a 12 GiB cgroup memory limit for the build processes. The optional Nanoda core replay runs locally. The repository does not bundle toolchains, precompiled objects, or the large export streams.
