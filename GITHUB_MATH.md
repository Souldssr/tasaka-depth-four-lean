# GitHub 公式与推送前检查 · GitHub math checks

[中文首页](README.md) · [English](README.en.md) · [GitHub 数学公式文档](https://docs.github.com/en/get-started/writing-on-github/working-with-advanced-formatting/writing-mathematical-expressions) · [Markdown API](https://docs.github.com/en/rest/markdown/markdown)

## 写法 · Syntax

GitHub 先处理 Markdown，再交给 MathJax。两层解析都要保留原式。这个仓库统一使用下列写法。GitHub 也支持普通美元符号定界，但星号、下划线和尖括号组合时可能被提前解析。

Use the following subset of GitHub's math syntax. It protects TeX from Markdown emphasis and HTML escaping. Copy the Markdown source, not text extracted from a rendered page.

~~~~markdown
行内示例 / Inline example   $`0\lt x\lt 1`$，$`a_*`$。

```math
a_*=\inf_{0\lt x\lt 1} f(x).
```
~~~~

**预览 · Preview**　$`0\lt x\lt 1`$，$`a_*`$。

```math
a_*=\inf_{0\lt x\lt 1} f(x).
```

- 行内用美元符号加反引号。独立公式用三反引号和 `math`，围栏各占一行，内部不加美元符号。Use dollar signs around a backtick span for inline math and a fenced `math` block for display math.
- 不等号写 `\lt`、`\gt`、`\le`、`\ge`，与后续字母用空格隔开。下标保留 `_`，星号保留 `*`。Avoid literal angle brackets, HTML entities, double underscores and Markdown escapes inside TeX.
- 对齐环境行尾换行用 `\\[0pt]`。不要将反斜杠放在行末。表格中的绝对值用 `\lvert x\rvert`，条件竖线用 `\mid`。Keep backslashes away from line endings and use TeX commands for vertical bars inside tables.

## 发布检查 · Before pushing

在仓库根目录运行。第一条读取校验清单中的工作文件，第二条直接读取指定提交中的全部 Markdown。解压源码包可运行第一条。PowerShell 变量和代码示例不参与公式检查。

Run from the repository root with Python 3.10 or later. The first command checks the working files listed in the archive manifest. The second reads every Markdown blob in the specified Git tree. Both checks run offline and skip code examples.

```sh
python -I -B scripts/check_github_math.py
python -I -B scripts/check_github_math.py --revision HEAD
python -I -B scripts/test_github_math.py
```

**仅对已获准公开的内容执行在线预览。** 以下命令用 `curl` 将该提交中含公式的 Markdown 全文发往 GitHub 官方接口，逐式比对顺序、定界符和一次 HTML 解码后的 TeX。它不创建提交或页面。若有差异，按文件和行号修复后重新核对。预览接口检查到 MathJax 的输入为止，不能判断数学正误或浏览器排版。

**Only for documents cleared for public release.** This optional command sends the full contents of math-bearing Markdown files to GitHub via `curl`. It compares GitHub's renderer inputs with the source TeX in order. Correct any differences before publishing. The API does not check mathematical correctness or the final browser layout.

```sh
python -I -B scripts/check_github_math.py --revision HEAD --github
```

## 本地自动检查 · Local pre-push hook

本机 Git 钩子不会随克隆自动安装。使用默认钩子目录且无同名钩子时，可在 Git Bash 中运行下面的命令。已有钩子或自定义路径时请把[检查逻辑](scripts/pre-push)合并到原流程。钩子仅离线检查每个待推送分支或标签指向的版本，出错即停止推送。

Git does not install hooks on clone. For the default hook directory, the command below installs the offline check only if no pre-push hook exists. For custom hooks, integrate the [check](scripts/pre-push) into your existing flow. Each outgoing tip is checked independently of any uncommitted edits.

```sh
hook=$(git rev-parse --git-path hooks/pre-push)
if ! git config --get core.hooksPath && test ! -e "$hook"; then
    cp scripts/pre-push "$hook" && chmod +x "$hook"
fi
```

推送后抽查两种语言的首页和正文，尤其是下标、比较符、多行对齐和公式编号。After pushing, inspect both language versions on GitHub, including subscripts, inequalities, aligned rows and equation numbers.
