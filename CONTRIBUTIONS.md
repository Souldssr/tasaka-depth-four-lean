# 证明贡献与来源 · Contributions and provenance

[中文首页](README.md) · [English](README.en.md) · [Proof outline](Proof.en.md) · [复验记录](review/README.md)

本项目给出深度四 Tasaka 映射在每个权重下的单射证明。核心是四变量消失定理及一份与次数无关的收缩证书。项目未主张首证优先权。下图中实线表示已证明的推导，虚线标明开放条件。

The main result is a proof of depth-four injectivity in every weight. The central argument is a four-variable vanishing theorem with a degree-independent contraction certificate. No claim of historical priority is made. Solid arrows show proved implications. The dashed arrow needs an open hypothesis.

```mermaid
flowchart TD
    B["Brown depth-three kernel decomposition"] --> T["Depth-three Tasaka isomorphism"]
    T --> R["Reduce zero image to two operator equations"]
    R --> D["Four-variable identities"]
    A["Angular estimates and 60³ verified cells"] --> C["Uniform contraction by 127/128"]
    D --> C
    C --> V["Four-variable vanishing"]
    V --> I["Injectivity in every weight"]
    V --> P["Middle intersection is zero"]
    T --> L["Image lies in the left kernel"]
    L --> M["Well-defined injection"]
    I --> M
    M --> F["Isomorphism for N ≤ 109 and all odd N"]
    W["Finite rank certificates and empty cases"] --> F
    F --> J["Equivalent remaining problem at n ≥ 49"]
    J --> H["Need both TailTest and DoubleTest at every remaining n"]
    H -.-> G["All-weight isomorphism, still open"]
```

## 文献与本项目的区别

| 已有工作 | 本项目的位置 |
|---|---|
| [Tasaka 原文 §3.3](https://arxiv.org/pdf/1402.3391#page=20)及[2019 年勘误](https://www.jstage.jst.go.jp/article/kyushujm/73/1/73_219/_pdf) | 映射与猜想已有出处。勘误修订的定理 3.6 保留良定义性，指出原单射证明中的错误。本项目在深度四另证这两项结论。 |
| [Li 猜想 5.3、命题 5.4](https://arxiv.org/pdf/1710.06135#page=15) | 命题 5.4 处理深度三单射。本项目的主定理对应猜想 5.3 的深度四情形。 |
| [Li 猜想 7.3](https://arxiv.org/pdf/1710.06135#page=24)与 [Dietze 等人引理 4.9](https://arxiv.org/pdf/1708.07210#page=8) | 归约需要深度三的满射性。项目利用 Brown 深度三核分解构造原像，并在 [TasakaThree](Deps/TasakaThree.lean) 中证明深度三同构。两种限制映射相差一个符号。 |
| [Dietze 等人第 3 页](https://arxiv.org/pdf/1708.07210#page=3)及[猜想 3.3](https://arxiv.org/pdf/1708.07210#page=5) | $`C`$ 矩阵秩上界和 $`E`$ 矩阵的单射问题不同。深度四同构仍缺全范围满射。 |
| [Tasaka 2022 年式 (3.6)、引理 3.2](https://www.math.okayama-u.ac.jp/mjou/mjou64/_05_tasaka.pdf#page=9) | 两式在深度四合起来蕴含 $`B\cap(A+D)=0`$。本项目给出直接证明，不以此主张首先发现该命题。 |

若 $`A,B,D`$ 分别在第 12、23、34 位满足周期关系，则[相邻两两交为零](https://arxiv.org/pdf/1407.4060#page=14)不足以推出中间交空间为零。平面中过原点的三条不同直线就是一般反例。对本项目的三个子空间，[四变量消失定理](FourInjective.lean)直接给出[所需交空间等式](FourIntersection.lean)，从而说明为何可以使用相应的三空间维数公式。其背景还包括 [Carr、Gangl、Schneps 的分配律猜想 3.1](https://maths.dur.ac.uk/users/herbert.gangl/Carr-Gangl-Schneps_PM2012-revised-final.pdf#page=4)。

## Scope of the claims

- **Main theorem.** The correction to Tasaka's Theorem 3.6 retains well-definedness. Li's Proposition 5.4 establishes depth-three injectivity. The result here proves the depth-four instance of Li's Conjecture 5.3. The entrywise comparison with the polynomial action is [FourEntries](FourEntries.lean).
- **Method.** After recovering the unprojected operator relation, the proof uses substitutions on six oriented edge values, local analytic estimates and a uniform contraction. The angular table is finite because the partition is independent of the weight. [FourCheck](FourCheck.lean) specifies the tests and [FourRules](FourRules.lean) proves their soundness.
- **Intersection.** The dimension identity in Tasaka's 2022 paper, specialized to depth four and combined with its Lemma 3.2, already implies the stated intersection. The direct argument here explains it without presupposing inclusion–exclusion for three subspaces.
- **Further results.** The isomorphism is checked for the stated weights. [The remaining criteria](Research/FourIsoAudit.lean) and [the sampling obstruction](Research/FourJetFinite.lean) have explicit hypotheses. They do not settle the all-weight isomorphism, Brown's exact rank conjecture at depth four, or any general motivic dimension conjecture.

## 源码沿革 · Source history

- [Deps](Deps) 下的 57 个 `Brown*.lean` 文件与 [Brown 仓库的 Apache-2.0 版本 8b25e30](https://github.com/Souldssr/brown-depth-three-lean/tree/8b25e30492a972ffb4e55a508ea86581831b00d2) 逐字节一致，两个项目采用[同一许可证](LICENSE)。第 58 个依赖文件 [TasakaThree](Deps/TasakaThree.lean) 在该结果上建立深度三同构。
- The same 149 modules support both targets. The extension adds 719 modules. Each library file appears once in [the inventory](verification/modules.tsv). Examples and reviewer checks are compiled separately.
- 署名为 [Souldssr](https://github.com/Souldssr)。项目在证明探索、Lean 形式化、验证与文档整理中使用了 AI 辅助。复验报告记录程序实际核查的范围。未将工具检查等同于外部同行评审。
- AI assistance was used in proof exploration, formalization, checks and documentation. [CITATION.cff](CITATION.cff) identifies the project author. The [Apache License 2.0](LICENSE) covers the project files. External software and linked publications retain their respective terms.
