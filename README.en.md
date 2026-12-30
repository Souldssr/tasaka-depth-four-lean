# Tasaka’s period-polynomial map in depth four

[中文](README.md) · **English** · [Proof outline](Proof.en.md) · [Statement](FourStatement.lean) · [Verification](VERIFICATION.md) · [Apache-2.0 license](LICENSE)

**The map is injective in every weight.** This repository also proves bijectivity for every odd weight and every weight $`N\le109`$. The first uncovered weight is **110**. Surjectivity in all weights and Brown’s exact depth-four matrix rank remain open here.

Over the rationals, write the coefficients of a polynomial as a row $`\pi(P)`$ and use the left kernel $`\ker_L E=\{v:vE=0\}`$. The map is

```math
\eta_{N,4}\colon W_{N,4}\longrightarrow\ker_L E_{N,4},
\qquad P\longmapsto\pi(P)(E_{N,4}-I).
```

The indices are ordered quadruples of odd integers at least three summing to $`N`$. Exponents are the indices minus one. Membership in $`W_{N,4}`$ imposes the additional identity

```math
P(x,y,z,w)=P(y-x,y,z,w)-P(y-x,x,z,w).
```

Thus every row in the image determines its polynomial uniquely. The open question is whether every row in the left kernel has such a preimage. See [Li, Conjecture 5.3 and Proposition 5.4](https://arxiv.org/pdf/1710.06135#page=15) and [Dietze et al., equation (3.1) and Conjecture 3.3](https://arxiv.org/pdf/1708.07210#page=5).

## What to check

| Statement | Lean declaration | Source |
|---|---|---|
| Image in the left kernel and injectivity in every weight | `TasakaSpec.solved : TasakaSpec.Claim` | [Specification](FourStatement.lean) · [Proof](FourAudit.lean) |
| Intersection of three adjacent period spaces | `TasakaFour.middle_intersection` | [FourIntersection](FourIntersection.lean) |
| Nonzero examples in every even weight at least 18 | `TasakaSpec.Example.nonzero` | [Nonzero](examples/Nonzero.lean) |
| Unique preimages in the verified weights | `TasakaSpec.checked` | [Definition](Research/FourIsoStatement.lean) · [Proof](Research/FourChecked.lean) |
| Two necessary and jointly sufficient tests on the remaining range | `TasakaSpec.linear_iff_split` | [FourIsoAudit](Research/FourIsoAudit.lean) |
| No nonzero homogeneous component below degree 50 for an auxiliary equation | `order_fifty` | [FourWallCriterion](Research/FourWallCriterion.lean) |

`Claim` is the injectivity statement. `LinearClaim` asks for an isomorphism in every weight. Degree 50 belongs to an auxiliary polynomial equation and has no established correspondence with weight 110.

**Example.** At weight 18, $`P=x^2y^2(x^2-y^2)^3z^2w^2`$ maps to a row with coefficient $`27-3\cdot15+3\cdot6-1=-1`$ at $`(9,3,3,3)`$. There are 20 indices. The matrix has rank 19, while the period space and the left kernel both have dimension one. [Small-weight elimination](review/small.py) recovers these numbers directly from the two polynomial formulas.

## Reproduce the results

These arithmetic tests require only Python 3.10 or newer. On Windows, use `python.exe` in place of `python3`.

```sh
python3 -B review/small.py
python3 -B quickcheck.py
python3 -B scripts/crown.py
```

With Git and [elan](https://github.com/leanprover/elan) installed, run the following from the repository root. The first toolchain and dependency fetch needs a network connection.

```sh
lake exe cache get
lake build
lake env python3 -B review/audit.py
```

The default Lake build covers 149 library modules, including the depth-three prerequisites. The audit also checks the example and consumer signatures. A second target adds 719 research modules. The [workflow](.github/workflows/verify.yml) makes the full build optional.

The **clean build of all 868 modules** and [Lean kernel replay from an empty environment](verification/fresh.txt) passed locally in about 3 hours 20 minutes and 3 hours 26 minutes respectively. The independent [Nanoda check](verification/nanoda-core.txt) covered the 17 core declarations in `FourAudit` and their dependencies, 62,439 declarations in total. See the [run record](verification.txt), [verification guide](VERIFICATION.md) and [Windows driver](Verify.ps1).

```lean
import FourAudit
import FourIntersection

example : TasakaSpec.Claim := TasakaSpec.solved
#print axioms TasakaSpec.solved
#print axioms TasakaFour.middle_intersection
```

## Why a finite certificate suffices for injectivity

Two substitutions and Poisson estimates on short chords reduce a family of bounds by a common factor of $`127/128`$. The certificate covers $`60^3=216\,000`$ relative angular cells. Each estimate holds throughout its cell, with the polynomial degree still a parameter. Iteration forces the polynomial to vanish. A separate family of [weight certificates](Research/Weights) establishes isomorphism only over the indicated range.

- [English proof outline](Proof.en.md) · [Full proof in Chinese](Proof.zh.md) · [Provenance and contributions](CONTRIBUTIONS.md)
- [Open problems](OPEN_PROBLEMS.md) · [Research summary in Chinese](Status.zh.md) · [Detailed notes in Chinese](Progress.zh.md)
- [Verification report](review/README.md) · [Module index](verification/modules.tsv) · [Axiom sets](verification/axioms.tsv) · [Audit declarations](verification/declarations.tsv) · [Checksums](SHA256SUMS)

## Sources and citation

| Source | Relation to this proof |
|---|---|
| K. Tasaka, [§3.3, Theorem 3.6](https://arxiv.org/pdf/1402.3391v7#page=16) and [2019 corrigendum, p. 219](https://doi.org/10.2206/kyushujm.73.219) | The correction identifies an error in the injectivity proof. The revised theorem retains well-definedness. This project proves both properties independently in depth four. |
| J. Li, [Conjecture 5.3 and Proposition 5.4, p. 15](https://arxiv.org/pdf/1710.06135v4#page=15) | Proposition 5.4 establishes depth-three injectivity. The [main theorem](FourAudit.lean) proves the depth-four instance of Conjecture 5.3. |
| C. Dietze, C. Manai, C. Nöbel and F. Wagner, [equation (3.1) and Conjecture 3.3, p. 5](https://arxiv.org/pdf/1708.07210v2#page=5) | We follow their row convention. Conjecture 3.3 asks for an isomorphism. Surjectivity in depth four for all weights [remains open](OPEN_PROBLEMS.md). |

**Code provenance.** [Deps](Deps) contains 57 files from [Brown in depth three at 8b25e30](https://github.com/Souldssr/brown-depth-three-lean/tree/8b25e30492a972ffb4e55a508ea86581831b00d2) and the project's [depth-three Tasaka isomorphism](Deps/TasakaThree.lean). No separate Brown checkout is needed. See [contributions](CONTRIBUTIONS.md) for further references and AI assistance.

**How to cite.** For the [Chinese proof](Proof.zh.md) or [English outline](Proof.en.md), use the manuscript entry in [BibTeX](CITATIONS.bib) and identify the result. For Lean proofs and certificates, use [CITATION.cff](CITATION.cff) or the software entry and name the declaration. Always give the commit or release used.

By [Souldssr](https://github.com/Souldssr). Code and documentation are distributed under the [Apache License 2.0](LICENSE) (`Apache-2.0`). [GitHub math and pre-push checks](GITHUB_MATH.md)

Copyright 2026 Souldssr
