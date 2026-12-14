# Layer, Rhodes 2017, in Lean

[![Lean Action CI](https://github.com/formal-phylogenetics/lean4-layer2017/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-phylogenetics/lean4-layer2017/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Mark Layer and John A. Rhodes (2017), "Phylogenetic trees and Euclidean
embeddings", *Journal of Mathematical Biology* 74:99–111,
[doi:10.1007/s00285-016-1018-0](https://doi.org/10.1007/s00285-016-1018-0) (arXiv
[1605.01039](https://arxiv.org/abs/1605.01039)).

De Vienne, Aguileta and Ollier (2011) observed that the square roots of the distances between the
taxa of a metric tree are the distances of points of a Euclidean space. Layer and Rhodes give a
direct construction: the square root embedding `Ψ_v` sends every node of the tree to `ℝ^(m-1)`, with
one coordinate for each edge. Dot products of differences recover the length of the common part of
two paths (Theorem 1), any `n` nodes span `n − 1` dimensions (Theorem 2), and the splits of the tree
are the partitions of the configuration into orthogonal sets (Theorem 3, Corollary 1). They explain
the gap in de Vienne et al.'s argument, describe the configuration obtained by multidimensional
scaling, and read the difference between NJ and BIONJ in the configuration: BIONJ places the new
node at the point of the segment between the joined taxa that is closest to the centroid of the
other taxa.

Every mathematical claim of the paper is stated and proved: the numbered results, the claims of the
text, of the footnote on de Vienne et al. and of the figures' captions, and the results that the
paper cites in its proofs. Gascuel (1994) is proved from the statement that Layer and Rhodes quote;
the note itself was not read. The simulations are not formalized, nor are the passages that have no
precise statement: the conclusion's remarks on independent contrasts and ancestral states, whose
details the paper omits; the remark of Section 4 that the properties of Section 3 will hold only
approximately for the configuration of estimated distances; the fourth algorithm of Section 5,
described in words only; and the sentence of Figure 2's caption on how its drawing was made. The
published version is formalized, with its numbering (Definition 1, Lemma 1, Theorem 1,
Proposition 1, Theorems 2 and 3, Corollary 1); the Lean docstrings carry the labels of the arXiv
TeX source for the lemma, the theorems, the proposition and the corollary, and labels of the
repository's own for the other claims.

## Status

| Part of the paper | Status |
| --- | --- |
| Introduction and footnote 1: the gap in de Vienne et al.'s argument, `H = FΣF` | proved |
| Section 2: the square root embedding, Lemma 1, Theorem 1, Proposition 1, the configuration in `ℝ^(n-1)` | proved; the proof of Theorem 1 states the sign rule reversed (E1) |
| Section 3: Theorems 2 and 3, Corollary 1, the four-point condition | proved; Corollary 1's converse, which the paper does not argue, holds (E3) |
| Section 4: multidimensional scaling, the perturbation of the distances | proved; the perturbation claim, not argued, holds by Theorem 2 (E4) |
| Section 5: NJ and BIONJ in the configuration | proved; half of the caption of Figure 3 is false (E5) |
| Section 5: simulations | not formalized (empirical) |
| Conclusion: no principal component can be dropped | proved |
| Conclusion: independent contrasts, ancestral states | not formalized (the paper omits the details) |

## Main results

The lemma, the theorems, the proposition and the corollary carry the labels of the TeX source;
Definition 1, which has none there, and the other claims carry labels of the repository's own. All
are listed with the routes of the paper's arguments in
[`docs/Layer2017/paper_routes.tsv`](docs/Layer2017/paper_routes.tsv). ★ marks the results stated in the Challenge.

| Paper | Lean | Statement |
| --- | --- | --- |
| Definition 1, `def:sqrt` | [`sqrtEmbedding`](palomar/Layer2017/Challenge.lean#L57), [`sqrtEmbeddingFin`](palomar/Layer2017/Challenge.lean#L63) | The square root embedding `Ψ_v`, with one coordinate for each edge, or in `ℝ^(m-1)` once the edges are ordered. |
| Lemma 1, `lem:posneglemma` | [`lemma1`](Layer2017/Embedding.lean#L153), [`lemma1_ne_zero`](Layer2017/Embedding.lean#L166) | The coordinates of `Ψ_v(v₁) − Ψ_v(v₂)`, nonzero exactly on the edges of `P_{v₁,v₂}`. |
| Theorem 1, `thm:subpath` ★ | [`Layer2017.theorem1`](Layer2017/Embedding.lean#L230), [`Layer2017.theorem1_subpath`](Layer2017/Embedding.lean#L299), [`Layer2017.theorem1_norm`](Layer2017/Embedding.lean#L304) | `(Ψ(v₂) − Ψ(v₁)) · (Ψ(v₄) − Ψ(v₃)) = ± ∑_{e ∈ P} w(e)`, `P` the common subpath; `‖Ψ(v₂) − Ψ(v₁)‖ = √d(v₁, v₂)`. |
| Proposition 1, `prop:diffv` ★ | [`proposition1_fin`](Layer2017/Embedding.lean#L361) | `Ψ_{v₁} = R Ψ_{v₂} + a`, with `R` a reflection in some coordinates. |
| Section 2, `sec2:config` | [`exists_configuration`](Layer2017/Embedding.lean#L437) | The taxa have a configuration in `ℝ^(n-1)` with distances `√d`. |
| Theorem 2, `thm:dimcor` ★ | [`Layer2017.theorem2`](Layer2017/Features.lean#L206), [`theorem2_affineIndependent`](Layer2017/Features.lean#L148) | Any `n` nodes span an affine space of dimension exactly `n − 1`. |
| Theorem 3, `thm:ortho` ★ | [`Layer2017.theorem3`](Layer2017/Features.lean#L290) | Minimal spanning trees with no common edge, orthogonal affine spans, and angles across at most `π/2`: all three or none. |
| Corollary 1, `cor:ortho` ★ | [`Layer2017.corollary1`](Layer2017/Features.lean#L396) | `X₁ \| X₂` is a generalized split exactly when the affine spans of `Ψ(X₁)` and `Ψ(X₂)` are orthogonal. |
| Section 3, `sec3:four-point` ★ | [`Layer2017.four_point`](Layer2017/Features.lean#L476), [`four_point_eq_iff`](Layer2017/Features.lean#L420), [`four_point_le_iff`](Layer2017/Features.lean#L445) | The four-point condition of a generalized split, its equality and inequality being Corollary 1 (a) and (b). |
| Section 4, `sec4:psd` to `sec4:centroid` ★ | [`doublyCentered_posSemidef`](Layer2017/MDS.lean#L250), [`exists_factorization`](Layer2017/MDS.lean#L262), [`dist_columns`](Layer2017/MDS.lean#L283), [`sum_columns`](Layer2017/MDS.lean#L292) | `H = −½ F D F` is positive semidefinite, `H = XᵀX` with `X` of size `(n − 1) × n`, whose columns realize the configuration, with centroid `0`. |
| Section 4, `sec4:perturb` | [`exists_posSemidef_of_near`](Layer2017/MDS.lean#L313) | Close enough estimates `D̂` keep `Ĥ` positive semidefinite. |
| Footnote 1, `fn:mds` to `fn:h-eq` | [`exists_configuration_iff_posSemidef`](Layer2017/Introduction.lean#L44), [`rootCovariance_posDef`](Layer2017/Introduction.lean#L81), [`not_posDef_doublyCentered`](Layer2017/Introduction.lean#L105), [`rootCovariance_ne`](Layer2017/Introduction.lean#L116), [`doublyCentered_eq`](Layer2017/Introduction.lean#L139) | The criterion of multidimensional scaling; `Σ` is positive definite and depends on the root, `H` is not and does not; `H = FΣF`. |
| Section 5, `sec5:any-lambda` ★ | [`njUpdateTilde_sub_eq`](Layer2017/NJ.lean#L259), [`isShift_join_lambda`](Layer2017/NJ.lean#L205) | For a tree metric, any choice of `λ` leads to the same topology. |
| Section 5, `sec5:centroid` ★ | [`isMinOn_bionjObjective_iff`](Layer2017/NJ.lean#L326) | BIONJ's `λ` places `v` at the point of the segment closest to the centroid of the other taxa. |
| Section 5, `sec5:variance`, `sec5:g` | [`bionj_variance`](Layer2017/NJ.lean#L342), [`isMinOn_gObjective`](Layer2017/NJ.lean#L412) | The terms of (3) are Gascuel's variances; for a tree metric, the closest point to the convex hull of the other taxa is the closest point to their centroid. |
| Figure 3, `fig:bionj` | [`fig3_orthogonal`](Layer2017/NJ.lean#L179), [`fig3_not_orthogonal`](Layer2017/NJ.lean#L548) | The segment `Ψ(x₁)Ψ(x₂)` is orthogonal to the polyhedron of the other taxa; the segment from `p` to the centroid need not be. |
| Conclusion, `concl:pca` | [`rank_doublyCentered`](Layer2017/Introduction.lean#L156) | `H` has rank `n − 1`. |

The report, [`docs/Layer2017/REPORT.md`](docs/Layer2017/REPORT.md), lists every claim and its Lean statement (Section 8).

## What the audit found

| | Finding |
| --- | --- |
| E5 | Figure 3's caption says that both segments drawn are orthogonal to the polyhedron of the other taxa. This holds for `Ψ(x₁)Ψ(x₂)` and fails for the segment from `p` to the centroid: on a quartet tree the dot product is `1/2`. |
| E1 | The proof of Theorem 1 gives the sign of a coordinate as "positive if e falls before v′ in P, and negative if after"; it is the reverse. The two vectors still agree in sign, and Theorem 1 holds. |
| E3 | Corollary 1 is an equivalence, but only the direction from generalized splits to orthogonality is argued. The converse holds: a bipartition compatible with every split of the tree is a split of a binary refinement. |
| E4 | Section 4's claim that `Ĥ` stays positive semidefinite for small errors is not argued. It holds because `H` is positive definite on the vectors orthogonal to `𝟙`, by Theorem 2. |
| E2 | The proof of Theorem 2 takes the base node inside the set. It relies on the convention, stated after Proposition 1, that the choice of the base node changes the image only by an isometry, and does not recall it at that step. |
| E6 | Typos: `v₁ = v₂` and `v₃ = v₄` for `v₃ = v₁` and `v₄ = v₂`; `ψ(X)` for `Ψ(X)`; `d(x₂, x₂)` for `d(x₂, x₃)`; `2(zᵢ − zⱼ)` for `2(zⱼ − zᵢ)`. |

The full list, with the evidence, is in [Section 3 of the report](docs/Layer2017/REPORT.md#3-errors-and-gaps-in-the-paper).
The proofs follow the paper's, except the sign rule of Theorem 1 (E1); the positive
semidefiniteness of `H` proves in place the direction of multidimensional scaling theory that the
paper cites ([Section 7](docs/Layer2017/REPORT.md#7-departures-from-the-papers-proofs)).

## Trust

- `lake build` succeeds with no `sorry` outside the Challenge, which has them by design, and no
  `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound), and writes the routes of the proofs; [`scripts/route_check.py`](scripts/route_check.py)
  compares them with the results that the paper's arguments use.
- Comparator accepts the Solution under the Lean and nanoda kernels.
- The statements were checked against the paper by an AI agent other than their writer, and the
  report was reviewed by another. No person has reviewed the proofs.

## Dependencies

| Library | Provides |
| --- | --- |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | graphs and trees, Euclidean spaces, affine independence, positive semidefinite matrices, variance |
| [Phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics) | the Splits Equivalence Theorem, split families and tree metrics, the uniqueness of the tree of a metric |
| [PhyloGeometry](https://github.com/formal-phylogenetics/lean4-phylo-geometry) | the library of the hub of phylogenetic geometry |

## Palomar

The submission is in [`palomar/Layer2017/`](palomar/Layer2017): [`Challenge.lean`](palomar/Layer2017/Challenge.lean) (the statements of
record, in Mathlib's vocabulary), [`Solution.lean`](palomar/Layer2017/Solution.lean) (their proofs from the library),
[`comparator.json`](palomar/Layer2017/comparator.json) and [`formalization.yaml`](palomar/Layer2017/formalization.yaml). Run Comparator with

```sh
lake env lake comparator --config=palomar/Layer2017/comparator.json
```

## Building

```sh
lake exe cache get
lake build
lake build Phylogenetics PhyloGeometry
lake env lean scripts/Audit.lean
python3 scripts/route_check.py check docs/Layer2017/paper_routes.tsv --accept docs/Layer2017/route_differences.tsv
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## Layout

| Directory | Holds |
| --- | --- |
| [`Layer2017/`](Layer2017) | the paper's library, by section: `Introduction`, `Embedding` (Section 2), `Features` (Section 3), `MDS` (Section 4), `NJ` (Section 5); `Tree/` holds paths, minimal spanning trees, splits and generalized splits; `Quartet` the quartet tree; `Bridge` the bridges to `Phylogenetics`; `Defs` the Challenge's definitions |
| [`Layer2017/External/`](Layer2017/External) | the cited results: Gascuel (1994) and Gascuel (1997) |
| [`Layer2017/Basic/`](Layer2017/Basic) | general lemmas on configurations, Gram matrices, positive semidefinite matrices and centroids |
| [`palomar/Layer2017/`](palomar/Layer2017) | the Palomar submission |
| [`docs/Layer2017/`](docs/Layer2017) | the report, the credits, the routes of the paper's arguments |
| [`scripts/`](scripts) | the audit and the checks |

## Related work and credits

- The square root embedding of tree metrics is due to de Vienne, Aguileta and Ollier (2011). Work
  that the paper does not cite bears on it: Theorem 2 was known in the language of negative type
  (Hjorth, Lisoněk, Markvorsen and Thomassen 1998); the configuration of all the nodes is, up to an
  isometry, Fiedler's simplex of the tree with the edge lengths as resistances; and by Stone and
  Griffing (2009) a first principal coordinate of the configuration of the taxa can be chosen that
  separates them along a split of the tree. DEPP (Jiang et al. 2023) uses the configuration; its
  successors build on DEPP. The repository of DEPP in this collection formalizes the part of
  Section 2 and Theorem 2 that concerns the taxa
  ([report, Section 10](docs/Layer2017/REPORT.md#10-the-paper-in-the-literature)).
- The formalization was written by Claude (Anthropic) in Claude Code, at the request of The-Anh
  Vu-Le, with the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill; how
  it was made is in [`docs/Layer2017/CREDITS.md`](docs/Layer2017/CREDITS.md).

## License

Apache-2.0: [LICENSE](LICENSE).
