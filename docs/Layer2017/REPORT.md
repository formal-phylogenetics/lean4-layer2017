# Audit of the paper and the formalization

Paper: M. Layer, J. A. Rhodes, *Phylogenetic trees and Euclidean embeddings*, J. Math. Biol. 74
(2017) 99–111, [doi:10.1007/s00285-016-1018-0](https://doi.org/10.1007/s00285-016-1018-0)
(published online 7 May 2016); arXiv [1605.01039](https://arxiv.org/abs/1605.01039) (v1, 3 May
2016). The published version and the arXiv TeX source have the same text, with different numbering:
the published Definition 1, Lemma 1, Theorem 1, Proposition 1, Theorem 2, Theorem 3 and Corollary 1
are the arXiv's 2.1, 2.2, 2.3, 2.4, 3.1, 3.2 and 3.3. The audit was made against the TeX source and
the published PDF. Numbers of results, equations and pages are the published version's. The labels
in backticks, which the Lean docstrings carry, are the TeX source's for the lemma, the theorems, the
proposition and the corollary; Definition 1, which has none there, and the other claims have labels
of their own ([`docs/Layer2017/paper_routes.tsv`](paper_routes.tsv)).

Status of the formalization:

- Every mathematical claim of the paper is stated and proved: Definition 1 to Corollary 1, the
  claims of the text between them, the four-point condition, Section 4 on multidimensional scaling,
  Section 5 on NJ and BIONJ, the claims of the footnote on de Vienne et al. (2011), of the captions
  of Figures 1 to 3, and of the conclusion on principal components. Section 9 lists the passages
  that are not formalized.
- The results that the paper cites in its proofs are proved: Gascuel (1994) and the variance
  computation of Gascuel (1997) in [`Layer2017/External/`](../../Layer2017/External), multidimensional scaling theory in the paper's
  library, the uniqueness of the tree of a metric from the library `Phylogenetics` (Section 2).
- `lake build` succeeds; the only `sorry`s are in the Challenge, by design;
  there is no `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration of the library depends
  only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- The Challenge, [`palomar/Layer2017/Challenge.lean`](../../palomar/Layer2017/Challenge.lean), states the main results in Mathlib's vocabulary;
  Comparator accepts the Solution, under the Lean and nanoda kernels.
- No statement of the paper had to change, except obvious misprints (E6). Half of the caption of
  Figure 3 is false and is formalized with a counterexample (E5).
- The proofs follow the paper's, except the sign rule of Theorem 1 (E1); the positive
  semidefiniteness of `H` proves in place the direction of multidimensional scaling theory that the
  paper cites (Section 7).

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E1: the proof of Theorem 1 states the sign of the coordinates reversed; the theorem holds. E5: Figure 3's caption says that the segment from `p` to the centroid `c` is orthogonal to the polyhedron of the other taxa; it need not be. |
| Gaps | E3: Corollary 1's converse, from orthogonality to generalized splits, is not argued; it holds. E4: Section 4's claim that small errors keep `Ĥ` positive semidefinite is not argued; it holds by Theorem 2. |
| Implicit steps | E2: the proof of Theorem 2 takes the base node inside the set, relying on the convention, stated after Proposition 1, that the choice of the base node changes the image only by an isometry; it does not recall the convention at that step. |
| Typos | E6: `v₁ = v₂`, `v₃ = v₄` for `v₃ = v₁`, `v₄ = v₂`; `ψ(X)` for `Ψ(X)`; `d(x₂, x₂)` for `d(x₂, x₃)`; `2(zᵢ − zⱼ)` for `2(zⱼ − zᵢ)`. |
| Missing hypotheses | Section 5: at least three taxa for BIONJ's centroid; footnote 1: a root that is not a taxon for `Σ` positive definite; Section 4: distinct taxa at distinct nodes for the perturbation, which the paper's labelling of leaves gives. |
| Redundant hypotheses | Theorem 3 does not need `L₁` and `L₂` disjoint. |
| Use of cited results | Gascuel 1994: used in the form quoted, which is correct for the NJ criterion. Gascuel 1997: correct. Multidimensional scaling theory: correct. De Vienne et al. 2011: the footnote's account of their argument is not compared with their paper; its mathematical claims are proved. |

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| Adding a constant to the dissimilarities of the new node does not change the later choices of the NJ criterion (`gascuel1994:shift`) | Section 5, p. 107, for the formula (2) and for dropping `λ(1 − λ)‖z₁ − z₂‖²` | O. Gascuel, Mol. Biol. Evol. 11 (1994) 961–963 | [`External.Gascuel1994.njCriterion_addConst`](../../Layer2017/External/Gascuel1994/Criterion.lean#L105), [`External.Gascuel1994.njCriterion_of_isShift`](../../Layer2017/External/Gascuel1994/Criterion.lean#L97), [`External.Gascuel1994.isMin_njCriterion_iff`](../../Layer2017/External/Gascuel1994/Criterion.lean#L114), [`External.Gascuel1994.isShift_join`](../../Layer2017/External/Gascuel1994/Criterion.lean#L133) | the formalization's own: a shift `δ'ᵢⱼ = δᵢⱼ + cᵢ + cⱼ` changes every value of the criterion by `−2 ∑ₖ cₖ`, and a join by the same formula keeps the shift. The note was not read; the statement is the one Layer and Rhodes quote. |
| The variance of `λδ₁ᵢ + (1 − λ)δ₂ᵢ`, with the covariance of Gascuel's Eq. (8) (`gascuel1997:objective`) | Section 5, p. 107, "The individual terms in this sum are approximations of the variances of the `δ_vi`" | O. Gascuel, Mol. Biol. Evol. 14 (1997) 685–695 | [`External.Gascuel1997.variance_center`](../../Layer2017/External/Gascuel1997/Variance.lean#L35), [`External.Gascuel1997.variance_center_model`](../../Layer2017/External/Gascuel1997/Variance.lean#L45) | Mathlib's variance of a sum and the bilinearity of the covariance |

Multidimensional scaling theory, which footnote 1 and Section 4 invoke, is a claim of the footnote
(`fn:mds`) and is proved in the paper's library: a symmetric matrix `D` with zero diagonal is the
matrix of squared distances of points of a Euclidean space exactly when `−½ F D F` is positive
semidefinite ([`exists_configuration_iff_posSemidef`](../../Layer2017/Introduction.lean#L44)). The argument is the classical one: `−½ F D F` is the Gram
matrix of the configuration centered at its centroid, and a positive semidefinite matrix that
annihilates `𝟙` is `MᵀM` for a matrix `M` with `n − 1` rows ([`Layer2017/Basic/`](../../Layer2017/Basic)).

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| The path `P_{v,u}` is unique, an edge lies on it exactly when it separates `v` from `u`, and the edges of `P_{v₁,v₂}` are those in exactly one of `P_{v,v₁}`, `P_{v,v₂}` | Lemma 1 and its proof | [`pathEdges_eq_of_isPath`](../../Layer2017/Tree/Path.lean#L50), [`mem_pathEdges_iff`](../../Layer2017/Tree/Path.lean#L77), [`mem_pathEdges_iff_xor`](../../Layer2017/Tree/Path.lean#L249) |
| The edges common to two paths form a path, traversed by both in the same direction or by the two in opposite directions | Theorem 1 | [`exists_pathEdges_inter`](../../Layer2017/Tree/Path.lean#L303), through the medians of three nodes ([`exists_median`](../../Layer2017/Tree/Path.lean#L259)), and [`common_orientation`](../../Layer2017/Tree/Path.lean#L322) |
| The minimal spanning tree of a set `L` of nodes is the union of the paths between them, and it has a leaf in `L` whose edge separates it from the rest of `L` | Theorems 2 and 3 | [`reachable_spanEdges`](../../Layer2017/Tree/Span.lean#L30), [`spanEdges_subset`](../../Layer2017/Tree/Span.lean#L42), [`exists_leaf_spanEdges`](../../Layer2017/Tree/Span.lean#L70) |
| `n` points span an affine space of dimension at most `n − 1`, and have a congruent copy in `ℝ^(n-1)` | end of Section 2 | [`finrank_vectorSpan_le`](../../Layer2017/Embedding.lean#L427), [`exists_euclideanSpace_fin_dist_eq`](../../Layer2017/Basic/Analysis/InnerProductSpace/Configuration.lean#L48) |
| "basic facts of Euclidean geometry": two configurations with the same distances, one affinely independent, differ by a unique isometry | after Theorem 2 | [`AffineIndependent.of_forall_dist_eq`](../../Layer2017/Basic/Analysis/InnerProductSpace/Configuration.lean#L101), [`existsUnique_isometryEquiv_of_dist_eq`](../../Layer2017/Basic/Analysis/InnerProductSpace/Configuration.lean#L129) |
| The distances between the taxa "determine the full tree" | Section 3, p. 104 | [`splitFamily_eq_of_treeDist_eq`](../../Layer2017/Bridge.lean#L167), from the library's [`Phylogenetics.TreeMetric.eq_of_treeMetric_eq`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/10b63503e039bd264af3d7a6f9b680b67d77fb00/Phylogenetics/Tree/Metric.lean#L386), which it attributes to Buneman (1971) |
| The splits of a tree are pairwise compatible, and a pairwise compatible system of splits is contained in the splits of a binary tree | Corollary 1 | [`pairwiseCompatible_splitSides`](../../Layer2017/Tree/Binary.lean#L145), [`exists_binaryPhyloTree`](../../Layer2017/Tree/Binary.lean#L510), through the library's Splits Equivalence Theorem ([`Phylogenetics.Tree.SplitsEquivalence`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/10b63503e039bd264af3d7a6f9b680b67d77fb00/Phylogenetics/Tree/SplitsEquivalence.lean)) |
| The "well-known 4-point condition" for a generalized split | Section 3, p. 105 | proved from Corollary 1: [`Layer2017.four_point`](../../Layer2017/Features.lean#L476) |
| A factor `X` of `H = XᵀX` is determined up to an orthogonal matrix on the left | Section 4 | [`exists_orthogonal_of_gram_eq`](../../Layer2017/MDS.lean#L276) (the paper argues only that `QX` is another factor) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Gascuel 1994 | Section 5, p. 107 | Correct as quoted, for the criterion of neighbor joining `Q(i, j) = (r − 2)δᵢⱼ − ∑ₖ δᵢₖ − ∑ₖ δⱼₖ`. The note itself was not read, so the quotation is not compared with it. |
| Gascuel 1997 | Section 5, p. 107 | Correct: under the covariance of Gascuel's Eq. (8), each term of (3) is the variance of `δ_vi`; the paper drops the factor `1/s` of the model, which does not change the minimizing `λ`. |
| Multidimensional scaling theory | footnote 1; Section 4 | Correct ([`exists_configuration_iff_posSemidef`](../../Layer2017/Introduction.lean#L44)). |
| De Vienne et al. 2011 | Introduction, footnote 1, Section 4 | The footnote says that de Vienne et al. "suggest that `H = Σ`". Their paper was not read for this audit; the footnote's mathematical claims are proved (Section 8). |
| Saitou and Nei 1987; Studier and Keppler 1988 | Section 5 | Context: NJ joins a cherry of the tree of a tree metric. The formalization takes the joined pair as a generalized split, as a cherry is; the library `Phylogenetics` proves that NJ's choice is a cherry of a binary tree metric ([`Phylogenetics.NJ.cherry_of_isQMin`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/10b63503e039bd264af3d7a6f9b680b67d77fb00/Phylogenetics/Tree/NeighborJoining.lean#L1544)). |
| Layer 2014 (master's thesis) | Section 5, p. 109 | The claim it supports, that the objectives of the new algorithms are expressed by the dissimilarities, is proved by the identity `‖∑ₖ aₖ zₖ‖² = −½ ∑ₖₗ aₖ aₗ δₖₗ` for `∑ₖ aₖ = 0` ([`norm_sum_smul_eq`](../../Layer2017/NJ.lean#L510)). The thesis was not read. |

The other citations give context and are used in no proof: de Vienne et al. (2012) on PCA, Critchley
and Fichet (1994) on distance geometry, WEIGHBOR (Bruno et al. 2000), Felsenstein (1985) on
independent contrasts, and the methods of species tree inference of the conclusion (Liu et al. 2009,
2010; Mossel and Roch 2010; Liu and Yu 2011; Jewett and Rosenberg 2012; Allman et al. 2013).

## 3. Errors and gaps in the paper

### E1. The sign rule in the proof of Theorem 1, p. 102

The proof reads (TeX line 144): "Letting `v'` denote the node on `P` closest to `v`, the sign of such
an `e`-coordinate in both these vectors is positive if `e` falls before `v'` in `P`, and negative if
after."

By Lemma 1, the `e`-coordinate of `Ψ_v(v₂) − Ψ_v(v₁)` is `−√w(e)` when `e ∈ P_{v,v₁}` and
`e ∉ P_{v,v₂}`, and `√w(e)` in the opposite case. The path from `v` to `v'` meets `P` only at `v'`, so
it does not use `e`, and `v` lies on the same side of `e` as `v'`. An edge `e` of `P` that falls
before `v'` (in the direction from `v₁` to `v₂`) has `v'` on the side of `v₂`, hence `v` too; so `e`
separates `v` from `v₁` and not from `v₂`, and its coordinate is `−√w(e)`. The coordinate is
negative before `v'` and positive after: the rule is reversed. Figure 1 shows it: with base node the
center `v` of the star, `Ψ_v(x₂) − Ψ_v(x₁) = (−√w₁, √w₂, 0)`, and on `P = P_{x₁,x₂}`, where
`v' = v`, the edge `vx₁` falls before `v'` and has the coordinate `−√w₁`.

The argument only needs that the two vectors have the same sign on each edge of `P`, which holds
with the corrected rule, so Theorem 1 holds. The formal proof determines the sign by the side of the
edge that contains `v` ([`coord_of_mem_pathDarts`](../../Layer2017/Embedding.lean#L179)), which is the corrected rule (Section 7);
[`Layer2017.theorem1`](../../Layer2017/Embedding.lean#L230) says so in its docstring.

### E2. The base node in the proof of Theorem 2, pp. 103–104

After Proposition 1 the paper sets a convention (TeX line 166): "Since the choice of the base node
only changes the image of the square root embedding by a Euclidean isometry, we generally suppress
the `v` in the notation, writing `Ψ = Ψ_v`." Theorem 2 is stated for `Ψ`, so for any base node. The
proof chooses the base node inside the set (TeX line 190): "Choose `w ∈ L` to be any leaf of the
subtree of `T` spanned by `L`, `e` to be the edge in that subtree containing `w`, and `v ∈ L` with
`v ≠ w`. Let the square root embedding be given by `Ψ_v`." It then applies the induction hypothesis
to `L' = L ∖ {w}` with that base node, and concludes for `Ψ`. Both steps rely on the convention: the
dimension of the affine span does not depend on the base node, since changing it is an isometry
(Proposition 1). The proof does not recall the convention at that step: an implicit use of the
paper's own statement, not a gap. The formal proof makes the step explicit
([`theorem2_affineIndependent`](../../Layer2017/Features.lean#L148) uses
[`exists_isometry_base`](../../Layer2017/Embedding.lean#L373)), and the route check records it. The
step can also be avoided (Section 11).

### E3. The converse of Corollary 1, p. 105

The corollary is introduced by (TeX lines 259–260): "Since a generalized split gives sets of taxa
whose minimal spanning trees contain no common edges, we immediately obtain:", followed by
"`X₁|X₂` is a generalized split of the tree `T` if, and only if, either (and hence both) of the
following hold". With Theorem 3, the sentence gives one direction: a generalized split satisfies (a)
and (b). The converse, that a bipartition whose sides have minimal spanning trees with no common
edge is a generalized split, is not argued, and the sentence's own premise is asserted without
proof.

Both directions hold. A split of a binary refinement of `T` is compatible with every split of `T`,
which are splits of the refinement too; and a bipartition is compatible with every split of `T`
exactly when the minimal spanning trees of its sides have no edge in common
([`spanEdges_disjoint_iff_compatible`](../../Layer2017/Tree/Refinement.lean#L66), [`compatible_of_isGeneralizedSplit`](../../Layer2017/Tree/Refinement.lean#L37)). Conversely, the splits of
`T` and such a bipartition form a pairwise compatible system, which extends to a maximal one; its
tree, given by the Splits Equivalence Theorem, is binary, and contains the splits of `T` and the
bipartition ([`exists_binaryPhyloTree`](../../Layer2017/Tree/Binary.lean#L510), [`isGeneralizedSplit_of_compatible`](../../Layer2017/Tree/Refinement.lean#L44)). The formalization proves
the corollary as stated ([`Layer2017.corollary1`](../../Layer2017/Features.lean#L396)).

### E4. The perturbation of the distances in Section 4, p. 106

"With only an estimate `D̂ ≈ D` of the true distances, one can still attempt to apply the same
procedure to `D̂`. If the errors are not too large, then `Ĥ = −½ F D̂ F` will also be positive
semidefinite and the desired matrix factorization will still exist." (TeX lines 293–295.)

The claim is not argued, and it does not follow from `H` being positive semidefinite: a positive
semidefinite matrix with a kernel can be perturbed into one that is not. It holds here for symmetric
estimates. Both `H` and `Ĥ` send `𝟙` to `0`, since `F𝟙 = 0`. On the vectors orthogonal to `𝟙`, `H`
is positive definite: it is the Gram matrix of the configuration centered at its centroid, which
spans `n − 1` dimensions by Theorem 2 when the taxa are at distinct nodes. A small enough symmetric
perturbation keeps it positive on those vectors ([`exists_posSemidef_of_near`](../../Layer2017/MDS.lean#L313), through
[`AffineIndependent.exists_pos_mul_sq_norm_le`](../../Layer2017/Basic/Analysis/Normed/Module/FiniteDimension.lean#L50)).
When `D̂` also has a zero diagonal, as an estimate of distances does, the columns of the factor
realize `D̂` exactly as squared distances ([`dist_columns_sq`](../../Layer2017/MDS.lean#L339)).

### E5. The two segments of Figure 3, p. 109

The caption reads (TeX lines 366–367): "In this schematic depiction the other embedded taxa are
represented as the vertices of a polygon, but should be vertices of an `(n−3)`-dimensional
polyhedron. The two line segments drawn here would then be orthogonal to all directions in that
polyhedron." The figure draws the segment `Ψ(x₁)Ψ(x₂)` and the segment from `p`, the point of
`Ψ(x₁)Ψ(x₂)` closest to the centroid `c` of the other taxa, to `c`.

For `Ψ(x₁)Ψ(x₂)` the claim holds: when `x₁` and `x₂` form a cherry, or more generally a generalized
split, it is Corollary 1 (a) ([`fig3_orthogonal`](../../Layer2017/NJ.lean#L179)). For the segment from `p` to `c` it is false. Take
the quartet tree with the cherries `{x₁, x₂}` at the node `u` and `{x₃, x₄}` at `u'`, the edge `uu'`,
all lengths `1` except `2` on the pendant edge of `x₄`, and the base node `u`. In the coordinates of
the edges `ux₁, ux₂, u'x₃, u'x₄, uu'`:

- `Ψ(x₁) = (1, 0, 0, 0, 0)`, `Ψ(x₂) = (0, 1, 0, 0, 0)`, `Ψ(x₃) = (0, 0, 1, 0, 1)`,
  `Ψ(x₄) = (0, 0, 0, √2, 1)`;
- `c = (0, 0, ½, √2/2, 1)`, and `‖λΨ(x₁) + (1 − λ)Ψ(x₂) − c‖² = λ² + (1 − λ)² + 7/4` is least at
  `λ = ½`, so `p = (½, ½, 0, 0, 0)`;
- `(p − c) · (Ψ(x₃) − Ψ(x₄)) = (½, ½, −½, −√2/2, −1) · (0, 0, 1, −√2, 0) = −½ + 1 = ½ ≠ 0`.

[`fig3_not_orthogonal`](../../Layer2017/NJ.lean#L548) proves this on the tree [`quartet`](../../Layer2017/Features.lean#L256), whose taxa `0`, `1`, `2`, `3` are
`x₁, …, x₄` and whose nodes `4` and `5` are `u` and `u'`, with the lengths [`fig3Length`](../../Layer2017/NJ.lean#L542). The text of
Section 5 does not use the false half: the separation `g(λ, μ) = f̃(λ) + G(μ)` that gives the third
algorithm's `λ` needs only the orthogonality of `Ψ(x₁)Ψ(x₂)` ([`gObjective_eq`](../../Layer2017/NJ.lean#L362)).

### E6. Typos

- p. 102 (TeX line 145): "Taking `v_1=v_2` and `v_3=v_4`, the last claim follows." [sic] Both
  vectors are then `0`; the claim follows from Eq. (1) with `v₃ = v₁` and `v₄ = v₂`
  ([`Layer2017.theorem1_norm`](../../Layer2017/Embedding.lean#L304)).
- p. 104 (TeX line 219): "the point configuration `ψ(X)`" [sic], for `Ψ(X)`.
- p. 105 (TeX line 272): "`d(x_1, x_4) + d(x_2, x_2)`" [sic], for `d(x₁, x₄) + d(x₂, x₃)`
  ([`Layer2017.four_point`](../../Layer2017/Features.lean#L476)).
- p. 108 (TeX line 344): "`(λ_1−λ_2)(z_1−z_2)·2(z_i−z_j)=0`" [sic]: the difference is
  `(λ₁ − λ₂)(z₁ − z₂) · 2(zⱼ − zᵢ)`, of the opposite sign. The step only uses that it is `0`
  ([`njUpdateTilde_sub_sub`](../../Layer2017/NJ.lean#L135)).

## 4. Missing hypotheses

The statements below are false without a condition that the paper leaves implicit. Each condition is
part of the paper's setting, and the formalization states it.

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Section 5, p. 108: BIONJ's `λ` minimizes `f̃` | At least three taxa | With two taxa, `f ≡ 0` is least at every `λ`, and there is no other point to take the centroid of; with `z₁ = 0`, `z₂ = 1` in `ℝ` and the centroid of no point read as `0`, `f̃(λ) = (1 − λ)²` is least only at `λ = 1` | `hn : 3 ≤ Fintype.card ι` in [`isMinOn_bionjObjective_iff`](../../Layer2017/NJ.lean#L326), [`exists_isMinOn_gObjective`](../../Layer2017/NJ.lean#L429), [`Layer2017Challenge.bionj_centroid`](../../palomar/Layer2017/Challenge.lean#L233) |
| Footnote 1: `Σ` is positive definite | The root is not a taxon | Rooted at the taxon `x`, the path from the root to `x` is empty, so the row of `x` in `Σ` is `0` | `hρ : ρ ∉ Set.range φ` in [`rootCovariance_posDef`](../../Layer2017/Introduction.lean#L81) |
| Section 4, p. 106: the perturbation | Distinct taxa are at distinct nodes, as the paper's "leaves uniquely labelled by the taxa" says | Two taxa `x`, `y` at one node and a third taxon `z`: `D` has two equal rows, and the symmetric `D̂` with zero diagonal, equal to `D` but `D̂_xz = D̂_zx = d(x, z) + ε`, has `vᵀĤv = 0` and `Ĥv ≠ 0` for `v = e_x − e_y`, so it is not positive semidefinite, however small `ε` (on three taxa with `d(x, z) = 1` and `ε = 10⁻³`, its nonzero eigenvalues have product `−8.3 · 10⁻⁸`) | `hφ : Function.Injective φ` in [`exists_posSemidef_of_near`](../../Layer2017/MDS.lean#L313) and [`rank_doublyCentered`](../../Layer2017/Introduction.lean#L156) |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Theorem 3 | `L₁` and `L₂` disjoint | [`Layer2017.theorem3`](../../Layer2017/Features.lean#L290) drops it; [`Layer2017Challenge.theorem3`](../../palomar/Layer2017/Challenge.lean#L172) keeps it, as the paper states it. The paper itself applies the theorem with `L₁ = {v₁, v₂}` and `L₂ = {w}` to show that no angle is obtuse, which needs `w ∉ {v₁, v₂}` under the printed hypothesis; [`angle_le_pi_div_two`](../../Layer2017/Features.lean#L374) holds for every `w`. |

Statements of the library that are not claims of the paper omit hypotheses their proofs do not use:
the positivity of the edge lengths from [`dist_columns`](../../Layer2017/MDS.lean#L283) (the columns
of any factor of `H` realize the distances `√d`, whatever the lengths), the bound on the number of
taxa from [`isSplitFamily_splitFamily`](../../Layer2017/Bridge.lean#L74), and a condition on the joined node from
[`External.Gascuel1994.isShift_join`](../../Layer2017/External/Gascuel1994/Criterion.lean#L133).

## 6. How the formalization reads the paper

- **Trees.** A metric tree is a Mathlib `SimpleGraph` `T` on a finite type of nodes `V` that is a tree
  (`SimpleGraph.IsTree`), with lengths `w : Sym2 V → ℝ` positive on its edges; the values of `w`
  off the edges play no role. A phylogenetic tree on the taxa `X` is `IsPhyloTree T φ`: `φ : X → V`
  is injective and its image is the set of leaves (the nodes of degree one). Nodes of degree two are
  allowed, so a root inside an edge is a node of degree two that divides the edge.
- **Paths.** `pathEdges T v u` is the set of edges of the path from `v` to `u`, taken as the bypass of
  a walk from `v` to `u`, and `pathDarts T v u` the same edges oriented from `v` to `u`. In a tree
  this is the unique path ([`pathEdges_eq_of_isPath`](../../Layer2017/Tree/Path.lean#L50)).
- **The embedding.** `Ψ_v` maps to the Euclidean space with one coordinate for each edge,
  `EuclideanSpace ℝ T.edgeSet` ([`sqrtEmbedding`](../../palomar/Layer2017/Challenge.lean#L57)). The paper's `ℝ^(m-1)` is reached through an ordering
  `o : Fin (m − 1) ≃ T.edgeSet` of the edges ([`sqrtEmbeddingFin`](../../palomar/Layer2017/Challenge.lean#L63)), which exists ([`exists_edgeOrdering`](../../Layer2017/Embedding.lean#L57))
  and only renames the coordinates ([`sqrtEmbeddingFin_eq`](../../Layer2017/Embedding.lean#L65)).
- **Theorem 1.** "The subpath oriented in the same direction in both paths" is read as: every dart of
  `P_{v₁,v₂}` whose edge lies on `P_{v₃,v₄}` is a dart of `P_{v₃,v₄}`; "oppositely oriented", with
  the reversed darts. [`Layer2017.theorem1`](../../Layer2017/Embedding.lean#L230) gives both signs, [`theorem1_orientation`](../../Layer2017/Embedding.lean#L293) shows that one case always
  applies, and [`Layer2017.theorem1_subpath`](../../Layer2017/Embedding.lean#L299) that the common edges are those of a path.
- **Proposition 1.** "A reflection `R` in some coordinates" is the map that changes the sign of the
  coordinates of a set `S` ([`coordReflection`](../../Layer2017/Embedding.lean#L41)).
- **Dimensions and orthogonality.** The dimension of the affine span is the `finrank` of its
  direction, `vectorSpan`. Theorem 2 is stated for a nonempty set `L` (`n ≥ 1`), and
  [`theorem2_affineIndependent`](../../Layer2017/Features.lean#L148) gives the affine independence for any set. Orthogonal affine spans are
  spans whose directions are orthogonal. "Form an acute or right angle" is
  `InnerProductGeometry.angle x y ≤ π/2`, equivalent to `0 ≤ x · y`, zero vectors included
  ([`angle_le_pi_div_two_iff`](../../Layer2017/Features.lean#L41)).
- **Minimal spanning trees.** The edges of the minimal spanning tree of `L` are the edges of the paths
  between nodes of `L` ([`spanEdges`](../../palomar/Layer2017/Challenge.lean#L69)); they connect `L`, and every set of edges that connects `L`
  contains them ([`reachable_spanEdges`](../../Layer2017/Tree/Span.lean#L30), [`spanEdges_subset`](../../Layer2017/Tree/Span.lean#L42)).
- **Generalized splits.** "A bipartition of the taxa `X` induced by deleting an edge from some binary
  refinement of `T`" is `IsGeneralizedSplit T φ X₁`: there is a binary phylogenetic tree `T'` on the
  nodes `Fin k`, with the same taxa, whose splits contain those of `T`, and `X₁` is the side of an
  edge of `T'`. A refinement is read through its splits, which the Splits Equivalence Theorem
  justifies. The bipartition `X₁ | X₁ᶜ` has two nonempty sides.
- **Section 4.** `X` is a real matrix with rows `Fin (n − 1)` and columns the taxa; its columns are
  points of `ℝ^(n-1)`. The perturbation claim is read as: there is `ε > 0` such that every symmetric
  `D̂` within `ε` of `D` in each entry has `Ĥ` positive semidefinite and `Ĥ = X̂ᵀX̂`. "A point
  configuration approximating the true one" is read as: for `D̂` with zero diagonal, the columns of
  `X̂` realize `D̂` exactly as squared distances, and `D̂` is within `ε` of the tree distances
  ([`dist_columns_sq`](../../Layer2017/MDS.lean#L339)).
- **Footnote 1.** `Σ` is the matrix of the lengths of the paths that the paths from the root `ρ` to
  two taxa share ([`rootCovariance`](../../Layer2017/Introduction.lean#L59)), which is the covariance of Brownian motion with unit rate run from
  the root along the tree; the diffusion itself is not formalized. It is the Gram matrix of `Ψ_ρ`
  ([`rootCovariance_eq_inner`](../../Layer2017/Introduction.lean#L64)). "`Σ` depends on the root location" is shown on the quartet tree
  ([`rootCovariance_ne`](../../Layer2017/Introduction.lean#L116)); `H` is a function of `D` alone.
- **Section 5.** The dissimilarities are those of any configuration `z` in a real inner product space,
  `δᵢⱼ = ‖zᵢ − zⱼ‖²`; "a dissimilarity that is actually a tree metric" adds `‖zᵢ − zⱼ‖² = d(xᵢ, xⱼ)`.
  The joined taxa `x₁`, `x₂` are a hypothesis: `{x₁, x₂}` is a generalized split, as a cherry is.
  "Would lead to the same tree topology" is read through Gascuel (1994): the two matrices after the
  join differ by a shift ([`isShift_njUpdateTilde`](../../Layer2017/NJ.lean#L84), [`isShift_join_lambda`](../../Layer2017/NJ.lean#L205)), and a shift changes every
  value of the criterion by the same amount and survives later joins
  ([`External.Gascuel1994.njCriterion_of_isShift`](../../Layer2017/External/Gascuel1994/Criterion.lean#L97), [`External.Gascuel1994.isShift_join`](../../Layer2017/External/Gascuel1994/Criterion.lean#L133)). The variances
  of Gascuel's model are hypotheses on two random variables of finite variance, with variances
  `δ₁ᵢ`, `δ₂ᵢ` and the covariance of Eq. (8) ([`bionj_variance`](../../Layer2017/NJ.lean#L342)). "BIONJ and the new algorithm would
  produce exactly the same `λ`" is read both ways: the `λ` of a minimizer of `g` minimizes `f̃`
  ([`isMinOn_gObjective`](../../Layer2017/NJ.lean#L412)), and every minimizer of `f̃` is the `λ` of a minimizer of `g`
  ([`exists_isMinOn_gObjective`](../../Layer2017/NJ.lean#L429)).
- **The figures.** Figure 1's tree is the star [`star3`](../../Layer2017/Embedding.lean#L74) on `Fin 4`, with center `0`; Figure 2's and the
  footnote's examples use [`quartet`](../../Layer2017/Features.lean#L256) on `Fin 6`. "All 6 vertices of the tree can be embedded only in
  5-dimensional space" is read as: a configuration of `n` nodes in `ℝ^k` with the distances `√d` has
  `n ≤ k + 1` ([`card_le_of_configuration`](../../Layer2017/Features.lean#L240)).
- **The conclusion.** "Some loss of information in focusing on only some principal components" is
  read as: `H` has rank `n − 1`, so every principal component of the centered configuration has
  positive variance ([`rank_doublyCentered`](../../Layer2017/Introduction.lean#L156)).

Corrections of obvious misprints (E6): [`Layer2017.four_point`](../../Layer2017/Features.lean#L476) states `d(x₂, x₃)`, and
[`njUpdateTilde_sub_sub`](../../Layer2017/NJ.lean#L135) the sign `2(zⱼ − zᵢ)`. No other statement of the paper was changed.

## 7. Departures from the paper's proofs

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| Theorem 1, Eq. (1) | The coordinates of the two vectors on an edge `e` of `P` are both `±√w(e)`, with the sign given by the position of `e` before or after `v'`, the node of `P` closest to `v` | The same argument, with the sign given by the side of `e` that contains `v` ([`coord_of_mem_pathDarts`](../../Layer2017/Embedding.lean#L179)) | The paper's rule is reversed (E1). For an edge of `P`, the side that contains `v` is the side that contains `v'`, so this is the corrected rule, stated without `v'` | E1 |

Section 4's claim that `H` is positive semidefinite (`sec4:psd`) follows the paper's argument, and
proves in place the result it cites. The paper deduces the claim from the existence of the
configuration (Theorem 1) by multidimensional scaling theory; the proof shows that the configuration
of Theorem 1, centered at its centroid, has Gram matrix `H`
([`doublyCentered_eq_gram`](../../Layer2017/MDS.lean#L143)), which is how that theory proves the
direction the claim uses. The full criterion is
[`exists_configuration_iff_posSemidef`](../../Layer2017/Introduction.lean#L44) (`fn:mds`).

## 8. What each result depends on

Generated from [`scripts/Audit.lean`](../../scripts/Audit.lean), which also checks that every declaration of the library uses only
[`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound). The last column lists the results of
[`Layer2017/External/`](../../Layer2017/External) that each proof uses.

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| Introduction: the configuration of the taxa | [`exists_configuration_sqrt`](../../Layer2017/Introduction.lean#L166) | none |
| Footnote 1: the criterion of multidimensional scaling | [`exists_configuration_iff_posSemidef`](../../Layer2017/Introduction.lean#L44) | none |
| Footnote 1: `Σ` positive definite | [`rootCovariance_posDef`](../../Layer2017/Introduction.lean#L81) | none |
| Footnote 1: `H` not positive definite | [`not_posDef_doublyCentered`](../../Layer2017/Introduction.lean#L105) | none |
| Footnote 1: `Σ` depends on the root | [`rootCovariance_ne`](../../Layer2017/Introduction.lean#L116) | none |
| Footnote 1: `H = FΣF` | [`doublyCentered_eq`](../../Layer2017/Introduction.lean#L139) | none |
| Figure 1 | [`fig1`](../../Layer2017/Embedding.lean#L78) | none |
| Lemma 1 | [`lemma1`](../../Layer2017/Embedding.lean#L153), [`lemma1_ne_zero`](../../Layer2017/Embedding.lean#L166) | none |
| Theorem 1 | [`Layer2017.theorem1`](../../Layer2017/Embedding.lean#L230), [`theorem1_orientation`](../../Layer2017/Embedding.lean#L293), [`Layer2017.theorem1_subpath`](../../Layer2017/Embedding.lean#L299), [`Layer2017.theorem1_norm`](../../Layer2017/Embedding.lean#L304) | none |
| Section 2: Eq. (1) does not depend on the base node | [`inner_sqrtEmbedding_base`](../../Layer2017/Embedding.lean#L316) | none |
| Proposition 1 | [`Layer2017.proposition1`](../../Layer2017/Embedding.lean#L354), [`proposition1_fin`](../../Layer2017/Embedding.lean#L361) | none |
| Section 2: base node, order of the edges, signs | [`exists_isometry_base`](../../Layer2017/Embedding.lean#L373), [`sqrtEmbeddingFin_reorder`](../../Layer2017/Embedding.lean#L384), [`exists_isometry_signed`](../../Layer2017/Embedding.lean#L409) | none |
| Section 2: the configuration in `ℝ^(n-1)` | [`exists_configuration`](../../Layer2017/Embedding.lean#L437) | none |
| Theorem 2 | [`Layer2017.theorem2`](../../Layer2017/Features.lean#L206), [`theorem2_affineIndependent`](../../Layer2017/Features.lean#L148) | none |
| Section 3: the unique isometry | [`existsUnique_isometry`](../../Layer2017/Features.lean#L216) | none |
| Figure 2 | [`card_le_of_configuration`](../../Layer2017/Features.lean#L240), [`angle_lt_pi_div_two_of_sep`](../../Layer2017/Features.lean#L278) | none |
| Theorem 3 | [`Layer2017.theorem3`](../../Layer2017/Features.lean#L290) | none |
| Section 3: no obtuse angle | [`angle_le_pi_div_two`](../../Layer2017/Features.lean#L374) | none |
| Section 3: generalized splits | [`spanEdges_disjoint_of_isGeneralizedSplit`](../../Layer2017/Features.lean#L387) | none |
| Section 3: the distances determine the tree | [`splitFamily_eq_of_treeDist_eq`](../../Layer2017/Bridge.lean#L167) | none (the library's [`Phylogenetics.TreeMetric.eq_of_treeMetric_eq`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/10b63503e039bd264af3d7a6f9b680b67d77fb00/Phylogenetics/Tree/Metric.lean#L386)) |
| Corollary 1 | [`Layer2017.corollary1`](../../Layer2017/Features.lean#L396) | none |
| Section 3: the four-point condition | [`Layer2017.four_point`](../../Layer2017/Features.lean#L476), [`four_point_eq_iff`](../../Layer2017/Features.lean#L420), [`four_point_le_iff`](../../Layer2017/Features.lean#L445) | none |
| Section 4 | [`doublyCentered_posSemidef`](../../Layer2017/MDS.lean#L250), [`exists_factorization`](../../Layer2017/MDS.lean#L262), [`exists_orthogonal_of_gram_eq`](../../Layer2017/MDS.lean#L276), [`dist_columns`](../../Layer2017/MDS.lean#L283), [`sum_columns`](../../Layer2017/MDS.lean#L292), [`exists_posSemidef_of_near`](../../Layer2017/MDS.lean#L313), [`dist_columns_sq`](../../Layer2017/MDS.lean#L339) | none |
| Section 5: Eq. (2) in the configuration, dropping the constant, the point of the segment | [`njUpdate_eq`](../../Layer2017/NJ.lean#L64), [`isShift_njUpdateTilde`](../../Layer2017/NJ.lean#L84), [`dist_segmentPoint`](../../Layer2017/NJ.lean#L106) | none |
| Section 5: any `λ` | [`njUpdateTilde_sub_eq`](../../Layer2017/NJ.lean#L259), [`isShift_join_lambda`](../../Layer2017/NJ.lean#L205) | none |
| Section 5: BIONJ and the centroid | [`bionjObjective_eq`](../../Layer2017/NJ.lean#L272), [`isMinOn_bionjObjective_iff`](../../Layer2017/NJ.lean#L326) | none |
| Section 5: the variances | [`bionj_variance`](../../Layer2017/NJ.lean#L342) | [`External.Gascuel1997.variance_center_model`](../../Layer2017/External/Gascuel1997/Variance.lean#L45) |
| Section 5: BIONJ and the third algorithm; Layer (2014) | [`isMinOn_gObjective`](../../Layer2017/NJ.lean#L412), [`norm_sum_smul_eq`](../../Layer2017/NJ.lean#L510) | none |
| Figure 3 | [`fig3_orthogonal`](../../Layer2017/NJ.lean#L179), [`fig3_not_orthogonal`](../../Layer2017/NJ.lean#L548) | none |
| Conclusion: the rank of `H` | [`rank_doublyCentered`](../../Layer2017/Introduction.lean#L156) | none |

The route check ([`scripts/route_check.py`](../../scripts/route_check.py)) compares the results that each formal proof uses with
those that the paper's argument uses. It passes, with the differences recorded in
[`docs/Layer2017/route_differences.tsv`](route_differences.tsv), each with its reason:

- Theorem 2 uses Proposition 1, through the convention stated after it, which its proof does not
  recall (E2).
- The remark after Theorem 2, Figure 2 and the conclusion use Theorem 1 for the distances of the
  configurations they compare.
- Section 4's positive semidefiniteness does not go through the criterion of multidimensional
  scaling (Section 7).
- Dropping the constant in Section 5 gives the shift that is the hypothesis of Gascuel's result
  (Section 6).
- "Any choice of `λ`" uses Corollary 1 (a) and the four-point equality, where the paper names
  Theorem 3 (a): for the joined pair and the other taxa, the orthogonality of Theorem 3 is that of
  Corollary 1.

## 9. Not formalized

- **Simulations** (Section 5, pp. 109–110): the performance of the third and fourth algorithms
  against BIONJ on simulated sequences, and their computational cost.
- **The conclusion's remarks** (p. 110): "Though we omit details, the independent contrasts introduced
  by Felsenstein (1985) in relation to such a model can be seen as closely tied to computing a
  particular set of orthogonal directions in the point configuration space, and inference of states
  at internal nodes of a tree reduces to linear interpolation in the configuration space." The paper
  gives no statement precise enough to formalize (Section 11).
- **Announcements without a precise statement.** After the perturbation of Section 4, "the various
  properties outlined in the previous section will hold only approximately"; the fourth algorithm
  of Section 5, described in words only (its objective is covered by [`norm_sum_smul_eq`](../../Layer2017/NJ.lean#L510)); the
  caption of Figure 2 on how the drawing was made ("The tree shown inside the tetrahedron is the
  projection of the tree in 5-space onto the 3-space spanned by the leaves; distances along it are
  not those of the 5-dimensional embedding"), whose mathematical content, that the internal nodes lie
  outside the span of the leaves, is Theorem 2.
- **Context:** the citations of Section 2 that give context.

## 10. The paper in the literature

Searched on 2026-12-13: Crossref, Semantic Scholar and OpenAlex for the works that cite the paper;
arXiv and web search for results on the square roots of tree metrics, negative type, effective
resistance and the spectra of tree metrics, and for formalizations; and the repositories of this
collection.

### Before the paper

- **Euclidean distance geometry.** A symmetric matrix of squared distances is Euclidean exactly when
  its doubly centered form is positive semidefinite: Schoenberg
  ([Ann. Math. 36, 1935](https://doi.org/10.2307/1968654)) and Young and Householder
  ([Psychometrika 3, 1938](https://doi.org/10.1007/BF02287916)), the basis of classical
  multidimensional scaling. A metric whose square root is Euclidean is said to be of negative type;
  every `ℓ₁` metric is, and tree metrics are `ℓ₁` metrics, sums of the metrics of their splits (Deza
  and Laurent, [*Geometry of Cuts and Metrics*, 1997](https://doi.org/10.1007/978-3-642-04295-9)).
  This gives the existence of the configuration, as the paper notes, pointing to the survey of
  Critchley and Fichet ([Lecture Notes in Statistics 93, 1994](https://doi.org/10.1007/978-1-4612-2686-4_2)).
- **Theorem 2, in the language of negative type.** Hjorth, Lisoněk, Markvorsen and Thomassen
  ([Linear Algebra Appl. 270, 1998](https://doi.org/10.1016/S0024-3795(97)00242-5)) list all trees
  among the finite metric spaces of strictly negative type; Doust and Weston
  ([J. Funct. Anal. 254, 2008](https://doi.org/10.1016/j.jfa.2008.01.013)) state it as "finite
  metric trees have strict 1-negative type", crediting Hjorth et al., and quantify it. A finite metric
  space has strictly negative type exactly when the points of its square root configuration are
  affinely independent, so for the nodes of a tree with positive edge lengths this is Theorem 2. The
  paper does not cite this work, and this audit read only the abstracts and Doust and Weston's
  account, not Hjorth et al.'s proof.
- **Effective resistance.** With the edge lengths read as resistances, the tree distance between two
  nodes is their effective resistance, a metric on the nodes of any connected graph (Klein and
  Randić, [J. Math. Chem. 12, 1993](https://doi.org/10.1007/BF01164627)), and
  `R_uv = (e_u − e_v)ᵀ L⁺ (e_u − e_v)` for the Laplacian `L` with conductances `1/w(e)`. So
  `−½ F D F` on all the nodes of the tree is `L⁺`, and Section 2's configuration of the nodes is, up
  to an isometry, Fiedler's simplex of the weighted tree, whose squared edge lengths are the
  effective resistances (Fiedler,
  [*Matrices and Graphs in Geometry*, 2011](https://doi.org/10.1017/CBO9780511973611); Devriendt,
  [Linear Algebra Appl. 639, 2022](https://doi.org/10.1016/j.laa.2022.01.002)). That it is a
  simplex, its vertices affinely independent, is Theorem 2 for all the nodes. On the taxa,
  `−½ F D F` is the pseudo-inverse of the Schur complement of `L` onto the leaves, since the Schur
  complement keeps the effective resistances between the remaining nodes (Dörfler and Bullo,
  [IEEE Trans. Circuits Syst. I 60, 2013](https://doi.org/10.1109/TCSI.2012.2215780)); this identity
  was also checked numerically for this audit. Stone and Griffing
  ([Linear Algebra Appl. 431, 2009](https://doi.org/10.1016/j.laa.2009.06.024)) showed that a
  Fiedler vector of that Schur complement can be chosen that splits the leaves along an edge of the
  tree (in the form restated by Aizenbud et al.,
  [arXiv 2102.13276](https://arxiv.org/abs/2102.13276), Theorem 4.3; checked numerically here on
  random trees), so a first principal coordinate of the configuration of the taxa can be chosen that
  separates them by a split of the tree, and when the largest eigenvalue of `H` is simple, the first
  principal coordinate does. The eigenvalue need not be simple: on the star with four leaves and
  unit lengths, `H = F`, and its eigenvector `(1, 1, −1, −1)` separates the taxa by `01 | 23`, which
  is not a split of the star. This bears on the conclusion's remark that the embedding shows how the
  tree is reflected in individual principal components. Griffing, Lynch and Stone
  ([Linear Algebra Appl. 438, 2013](https://doi.org/10.1016/j.laa.2012.10.005)) relate the other
  eigenvectors to the tree. The paper cites none of this work.
- **De Vienne, Aguileta and Ollier** ([Syst. Biol. 60, 2011](https://doi.org/10.1093/sysbio/syr066))
  observed that the square roots of tree distances are Euclidean (through the covariance of a
  diffusion on the tree, according to Layer and Rhodes), and used the configuration for principal
  coordinates analysis; their Phylo-MCOA
  ([Mol. Biol. Evol. 29, 2012](https://doi.org/10.1093/molbev/msr317)) applies it to detect outlier
  genes and species. Footnote 1 locates the gap in their argument.
- **Distance methods.** Buneman (1971) proved that a tree metric determines its tree; neighbor joining
  (Saitou and Nei 1987; Studier and Keppler 1988) joins a cherry of the tree of a tree metric; Gascuel
  ([Mol. Biol. Evol. 11, 1994](https://doi.org/10.1093/oxfordjournals.molbev.a040176)) showed that
  shifts of the new dissimilarities do not change NJ's choices; BIONJ
  ([Mol. Biol. Evol. 14, 1997](https://doi.org/10.1093/oxfordjournals.molbev.a025808)) chooses `λ` to
  minimize a variance (Section 2).
- **Layer's master's thesis**
  ([University of Alaska Fairbanks, 2014](https://scholarworks.alaska.edu/uaf_grad_math_stats/2)) is
  the first version of the paper, with the modification of NJ that Section 5 discusses.

### Concurrent work

None found: no other work on the geometry of the square root configuration of a tree metric, or on NJ
and BIONJ in that configuration, appeared within a year of the paper's arXiv version (May 2016).

### Since the paper

- **Phylogenetic placement.** DEPP (Jiang, Balaban, Zhu, Mirarab,
  [Syst. Biol. 72, 2023](https://doi.org/10.1093/sysbio/syac031); bioRxiv, January 2021) trains a
  neural network to embed sequences so that their Euclidean distances match the square roots of the
  distances of a reference tree, citing de Vienne et al. (2012), Phylo-MCOA, and this paper for the
  existence of the configuration and its `n − 1` dimensions. H-DEPP (Jiang, Tabaghi, Mirarab,
  [Biology 11, 2022](https://doi.org/10.3390/biology11091256), with a conference version in
  [RECOMB-CG 2022](https://doi.org/10.1007/978-3-031-06220-9_5), Comparative Genomics, LNCS 13234)
  replaces it by hyperbolic embeddings, and Rachtman, Jiang and Mirarab
  ([Mol. Ecol. Resour., 2025](https://doi.org/10.1111/1755-0998.70055)) apply the approach to
  alignment-free distances.
- **Hyperbolic embeddings for Bayesian phylogenetics.** Macaulay, Darling and Fourment
  ([PLoS Comput. Biol., 2023](https://doi.org/10.1371/journal.pcbi.1011084)) and Macaulay and Fourment
  ([Bioinformatics Advances, 2024](https://doi.org/10.1093/bioadv/vbae082)) cite the paper for
  Euclidean embeddings of trees.
- **Multivariate extremes.** Röttger, Engelke and Zwiernik ("Total positivity in multivariate
  extremes", [Ann. Statist. 51, 2023](https://doi.org/10.1214/23-AOS2272);
  [arXiv 2112.14727](https://arxiv.org/abs/2112.14727)) show that the variograms of Hüsler–Reiss
  distributions that are tree metrics are mapped to the covariance matrices of Brownian motion tree
  models (their Proposition A.12), and note that the Euclidean embedding of the square root of a tree
  metric is a by-product, citing this paper.

None of these revisits the paper's proofs or corrects it.

### Formalizations

None found outside this collection, of the paper or of the negative type of tree metrics. In this
collection, the repository of DEPP states and proves the part of Definition 1, Lemma 1, Theorem 1
and Theorem 2 that concerns the taxa, on the split families of `Phylogenetics`, for its own use; this
formalization did not use it. The library `Phylogenetics` formalizes Buneman's theorem, the Splits
Equivalence Theorem and neighbor joining, which this formalization uses or cites.

## 11. What's next

### Open directions

- **The conclusion's remarks, made precise.** To aim for: under Brownian motion on the tree, the
  generalized least squares estimate of the state at an internal node `u` is the combination of the
  states of the taxa given by the orthogonal projection of `Ψ(u)` onto the affine span of `Ψ(X)`;
  and Felsenstein's contrasts correspond to an orthogonal basis of the directions of that span. What
  is needed: a model of Brownian motion on the tree (the covariance `Σ` is formalized, the process is
  not) and the identification of the estimators with projections.
- **Split systems and networks.** The construction applies to any weighted system of splits, with one
  coordinate for each split. Lemma 1 holds, and the dot product of Theorem 1 becomes a sum over the
  splits that separate both pairs, with signs that need no longer agree. Theorem 2 holds as soon as the
  trivial splits have positive weights, since each taxon then has a coordinate of its own. A
  bipartition compatible with every split still gives orthogonal affine spans, but the converse of
  Corollary 1 fails: on four taxa in the circular order `1, 3, 2, 4`, with equal weights on the splits
  `13 | 24` and `14 | 23`, the spans of `{1, 2}` and `{3, 4}` are orthogonal
  (`(Ψ(1) − Ψ(2)) · (Ψ(3) − Ψ(4)) = w − w = 0`) while `12 | 34` is compatible with neither split
  (checked on paper only). To aim for: that orthogonality characterizes compatibility for generic
  weights, and the analogue for networks with effective resistances, where a cut vertex makes the
  spans of the two sides orthogonal, so that the splits of the tree of blobs are seen in the
  configuration.
- **The approximate geometry of Section 5.** The paper's third and fourth algorithms rest on exact
  orthogonality; a quantitative version, bounding how far BIONJ's `λ` and the third algorithm's can
  differ when `D̂` is within `ε` of a tree metric, would make the comparison precise.

### Simpler proofs

- **Theorem 2 without changing the base node** (E2). With `w` a leaf of the minimal spanning tree of
  `L` and `e` its edge, every node of `L' = L ∖ {w}` lies on the other side of `e` from `w`. For any
  base node `v`, the `e`-coordinate of `Ψ_v` is therefore the same on all of `L'` (`√w(e)` if `v` is
  on the side of `w`, `0` otherwise) and the other value at `w`, so `Ψ_v(w)` is off the affine span
  of `Ψ_v(L')`. The induction then needs neither the choice `v ∈ L` nor Proposition 1. Checked on
  paper only.
- **Theorem 2 for taxa, without induction.** When `L` is a set of taxa and `x₀ ∈ L`, each taxon
  `x ≠ x₀` of `L` has a pendant edge whose coordinate in `Ψ_{x₀}` is nonzero at `x` only, so the
  vectors `Ψ(x) − Ψ(x₀)` are linearly independent. The repository of DEPP proves Theorem 2 for taxa
  this way (its `External.LayerRhodes2017.theorem2_affineIndependent`). For internal nodes the
  induction, or an ordering of `L` by leaves, is still needed.
- **The common subpath of Theorem 1.** The paper calls `P_{v₁,v₂} ∩ P_{v₃,v₄}` "the subpath common
  to" the two paths without proof. Its ends are the medians of `v₁, v₂, v₃` and of `v₁, v₂, v₄`:
  `P = P_{m(v₁,v₂,v₃), m(v₁,v₂,v₄)}` ([`exists_pathEdges_inter`](../../Layer2017/Tree/Path.lean#L303)). Checked in Lean.
- **The converse of Corollary 1** (E3). The formal proof extends the splits of `T` and the bipartition
  to a maximal compatible system and builds its tree. A shorter argument refines `T` directly: a
  bipartition compatible with every split of `T` that is not one of them separates the branches at a
  single node; inserting an edge there gives a tree with the bipartition as a split, which any binary
  resolution keeps. Checked on paper only.
- **Theorem 2 from the Laplacian.** Since `−½ F D F` on all the nodes is the pseudo-inverse `L⁺` of the
  weighted Laplacian, of rank `m − 1` with kernel spanned by `𝟙` (Section 10), a combination
  `∑ cᵥ Ψ(v)` with `∑ cᵥ = 0` vanishes only if `cᵀ L⁺ c = 0`, that is `c = 0`: the images of all the
  nodes are affinely independent, with no induction. Checked on paper, and the identity numerically.
- **An explicit radius for the perturbation of Section 4** (E4). [`exists_posSemidef_of_near`](../../Layer2017/MDS.lean#L313) gives some
  `ε > 0`, by compactness. With `λ₊` the smallest positive eigenvalue of `H`, a symmetric error of at
  most `ε` in each entry changes `H` by at most `nε/2` in operator norm, so `ε < 2λ₊/n` suffices
  (Weyl's inequality). On the taxa, `H` is the pseudo-inverse of the Schur complement of `L`, whose
  largest eigenvalue is at most that of `L`, at most `2 max_v ∑_{e ∋ v} 1/w(e)`; so
  `λ₊ ≥ 1 / (2 max_v ∑_{e ∋ v} 1/w(e))`, and errors below `1 / (n max_v ∑_{e ∋ v} 1/w(e))` keep `Ĥ`
  positive semidefinite. Checked on paper, and the bound on `λ₊` numerically on random trees; not in
  Lean, where it needs Weyl's inequality and the Schur complement of Laplacians.

### The formalization

- [`Layer2017/Basic/`](../../Layer2017/Basic) holds lemmas on finite configurations in inner product spaces, Gram matrices,
  factorizations of positive semidefinite matrices, centroids, and lower bounds by the squared norm
  ([`Layer2017/Basic/README.md`](../../Layer2017/Basic/README.md)), for `Mathlib/Analysis/InnerProductSpace/`,
  `Mathlib/LinearAlgebra/Matrix/PosDef` and `Mathlib/LinearAlgebra/AffineSpace/`.
- [`Layer2017/External/`](../../Layer2017/External) holds Gascuel's shift lemma for the NJ criterion and the variance of BIONJ's
  new dissimilarities, which a formalization of BIONJ (a paper of the collection's catalog) would
  reuse.
- The square root embedding of all the nodes of a tree, its bridges to the split families of
  `Phylogenetics` ([`Layer2017/Bridge.lean`](../../Layer2017/Bridge.lean)) and the generalized splits
  ([`Layer2017/Tree/Refinement.lean`](../../Layer2017/Tree/Refinement.lean)) belong in the hub's library `PhyloGeometry`, or in
  `Phylogenetics`, once another repository needs them; the repository of DEPP may then require them
  instead of its own statements for the taxa.
