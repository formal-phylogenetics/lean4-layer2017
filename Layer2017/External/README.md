# The results the paper cites

One directory per source, `Layer2017/External/<Source>/`, with modules
`Layer2017.External.<Source>.…`,
declarations in the namespace `External.<Source>`, and a [`README.md`](README.md) giving the source, the
statement, and how the paper uses it. Each result is stated in its source's terms and proved
(formalize-math-paper, Phase 5). These modules import Mathlib, [`Layer2017/Basic/`](../Basic) and the libraries
this repository requires, never the paper's library.

A source that another repository of the collection already formalizes (lean4-phylogenetics, a
hub's library, or the repository of a paper) is not formalized again: its statement here is
proved from that repository's theorem (lean4-phylogenetics, docs/CONVENTIONS.md, Sections 4
and 6).

| Source | Holds | Used in the paper | Argument |
| --- | --- | --- | --- |
| [`Gascuel1994/`](Gascuel1994): O. Gascuel, Mol. Biol. Evol. 11 (1994) 961–963 | [`External.Gascuel1994.njCriterion`](Gascuel1994/Criterion.lean#L44), [`External.Gascuel1994.IsShift`](Gascuel1994/Criterion.lean#L49); [`External.Gascuel1994.njCriterion_addConst`](Gascuel1994/Criterion.lean#L105), [`External.Gascuel1994.njCriterion_of_isShift`](Gascuel1994/Criterion.lean#L97), [`External.Gascuel1994.isMin_njCriterion_iff`](Gascuel1994/Criterion.lean#L114): adding a constant to the dissimilarities of one node, or any shift `δᵢⱼ + cᵢ + cⱼ`, changes every value of the NJ criterion by the same amount; [`External.Gascuel1994.isShift_join`](Gascuel1994/Criterion.lean#L133): joining two nodes by the same formula keeps the shift | Section 5: the formula (2) up to a constant, and the same topology for any `λ` | the formalization's own (row sums of a shift); the note was not read, and the statement is the one that Layer and Rhodes quote |
| [`Gascuel1997/`](Gascuel1997): O. Gascuel, Mol. Biol. Evol. 14 (1997) 685–695 | [`External.Gascuel1997.variance_center`](Gascuel1997/Variance.lean#L35): the variance of `λδ₁ᵢ + (1 − λ)δ₂ᵢ`; [`External.Gascuel1997.variance_center_model`](Gascuel1997/Variance.lean#L45): with the covariance of Gascuel's Eq. (8), the terms of the objective (3) | Section 5: the terms of (3) are the variances of the `δ_vi` | Mathlib's variance of a sum and the bilinearity of the covariance |
