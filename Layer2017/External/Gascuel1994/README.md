# Gascuel 1994

O. Gascuel, *A note on Sattath and Tversky's, Saitou and Nei's, and Studier and Keppler's
algorithms for inferring phylogenies from evolutionary distances*, Mol. Biol. Evol. 11 (1994)
961–963.

## The statement

Layer and Rhodes (Section 5) use it as they quote it: "one may add a constant (that is, a number
independent of `i`) to such a formula without affecting the later behavior of the criterion used
for picking cherries". The criterion is that of neighbor joining,
`Q(i, j) = (r − 2) δ_{ij} − ∑_k δ_{ik} − ∑_k δ_{jk}` over the `r` active nodes.

- [`External.Gascuel1994.njCriterion_addConst`](Criterion.lean#L105) (`gascuel1994:shift`): adding the constant `c` to the
  dissimilarities of one node changes every value of the criterion by `−2c`, so the criterion picks
  the same pairs (`isMin_njCriterion_iff`).
- [`External.Gascuel1994.isShift_join`](Criterion.lean#L133): joining two nodes by the same formula keeps the shift, so the
  later behavior of the criterion is the same.

## How the paper uses it

Section 5: the formulas of NJ and BIONJ for `δ_{vi}` are presented up to a constant, and the last
term of `δ_{vi} = ‖λz₁ + (1 − λ)z₂ − z_i‖² + λ(1 − λ)‖z₁ − z₂‖²` is dropped
([`Layer2017.isShift_njUpdateTilde`](../../NJ.lean#L84)); for a tree metric, any choice of `λ` leads to the same topology
([`Layer2017.isShift_join_lambda`](../../NJ.lean#L205)).

## The proof

The note was not read: its statements are those that Layer and Rhodes quote. They are proved by the
computation that a shift `δ'_{ij} = δ_{ij} + c_i + c_j` of the dissimilarities changes every value
of the criterion by `−2 ∑_k c_k`, and that joining two nodes keeps such a shift.
