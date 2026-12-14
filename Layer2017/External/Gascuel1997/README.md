# Gascuel 1997

O. Gascuel, *BIONJ: an improved version of the NJ algorithm based on a simple model of sequence
data*, Mol. Biol. Evol. 14 (1997) 685–695.

## The statement

BIONJ chooses `λ` to minimize `∑_{i ≥ 3} (λ² v_{1i} + (1 − λ)² v_{2i} + 2λ(1 − λ) cov_{1i,2i})`, the
variance of the new dissimilarities `δ_{ci} = λ δ_{1i} + (1 − λ) δ_{2i}`. In its model of the
distance estimates, the variances are tree-like, so that (its Eq. (8))
`cov_{1i,2i} = ½ (v_{1i} + v_{2i} − v_{12})`, and they may be estimated by `δ_{ij}/s`, with `s` the
length of the sequences.

- [`External.Gascuel1997.variance_center`](Variance.lean#L35): the variance of `δ_{ci}`.
- [`External.Gascuel1997.variance_center_model`](Variance.lean#L45) (`gascuel1997:objective`): with Eq. (8), each term is
  `λ² v_{1i} + λ(1 − λ)(v_{1i} + v_{2i} − v_{12}) + (1 − λ)² v_{2i}`.

## How the paper uses it

Section 5: "The individual terms in this sum are approximations of the variances of the `δ_{vi}`, as
derived by Gascuel (1997) under a reasonable model of distance error" ([`Layer2017.bionj_variance`](../../NJ.lean#L342)).
The factor `1/s` of the model does not change the minimizing `λ`, and the paper omits it.

## The proof

Mathlib's variance of a sum (`ProbabilityTheory.variance_add`) and the bilinearity of the
covariance.
