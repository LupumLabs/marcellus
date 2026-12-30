import Max.Hypotheses.PolyMax.Projective.Boundary
import Max.Hypotheses.PolyMax.Projective.Level
import Max.Hypotheses.PolyMax.Projective.Marked
import Max.Hypotheses.PolyMax.Projective.Phase
import Max.Hypotheses.PolyMax.Projective.Quadratic.Stationary
import Max.Hypotheses.PolyMax.Projective.Sharp

/-! # Ordered factors of full inverse-power moment systems

`Moments.slots` maps a positive monic polynomial to ordered upper roots.
`Moments.solution_iff` characterizes solutions by the order at each slot.
`Moments.solution_of_injective` only needs the rows for distinct slots.
`derivative` eliminates the interactions between unrelated slots.
`mixed_regular_iff` and `mixed_orientation` allow any subset of slots
to be restricted to real values. Coincidences and repeated factors
are permitted. For each fixed list of exponents, `ae_regular` excludes
vanishing row slopes and zero slots for almost every coefficient vector.

`Compact.trapped` excludes escape along bounded nonnegative exponent
paths in compact subsets of an open coefficient orthant. `endpoint`
gives an explicit root set in that orthant, empty in the one-node case.
`calibration` transfers its weighted count to every regular system.
`finite_solutions` also covers singular tuples by uniform isolation.
`local_card` counts nearby regular solutions by the product of row orders.
`total` sums that product over every pole-free tuple, including real ones.

`Quadratic.bound` counts monic quadratics positive at the sampled nodes.
`Quadratic.isolated_scalar` gives the two moments at an isolated scalar level.

`Calibrated.distinct` removes repeated slots and conjugate choices.
`weighted_upper` counts injections into the labels available at each slot.
`Moments.weighted` divides out permutations including at repeated factors.
`Moments.bound` gives the binomial bound for all nonzero coefficients.
`Moments.realizable_iff` tests whether prescribed signs admit a given polynomial.
`Moments.sharp_near` attains the bound in any neighborhood of a constant
upper tuple, with the count stable under perturbation of all input data.

`Moments.Marked.bound` counts shared upper roots after removing the last
two moment rows. `Moments.Marked.sharp_near` realizes the full marked
count at fixed nodes and signs.
`Moments.Phase.bound` replaces any number of missing rows by prescribed
values of the real phase, allowing zero target values.
`Moments.Boundary.bound` counts the nonnegative polynomials with one row
missing and a marked real root, even with additional real roots.

`Moments.Level.bound` counts the polynomials with one row missing at each
prescribed value of that row, by sign changes. `Moments.Level.arc` makes
that value a local parameter away from shared roots.
-/
