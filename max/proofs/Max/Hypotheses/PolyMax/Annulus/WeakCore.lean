import Max.Hypotheses.PolyMax.Annulus.WeakCore.Rate

/-! # Retaining a small core of charges

`WeakCore.compress` replaces a perturbation by changes at no more than twelve
sites, preserving a simple complex lift after restriction. It controls
the coefficient change independently of the geometry.
`WeakCore.projection` bounds the product of distances to projected
values on a nearby reference fiber, with multiplicity.
`WeakCore.clearance` gives each distance ratio a level missed by
all simple lifts in a uniform neighborhood of the core.

`WeakCore.common_sites` chooses a fixed set for every cleared jet.
`WeakCore.deletion_limit` uses that set to prevent escape as selected
charges vanish. Their positive distance signs determine the lift uniquely.

`WeakCore.regular` bounds a list of regular equilibria across core signings
by one retained degree per possible exceptional site, plus one ordinary class.
`WeakCore.aggregate` extends this to isolated roots, including singular ones.
`WeakCore.bound` and `WeakCore.polynomial` give the single-signing estimates.
-/
