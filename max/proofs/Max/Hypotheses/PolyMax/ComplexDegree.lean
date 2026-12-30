import Max.Hypotheses.PolyMax.ComplexDegree.Angular
import Max.Hypotheses.PolyMax.ComplexDegree.Counting
import Max.Hypotheses.PolyMax.ComplexDegree.Forest
import Max.Hypotheses.PolyMax.ComplexDegree.Generic
import Max.Hypotheses.PolyMax.ComplexDegree.Linearization
import Max.Hypotheses.PolyMax.ComplexDegree.Moments
import Max.Hypotheses.PolyMax.ComplexDegree.Positive
import Max.Hypotheses.PolyMax.ComplexDegree.Rational
import Max.Hypotheses.PolyMax.ComplexDegree.Scaling
import Max.Hypotheses.PolyMax.ComplexDegree.Spherical

/-! # The simple degree of the complex inverse-distance system

`universal` bounds every simple fiber, with equality in `generic_eq` for
general sites at a maximizing parameter. For nonempty general arrays,
`full_polynomial` excludes all exceptional strengths by one nonzero polynomial.
`exact_contrast` and `real_count` separate the real-position and sign restrictions.
`Linearization.transfer` preserves simplicity under changes keeping the spatial first jet.
`Moments` computes signed sums over individual maximal simple fibers.
`Forest` permits arbitrary branching and homogeneous spatial numerators.
`Spherical` averages angular tests with disjoint pairs of labels.
-/
