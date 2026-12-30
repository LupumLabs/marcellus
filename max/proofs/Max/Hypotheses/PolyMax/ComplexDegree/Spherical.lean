import Max.Hypotheses.PolyMax.ComplexDegree.Spherical.Deletion
import Max.Hypotheses.PolyMax.ComplexDegree.Spherical.Upper

/-! # Spherical tests of signed Coulomb lifts

`Spherical.kernel` allows any set of tested labels. Its real-position
weights are nonnegative for every off-site center. At a physical point
used as center the weight is exactly the reciprocal of one plus the
number of labels. `Spherical.kernel_total` computes the complex sum on
full simple fibers with general sites, at least four labels and all
strengths nonzero. No sign is asserted for the nonreal terms.

`Spherical.compare_mean` bounds a product of linear weights at any
one direction by a sharp multiple of its mean. `Spherical.witness`
uses a star of edges to capture a polynomial share of all positive
lifts at one physical center. `Spherical.simultaneous` gives one center
for every tested set. `Spherical.few_signs` bounds real mass by a short
list of signed counts when few labels are dropped.
-/
