import Max.Hypotheses.PolyMax.Challenge.Gluing.Maximum
import Max.Hypotheses.PolyMax.Challenge.Gluing.Positive

/-! # Gluing Maxwell configurations

Replace one site by a small cluster of the same total strength.
`Gluing.gain` preserves finite samples of regular roots at both scales.
`Gluing.exact_count` exhausts the equilibria under global regularity and
a nonzero outer total or dipole.

`maxCount_glue_certified` realizes the sum of any two records as the
exact count for an integer array. The resulting superadditivity gives
`maxCount_blocks` and `maxCount_linear`. A separate construction,
`Gluing.positive_progression`, yields a progression of exact counts with
all strengths positive. Its even five-site count is at least 24.
-/
