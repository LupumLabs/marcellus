import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Dominant
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Duo
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Upper

/-! # Angular tests for the positive-distance sheet

`center` attains unit weight at any off-site center. `real_range` bounds
all real-position weights in [0,1], with arbitrary distance signs.
`path_total` computes the complex trace on a spanning path.
`exists_center` captures a polynomial share of any nonempty finite physical list.
`witness` uses this estimate on the real part of a full fiber.
`few_signs` bounds the mass by real counts on a selected list of signings.
`mass_cover` groups the lifts by position before paying for variations in the angles.
`dominant_positive` gives strict positivity of the nonreal sum under single-site dominance.
`duo_positive` gives strict positivity with two strong sources.
-/
