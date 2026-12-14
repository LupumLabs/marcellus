import Max.Hypotheses.Electrostatics.CircleChart
import Max.Hypotheses.Electrostatics.CircleSites

/-! # The horizontal unit circle in the eight- and eleven-source examples -/

namespace Max.Hypotheses.Electrostatics.CircleSites

set_option autoImplicit false

/-- The locus used by both explicit constructions is a positive-radius circle. -/
theorem unitCircle_isCircle : IsCircle unitCircle := by
  refine ⟨0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, 1, by norm_num,
    by simp, by simp, by simp [EuclideanSpace.inner_single_left], ?_⟩
  ext p
  constructor
  · rintro ⟨hp, hs⟩
    refine ⟨p 0, p 1, by simpa using hs, ?_⟩
    ext i
    fin_cases i <;> simp [hp]
  · rintro ⟨x, y, h, rfl⟩
    simpa [unitCircle] using h

end Max.Hypotheses.Electrostatics.CircleSites
