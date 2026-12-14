import Max.Hypotheses.Electrostatics.KernelJetsCertificate

/-! # Negative controls for the strip certificates -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Certificate

set_option autoImplicit false

-- The edge of the strip is included. Moving one grid unit upward
-- requires a meridian, even when the squared coordinates still sum to one.
example : valid ⟨2304, 2304, 512, 1⟩ = true ∧
    valid ⟨2303, 2304, 513, 1⟩ = false ∧ valid ⟨4607, 0, 513, 1⟩ = true ∧
    valid ⟨4608, 0, 513, 1⟩ = false ∧ valid ⟨4607, 0, 513, 0⟩ = false := by
  decide +kernel

-- Zero moments alone would admit the empty measure.
example : check 12 [] = false := by decide +kernel

private def balanced : List Site := [⟨2560, 0, 2560, 81⟩, ⟨2304, 2304, 512, 25⟩]

-- Both quartic tests pass, but the degree-twelve layer survives.
example : balanced.all valid = true ∧ (balanced.map horizontal).sum = 0 ∧
    (balanced.map fourth).sum < 0 ∧ check 12 balanced = false := by
  decide +kernel

-- Split the masses 151, 75, 23 across five sites. Multiplicity matters,
-- including the final copy checked in the second batch.
private def splitMass : List Site :=
  [⟨2560, 0, 2560, 150⟩, ⟨2304, 2304, 512, 75⟩, ⟨5120, 0, 0, 22⟩,
   ⟨2560, 0, 2560, 1⟩, ⟨5120, 0, 0, 1⟩]

example : check 2 splitMass = true := by
  unfold check
  refine Bool.and_eq_true_iff.mpr ⟨?_, batch ?_ ?_⟩ <;> decide +kernel

example : check 2 (splitMass.take 4) = false ∧
    row 2 ⟨5120, 0, 0, 1⟩ (splitMass.take 4) ≠ 0 := by
  decide +kernel

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Certificate
