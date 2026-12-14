import Max.Contact.UnilateralFrictionGramDual

/-! # Dual replay controls for unequal circular friction cones -/

namespace Max.UnilateralFrictionGramDual.Controls

open Matrix TransferRigidMotion UnilateralFrictionScatter UnilateralFrictionSynthesis

private def tiltedSites : Fin 2 → Vec3 ℚ := ![![2, 1, 0], ![0, 0, 0]]

private def tiltedTarget : Vec3 ℚ := ![1, 1/2, 0]

private def tiltedCoefficients : Fin 2 → ℚ := ![3/2, 3/4]

private def tiltedDual : RationalDual (Fin 2) where
  force := !![123/50, 0, 123/50; -574/625, 0, -574/625; -1968/625, 0, -1968/625]
  moment := !![1236/3125, 0, 1236/3125; -2472/3125, 0, -2472/3125; 63/100, 0, 63/100]
  rows := ![!![1, -3/4, 1, -3/4; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
    !![1, -4/3, 1, -4/3; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]]
  pivots := ![![244/625, 0, 0, 0], ![369/625, 0, 0, 0]]

/-- The tilted two-site control has dual pairing `-3/200` and two
rank-one adjoints. Its exact replay excludes all real feasible scatters. -/
theorem tilted_excluded :
    rhsPairing tiltedTarget tiltedDual.force tiltedDual.moment = -3/200 ∧
    ¬∃ A : Fin 2 → Block ℝ, Feasible 1 (fun i => (tiltedCoefficients i : ℝ))
      (fun i => realPoint (tiltedSites i)) (realPoint tiltedTarget) A := by
  have pass : checkDual 1 tiltedCoefficients tiltedSites tiltedTarget tiltedDual = true := by
    decide +kernel
  refine ⟨by decide +kernel, ?_⟩
  simpa only [Rat.cast_one] using checkDual_sound pass

/-- Positive pivots alone fail replay when the first pivot is corrupted. -/
theorem tilted_corrupt_factor_rejected :
    checkDual 1 tiltedCoefficients tiltedSites tiltedTarget
      { tiltedDual with pivots := ![![245/625, 0, 0, 0], ![369/625, 0, 0, 0]] } = false := by
  decide +kernel

/-- At the wider source itself the same adjoints have a positive pairing,
so the tilted dual no longer certifies exclusion. -/
theorem tilted_at_source_rejected :
    rhsPairing (tiltedSites 0) tiltedDual.force tiltedDual.moment = 1647/2500 ∧
    checkDual 1 tiltedCoefficients tiltedSites (tiltedSites 0) tiltedDual = false := by
  decide +kernel

end Max.UnilateralFrictionGramDual.Controls

/-- info: 'Max.UnilateralFrictionGramDual.Controls.tilted_excluded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionGramDual.Controls.tilted_excluded

/-- info: 'Max.UnilateralFrictionGramDual.Controls.tilted_corrupt_factor_rejected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionGramDual.Controls.tilted_corrupt_factor_rejected

/-- info: 'Max.UnilateralFrictionGramDual.Controls.tilted_at_source_rejected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.UnilateralFrictionGramDual.Controls.tilted_at_source_rejected
