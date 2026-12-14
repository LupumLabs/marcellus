import Max.Geometry.RotationPolygonHeight

/-! Exact controls for cancellation and the weight limb boundary. -/

namespace Max.RotationPolygonHeightControls

open Aeneas Aeneas.Std Result
open MaxRotationPolygonSource.rotation_polygon
open AttenuatedPolygonCertificate (anchor damping transform)
open RotationPolygonWords

set_option autoImplicit false

/-- The signed-zero triangle control repeats the anchor index in the middle term.
The two nonzero products share denominator factors and have valuation -4.
Their sum has valuation -3. -/
theorem triangle_anchor_cancellation :
    let first : ℚ := (15 / 28) * (1 / 4)
    let middle : ℚ := (0 / 28) * (1 / 4)
    let last : ℚ := (13 / 28) * (-33 / 260)
    let total := ([first, middle, last] : List ℚ).sum
    Nat.gcd 4 260 = 4 ∧ padicValRat 2 first = -4 ∧ padicValRat 2 last = -4 ∧
      total = (transform (damping 1) anchor).1 ∧ padicValRat 2 total = -3 := by
  decide +kernel

private def firstTwoLimbDenominator : words.PolygonWord :=
  ⟨Std.Array.make 10#usize ([0#u32, 1#u32] ++ List.replicate 8 0#u32)⟩

/-- The captured width check places the smallest positive multiple of 2^32 in two limbs. -/
theorem weight_limb_boundary :
    firstTwoLimbDenominator.fits 1#u8 = ok false ∧
      firstTwoLimbDenominator.fits 2#u8 = ok true ∧
      wordValue firstTwoLimbDenominator = 2 ^ 32 ∧
      padicValNat 2 (wordValue firstTwoLimbDenominator) = 32 := by
  have value : wordValue firstTwoLimbDenominator = 2 ^ 32 := by
    decide +kernel
  rw [fits_spec, fits_spec, value]
  simp only [ok.injEq]
  decide +kernel

end Max.RotationPolygonHeightControls

/-- info: 'Max.RotationPolygonHeightControls.triangle_anchor_cancellation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonHeightControls.triangle_anchor_cancellation

/-- info: 'Max.RotationPolygonHeightControls.weight_limb_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonHeightControls.weight_limb_boundary
