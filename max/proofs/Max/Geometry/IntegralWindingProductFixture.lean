import Max.Geometry.IntegralWindingObstructions
import Max.Geometry.WindingTopologyFixture

/-!
# Integral potentials on the archived (3, 2, 2) relative product

The archived curl has 24 face rows and 15 edge columns. The integer numerator below
recovers a potential for every integer target in the rational image of that curl.
The target in this theorem is integral. The archived broad current has quarter entries.
-/

namespace Max.IntegralWindingProductFixture

open Matrix
open Max.WindingTopology.Fixture (Face Edge curl)
open Max.IntegralWindingObstructions

set_option autoImplicit false

/-- Read the integer coefficients from the registered rational incidence. -/
def integralCurl : Matrix Face Edge ℤ := curl.map Rat.num

theorem registered_curl : integralCurl.map (Int.castRingHom ℚ) = curl := by decide +kernel

/-- The nonzero entries of a generalized inverse in the archive's edge and face order. -/
def numerator : Matrix Edge Face ℤ := fun e f =>
  match e.val, f.val with
  | 0, 12 | 1, 14 | 2, 16 => 1
  | 3, 0 | 4, 2 | 5, 4 | 6, 6 | 7, 8 | 8, 10 => -1
  | 10, 0 | 10, 1 | 12, 4 | 12, 5 | 14, 8 | 14, 9 => 1
  | _, _ => 0

theorem numerator_support :
    (Finset.univ.filter fun p : Edge × Face => numerator p.1 p.2 ≠ 0).card = 15 ∧
      ∀ e f, numerator e f = -1 ∨ numerator e f = 0 ∨ numerator e f = 1 := by decide +kernel

theorem denominator_one : integralCurl * numerator * integralCurl = integralCurl := by
  decide +kernel

def scaledInverse : ScaledInverse integralCurl where
  modulus := 1
  positive := by decide
  numerator := numerator
  identity := by simpa using denominator_one

/-- Multiplication by the sparse numerator gives an integer edge potential for the original
face target whenever the registered rational curl fills that target. -/
theorem fills_of_rational (b : Face → ℤ)
    (rational : ∃ q : Edge → ℚ, curl *ᵥ q = fun i => (b i : ℚ)) :
    integralCurl *ᵥ (numerator *ᵥ b) = b := by
  have sol : SolvableOver ℚ integralCurl b := by
    unfold SolvableOver
    rwa [registered_curl]
  have range := (scaledInverse.onRange_iff b ℚ).mpr sol
  rw [mulVec_mulVec]
  simpa [ScaledInverse.OnRange, scaledInverse] using range

theorem rational_iff_integral (b : Face → ℤ) :
    (∃ q : Edge → ℚ, curl *ᵥ q = fun i => (b i : ℚ)) ↔ ∃ x, integralCurl *ᵥ x = b := by
  refine ⟨fun h => ⟨numerator *ᵥ b, fills_of_rational b h⟩, ?_⟩
  intro h
  rw [← registered_curl]
  exact solvableOver_of_integral ℚ integralCurl b h

end Max.IntegralWindingProductFixture

/-- info: 'Max.IntegralWindingProductFixture.registered_curl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingProductFixture.registered_curl

/-- info: 'Max.IntegralWindingProductFixture.numerator_support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingProductFixture.numerator_support

/-- info: 'Max.IntegralWindingProductFixture.denominator_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingProductFixture.denominator_one

/-- info: 'Max.IntegralWindingProductFixture.fills_of_rational' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingProductFixture.fills_of_rational

/-- info: 'Max.IntegralWindingProductFixture.rational_iff_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IntegralWindingProductFixture.rational_iff_integral
