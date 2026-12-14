import Mathlib.Data.Int.Basic

/-!
# Scalar contract for conservative integer Schur elimination

A successful step supplies the new entry before the diagonal charge and
the charge in ticks. Division and remainder both truncate toward zero.
-/

namespace Navier.Shear.Joint.Schur

set_option autoImplicit false

/-- Arguments in order are the pivot, two pivot row entries and the old entry. -/
abbrev Step := ℤ → ℤ → ℤ → ℤ → Option (ℤ × ℤ)

/-- Only successful calls at positive pivots are used in the proof. -/
def Exact (step : Step) : Prop :=
  ∀ p x y old next cost : ℤ, 0 < p → step p x y old = some (next, cost) →
    next = old - (x*y).tdiv p ∧ cost = (if (x*y).tmod p = 0 then 0 else 1)

abbrev Fits (z : ℤ) : Prop := -9223372036854775808 ≤ z ∧ z ≤ 9223372036854775807

/-- Reference implementation with signed 64-bit inputs, quotient and output.
The product of two signed 64-bit words always fits a signed 128-bit word. -/
def integerStep (p x y old : ℤ) : Option (ℤ × ℤ) :=
  if Fits p ∧ Fits x ∧ Fits y ∧ Fits old ∧ 0 < p then
    let product := x*y
    let q := product.tdiv p
    if Fits q ∧ Fits (old - q) then
      some (old - q, if product.tmod p = 0 then 0 else 1)
    else none
  else none

theorem integerStep_exact : Exact integerStep := by
  intro p x y old next cost _ h
  unfold integerStep at h
  split at h
  · dsimp only at h
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨rfl, rfl⟩
    · contradiction
  · contradiction

end Navier.Shear.Joint.Schur

/-- info: 'Navier.Shear.Joint.Schur.integerStep_exact' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Joint.Schur.integerStep_exact
