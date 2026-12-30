import Navier.WideCapture.Split

/-! The finite output of the normalization kernel, including saturation. -/

namespace Navier.WideCapture

open Aeneas Aeneas.Std Result WP NavierWideCapture
open Navier.ExactSumCapture
open Navier.SourceProofs.Word (exponent fraction magnitude)
open Navier.ExactRoundCapture (signedBy)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactSumCapture.Stage (NormalDigits)
open Navier.ExactRoundCapture (value_eq)

/-- Exactly the finite branch, including saturation to signed zero. -/
def Admitted (x : U64) (power : I64) : Prop :=
  magnitude x = 0 ∨ total x power ≤ 2^20

def stored (x : U64) (power : I64) : ℝ :=
  if total x power < -(2^20) then 0 else realValue x * 2^power.val

theorem finite_iff {x : U64} {power : I64} {y : U64} {p : I32}
    (finite : exponent x < 2047) (run : normalize.split x power = ok (y, p)) :
    exponent y < 2047 ↔ Admitted x power := by
  have split := split_spec x power
  rw [run, spec_ok, Split, if_neg finite.ne] at split
  by_cases zero : magnitude x = 0
  · rw [if_pos zero] at split
    rw [(Prod.mk.inj split).1]
    exact iff_of_true finite (Or.inl zero)
  rw [if_neg zero, Rescaled] at split
  rw [Admitted, or_iff_right zero]
  by_cases large : 2^20 < total x power
  · rw [if_pos large] at split
    rw [show exponent y = 2047 from split.1.2.1]
    omega
  rw [if_neg large] at split
  apply iff_of_true _ (le_of_not_gt large)
  split at split
  · rw [show exponent y = 0 from split.1.2.1]; decide
  · rw [show exponent y = 1023 from split.2.1]; decide

theorem finite_spec (x : U64) (power : I64) (finite : exponent x < 2047)
    (fits : Admitted x power) :
    normalize.split x power ⦃ p =>
      NormalDigits p.1 p.2 ∧ negative p.1 = negative x ∧
      realValue p.1 * 2^p.2.val = stored x power ⦄ := by
  by_cases small : total x power < -(2^20)
  · obtain ⟨⟨y, n⟩, call, h⟩ := spec_imp_exists (split_spec x power)
    rw [call, spec_ok, stored, if_pos small]
    rw [Split, if_neg finite.ne] at h
    have fields : Fields x y 0 0 := by
      by_cases zero : magnitude x = 0
      · rw [if_pos zero] at h
        rw [(Prod.mk.inj h).1]
        exact ⟨rfl, zero_parts zero⟩
      rw [if_neg zero, Rescaled, if_neg (by omega), if_pos small] at h
      exact h.1
    refine ⟨Or.inl fields.2, fields.1, ?_⟩
    change realValue y * 2^n.val = 0
    rw [value_eq, magnitude, if_pos fields.2.1, fields.2.2]
    simp [Navier.ExactRoundCapture.signedBy]
  have inside : InRange x power := fits.imp_right fun hi => ⟨le_of_not_gt small, hi⟩
  simpa only [stored, if_neg small] using exact_in_range x power finite inside

/-- info: 'Navier.WideCapture.finite_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_iff

/-- info: 'Navier.WideCapture.finite_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_spec

end
end Navier.WideCapture
