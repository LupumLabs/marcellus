import Navier.StaggeredCapture.Rounded

/-! Floating division by an approximate, nonzero real denominator. -/

namespace Navier.StaggeredCapture.Rounded

open Aeneas Aeneas.Std
open Navier.ExactRoundCapture (Op cost nearestEven nearestEven_correct overflow)
open Navier.SourceProofs.Word (exponent)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

/-- Face counts are converted by the caller. Beyond the exact
integer range charge the conversion before using the word. -/
def count (n : ℕ) : Rounded where
  bits := nearestEven n false
  target := n
  radius := if n < 2^53 then 0 else cost n
  safe := |(n : ℝ)| < overflow
  finite_iff := (nearestEven_correct n false).finite
  error finite := by
    split
    · rename_i small
      rw [(ExactRoundCapture.integer n small).2, sub_self, abs_zero]
    · exact (nearestEven_correct n false).cost_bound finite

variable (x y : Rounded)

def div (nz : y.target ≠ 0) : Rounded where
  bits := Op.div.word x.bits y.bits
  target := x.target / y.target
  radius := cost (x.value / y.value) +
    (x.radius + |x.target / y.target| * y.radius) / |y.value|
  safe := x.safe ∧ y.safe ∧ y.value ≠ 0 ∧ |x.value / y.value| < overflow
  finite_iff := by
    rw [Op.finite_iff, x.finite_iff, y.finite_iff, or_iff_right (not_not.mpr rfl)]
    rfl
  error finite := by
    obtain ⟨left, right, valid, _⟩ := (Op.div.finite_iff _ _).mp finite
    have nonzero : y.value ≠ 0 := valid.resolve_left (not_not.mpr rfl)
    apply (abs_sub_le _ (x.value / y.value) _).trans
    apply add_le_add (Op.error finite)
    rw [show x.value / y.value - x.target / y.target =
      (x.value - x.target - x.target / y.target * (y.value - y.target)) / y.value by
        rw [eq_div_iff nonzero, sub_mul, div_mul_cancel₀ _ nonzero, mul_sub, div_mul_cancel₀ _ nz]
        ring, abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add (x.error left) (mul_le_mul_of_nonneg_left (y.error right) (abs_nonneg _))

end

/-- info: 'Navier.StaggeredCapture.Rounded.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms count

/-- info: 'Navier.StaggeredCapture.Rounded.div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms div

end Navier.StaggeredCapture.Rounded
