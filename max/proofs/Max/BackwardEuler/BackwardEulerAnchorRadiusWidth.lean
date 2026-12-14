import Max.BackwardEuler.BackwardEulerAnchorSupportCompleteness

/-! The reduced radius words determine whether the square fits. -/

namespace Max.BackwardEulerAnchorRadiusWidth

open Aeneas Aeneas.Std Result
open MaxBackwardEulerWindowSource.euler_word.window
open MaxBackwardEulerWindowSource.euler_word.window.arithmetic
open Max.BackwardEulerAnchorSupportCompleteness (new_eq_reducedNode reducedNode_coprime)
open Max.BackwardEulerAnchorWidthCompleteness (MulFits mul_success_iff)
open Max.BackwardEulerWindowArithmetic (new_spec)

set_option autoImplicit false

private theorem u64_bound_of_square_fit {n : ℕ} (fit : n * n ≤ U128.max) : n ≤ U64.max := by
  rw [U128.max_eq] at fit
  rw [U64.max_eq]
  by_contra! outside
  have after : 2 ^ 64 ≤ n := by omega
  have lower := Nat.mul_le_mul after after
  norm_num at fit lower
  omega

private theorem limit_value : (UScalar.cast .U128 core.num.U64.MAX).val = U64.max := by
  rw [U64.cast_U128_val_eq, U64.max_eq]
  decide +kernel

private theorem square_fits_iff {n : ℕ} : n * n ≤ U128.max ↔ n ≤ U64.max := by
  refine ⟨u64_bound_of_square_fit, fun fit => (Nat.mul_le_mul fit fit).trans ?_⟩
  rw [U64.max_eq, U128.max_eq]
  decide +kernel

private theorem preflight_value (radius : Fraction) :
    anchors.radius_square_fits radius =
      ok (decide (radius.numerator.val ≤ U64.max ∧ radius.denominator.val ≤ U64.max)) := by
  simp only [anchors.radius_square_fits, Fraction.as_ratio, lift, bind_tc_ok, UScalar.le_equiv,
    limit_value]
  split <;> simp_all

/-- The width test is exact for the normalized radius. -/
theorem radius_square_preflight_iff {input : Ratio} {radius : Fraction}
    (read : Fraction.new input = ok (some radius)) :
    anchors.radius_square_fits radius = ok true ↔
      ∃ squared, Fraction.mul radius radius = ok (some squared) := by
  have den : 0 < input.denominator.val := by
    by_contra! h
    have zero : input.denominator = 0#u128 := UScalar.eq_of_val_eq (by simpa using h)
    simp [Fraction.new, zero] at read
  have canonical := Option.some.inj (Result.ok.inj (read.symm.trans (new_eq_reducedNode den)))
  have copied : radius.numerator.val.Coprime radius.denominator.val :=
    canonical ▸ reducedNode_coprime den
  rw [preflight_value, Result.ok.injEq, decide_eq_true_eq,
    mul_success_iff (new_spec read).1 (new_spec read).1]
  simp only [MulFits, Nat.Coprime.gcd_eq_one copied, Nat.div_one, square_fits_iff]

/-- A successful reduced square routes the legacy replay to its squared checks. -/
theorem radius_square_preflight_of_success {input : Ratio} {radius squared : Fraction}
    (read : Fraction.new input = ok (some radius))
    (square : Fraction.mul radius radius = ok (some squared)) :
    anchors.radius_square_fits radius = ok true :=
  (radius_square_preflight_iff read).mpr ⟨squared, square⟩

end Max.BackwardEulerAnchorRadiusWidth
