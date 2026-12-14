import Navier.XPatchRatioEndCapture.Funs
import Navier.PeriodicPatchTractionSource.RatioRelative
import Mathlib.Tactic.Ring

/-! The exact seam wrap of the emitted `Ratio::end` on admitted turn words. -/

open Aeneas Aeneas.Std Result WP
open NavierXPatchRatioEndCapture.cartesian.stokes3.stress.patch (RationalTurn3 TurnSpan3)
open NavierXPatchRatioEndCapture.cartesian.stokes3.stress.patch.geometry (Ratio)
open core.convert.num

namespace Navier.XPatchRatioEndCapture

set_option autoImplicit false

private theorem word_product_cap (left right : U32) : left.val * right.val ≤ 2 ^ 64 :=
  (Nat.mul_le_mul left.le_max right.le_max).trans (by decide)

private theorem word_product (left right : U32) :
    ∃ out, FromU128U32.from left * FromU128U32.from right = ok out ∧
      out.val = left.val * right.val := by
  have fits : (FromU128U32.from left).val * (FromU128U32.from right).val ≤ U128.max := by
    simp only [FromU128U32.from_val_eq]
    exact (word_product_cap left right).trans (by norm_num [U128.max, U128.numBits])
  simpa only [FromU128U32.from_val_eq] using spec_imp_exists (U128.mul_spec fits)

private theorem wrap_once (n d : ℕ) (positive : 0 < d) (cap : n < d + d) :
    ((n % d : ℕ) : ℝ) / (d : ℝ) =
      if (n : ℝ) / (d : ℝ) < 1 then (n : ℝ) / (d : ℝ) else (n : ℝ) / (d : ℝ) - 1 := by
  have posReal : 0 < (d : ℝ) := Nat.cast_pos.mpr positive
  have cut : (n : ℝ) / (d : ℝ) < 1 ↔ n < d := by
    rw [div_lt_iff₀ posReal, one_mul, Nat.cast_lt]
  by_cases interior : n < d
  · rw [if_pos (cut.mpr interior), Nat.mod_eq_of_lt interior]
  · have larger : d ≤ n := Nat.le_of_not_gt interior
    have remainder : n - d < d := by omega
    rw [if_neg (fun h => interior (cut.mp h)), Nat.mod_eq_sub_mod larger,
      Nat.mod_eq_of_lt remainder, Nat.cast_sub larger, sub_div, div_self posReal.ne']

/-- The original two admitted positive `u32` denominator words fit exactly.
    The source constructor reduces the sum of start and span modulo one turn. -/
theorem end_returns (start : RationalTurn3) (span : TurnSpan3)
    (startReduced : start.numerator.val < start.denominator.val)
    (spanPositive : 0 < span.numerator.val) (spanUnit : span.numerator.val ≤ span.denominator.val) :
    let total : ℝ := (start.numerator.val : ℝ) / start.denominator.val +
      (span.numerator.val : ℝ) / span.denominator.val
    ∃ out : Ratio, Ratio.end start span = ok (.Ok out) ∧
      out.n.val < out.d.val ∧ 0 < out.d.val ∧ out.d.val ≤ 2 ^ 64 ∧
      Nat.Coprime out.n.val out.d.val ∧
      (out.n.val : ℝ) / out.d.val = (if total < 1 then total else total - 1) := by
  obtain ⟨left, leftCall, leftValue⟩ := word_product start.numerator span.denominator
  obtain ⟨right, rightCall, rightValue⟩ := word_product span.numerator start.denominator
  have sumCap : left.val + right.val ≤ U128.max := by
    rw [leftValue, rightValue]
    exact (Nat.add_le_add (word_product_cap _ _) (word_product_cap _ _)).trans
      (by norm_num [U128.max, U128.numBits])
  obtain ⟨numerator, sumCall, sumValue⟩ := spec_imp_exists (U128.add_spec sumCap)
  obtain ⟨denominator, denCall, denValue⟩ := word_product start.denominator span.denominator
  have startPos := Nat.zero_lt_of_lt startReduced
  have spanPos := spanPositive.trans_le spanUnit
  have denPositive : 0 < denominator.val := by rw [denValue]; exact Nat.mul_pos startPos spanPos
  have firstSmaller : left.val < denominator.val := by
    rw [leftValue, denValue]
    exact Nat.mul_lt_mul_of_pos_right startReduced spanPos
  have secondSmaller : right.val ≤ denominator.val := by
    rw [rightValue, denValue, Nat.mul_comm start.denominator.val span.denominator.val]
    exact Nat.mul_le_mul_right _ spanUnit
  have numCap : numerator.val < denominator.val + denominator.val := by omega
  obtain ⟨out, built, reduced, positive, bound, coprime, represented⟩ :=
    Navier.PeriodicPatchTractionSource.RatioRelative.new_returns numerator denominator denPositive
  refine ⟨out, ?_, reduced, positive, bound.trans (denValue.symm ▸ word_product_cap _ _), coprime, ?_⟩
  · simp only [Ratio.end, lift, bind_tc_ok, leftCall, rightCall, sumCall, denCall]
    exact built
  · have exactSum : (numerator.val : ℝ) / denominator.val =
        (start.numerator.val : ℝ) / start.denominator.val +
          (span.numerator.val : ℝ) / span.denominator.val := by
      rw [sumValue, leftValue, rightValue, denValue]
      push_cast
      have startNZ : (start.denominator.val : ℝ) ≠ 0 := by exact_mod_cast startPos.ne'
      have spanNZ : (span.denominator.val : ℝ) ≠ 0 := by exact_mod_cast spanPos.ne'
      field_simp
    rw [represented, wrap_once numerator.val denominator.val denPositive numCap, exactSum]

end Navier.XPatchRatioEndCapture

/-- info: 'Navier.XPatchRatioEndCapture.end_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchRatioEndCapture.end_returns
