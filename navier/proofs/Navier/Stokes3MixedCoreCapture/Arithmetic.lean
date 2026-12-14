import Navier.Stokes3MixedCoreCapture.RootReplay
import Mathlib.Tactic

/-! Directed arithmetic of the emitted near-row kernel. -/

open Aeneas Aeneas.Std Result WP

namespace NavierStokes3MixedCoreCapture

open cartesian.stokes3.certificate.observation.row

set_option autoImplicit false

private def Fits (z : Int) : Prop := I128.min ≤ z ∧ z ≤ I128.max

private theorem min_nonpositive : I128.min ≤ 0 := by norm_num [I128.min_eq]

private theorem add_returns (x y : I128) (fit : Fits (x.val + y.val)) :
    ∃ z, mixed_core.add x y = ok (.Ok z) ∧ z.val = x.val + y.val := by
  obtain ⟨z, call, value⟩ := spec_imp_exists (I128.add_spec (x := x) (y := y) fit.1 fit.2)
  refine ⟨z, ?_, value⟩
  rw [mixed_core.add, I128.checked_add, Aeneas.Std.core.num.checked_add_IScalar, call]
  rfl

private theorem add_overflow (x y : I128) (overflow : I128.max < x.val + y.val) :
    mixed_core.add x y = ok (.Err .Arithmetic) := by
  have meaning := I128.checked_add_bv_spec x y
  cases call : I128.checked_add x y with
  | none => rw [mixed_core.add, call]; rfl
  | some out =>
    change Aeneas.Std.core.num.checked_add_IScalar x y = some out at call
    rw [call] at meaning
    exact (not_le_of_gt overflow meaning.2.1).elim

/-- The candidate I32 absolute-value model returns the exact unsigned magnitude, including MIN. -/
theorem unsigned_abs_returns (x : I32) :
    ∃ out : U32, core.num.I32.unsigned_abs x = ok out ∧ out.val = x.val.natAbs := by
  have lo : I32.min ≤ x.val := by scalar_tac
  have hi : x.val ≤ I32.max := by scalar_tac
  have fits : UScalar.inBounds .U32 x.val.natAbs := by
    change x.val.natAbs < 2 ^ 32
    norm_num [I32.min_eq, I32.max_eq] at lo hi ⊢
    omega
  have classified := UScalar.tryMk_eq .U32 x.val.natAbs
  unfold core.num.I32.unsigned_abs
  cases call : UScalar.tryMk .U32 x.val.natAbs with
  | ok out => rw [call] at classified; exact ⟨out, rfl, classified.1⟩
  | fail _ => rw [call] at classified; exact (classified fits).elim
  | div => rw [call] at classified; exact classified.elim

private theorem denominator_pred_returns (d : I128) (pos : 0 < d.val) :
    ∃ out, d - 1#i128 = ok out ∧ out.val = d.val - 1 := by
  have upper : d.val ≤ I128.max := by scalar_tac
  have low : I128.min ≤ d.val - (1#i128).val := by
    change I128.min ≤ d.val - 1
    have := min_nonpositive
    omega
  have high : d.val - (1#i128).val ≤ I128.max := by
    change d.val - 1 ≤ I128.max
    omega
  exact spec_imp_exists (I128.sub_spec (x := d) (y := 1#i128) low high)

private theorem lifted_returns (r : mixed_core.Ratio) (nonneg : 0 ≤ r.numerator.val)
    (positive : 0 < r.denominator.val) (fit : r.numerator.val + r.denominator.val - 1 ≤ I128.max) :
    ∃ raised, r.lifted_numerator = ok (.Ok raised) ∧
      raised.val = r.numerator.val + r.denominator.val - 1 := by
  obtain ⟨pred, predCall, predValue⟩ := denominator_pred_returns r.denominator positive
  have room : Fits (r.numerator.val + pred.val) := by
    unfold Fits
    have := min_nonpositive
    omega
  obtain ⟨out, added, value⟩ := add_returns r.numerator pred room
  have first : ¬ r.numerator < 0#i128 := by change ¬ r.numerator.val < 0; omega
  have second : ¬ r.denominator ≤ 0#i128 := by change ¬ r.denominator.val ≤ 0; omega
  refine ⟨out, ?_, by omega⟩
  simp only [mixed_core.Ratio.lifted_numerator, if_neg first, if_neg second, predCall,
    bind_tc_ok, added]

/-- Exact positive ceiling division as emitted, including the least-integer inequalities. -/
theorem ratio_ceil_returns (r : mixed_core.Ratio) (nonneg : 0 ≤ r.numerator.val)
    (positive : 0 < r.denominator.val) (fit : r.numerator.val + r.denominator.val - 1 ≤ I128.max) :
    ∃ q, r.ceil = ok (.Ok q) ∧ 0 ≤ q.val ∧
      q.val = (r.numerator.val + r.denominator.val - 1) / r.denominator.val ∧
      (q.val - 1) * r.denominator.val < r.numerator.val ∧
      r.numerator.val ≤ q.val * r.denominator.val := by
  obtain ⟨raised, raisedCall, raisedValue⟩ := lifted_returns r nonneg positive fit
  have raisedNonneg : 0 ≤ raised.val := by omega
  obtain ⟨q, divided, qValue⟩ := IScalar.div_spec (x := raised) (y := r.denominator)
    positive.ne' (by omega)
  rw [Int.tdiv_eq_ediv_of_nonneg raisedNonneg] at qValue
  have qNonneg : 0 ≤ q.val := qValue ▸ Int.ediv_nonneg raisedNonneg positive.le
  have decomposition := Int.emod_add_ediv_mul raised.val r.denominator.val
  have remainderLo := Int.emod_nonneg raised.val positive.ne'
  have remainderHi := Int.emod_lt_of_pos raised.val positive
  rw [← qValue] at decomposition
  refine ⟨q, ?_, qNonneg, by rw [qValue, raisedValue], ?_, by omega⟩
  · simp only [mixed_core.Ratio.ceil, raisedCall, bind_tc_ok,
      Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch, divided]
  · rw [sub_mul, one_mul]
    omega

private theorem ceil_of_lifted_refusal (r : mixed_core.Ratio)
    (refusal : r.lifted_numerator = ok (.Err .Arithmetic)) :
    r.ceil = ok (.Err .Arithmetic) := by
  rw [mixed_core.Ratio.ceil, refusal]
  rfl

/-- A negative numerator or nonpositive denominator is refused before division. -/
theorem ratio_ceil_domain_refusal (r : mixed_core.Ratio)
    (bad : r.numerator.val < 0 ∨ r.denominator.val ≤ 0) : r.ceil = ok (.Err .Arithmetic) := by
  apply ceil_of_lifted_refusal
  unfold mixed_core.Ratio.lifted_numerator
  by_cases negative : r.numerator < 0#i128
  · rw [if_pos negative]
  · have nonpositive : r.denominator ≤ 0#i128 := by
      change ¬ r.numerator.val < 0 at negative
      change r.denominator.val ≤ 0
      omega
    rw [if_neg negative, if_pos nonpositive]

/-- With valid signs the checked addition refuses a ceiling numerator above the word range. -/
theorem ratio_ceil_capacity_refusal (r : mixed_core.Ratio) (nonneg : 0 ≤ r.numerator.val)
    (positive : 0 < r.denominator.val) (overflow : I128.max < r.numerator.val + r.denominator.val - 1) :
    r.ceil = ok (.Err .Arithmetic) := by
  apply ceil_of_lifted_refusal
  obtain ⟨pred, predCall, predValue⟩ := denominator_pred_returns r.denominator positive
  have first : ¬ r.numerator < 0#i128 := by change ¬ r.numerator.val < 0; omega
  have second : ¬ r.denominator ≤ 0#i128 := by change ¬ r.denominator.val ≤ 0; omega
  simp only [mixed_core.Ratio.lifted_numerator, if_neg first, if_neg second, predCall,
    bind_tc_ok, add_overflow r.numerator pred (by omega)]

end NavierStokes3MixedCoreCapture

/-- info: 'NavierStokes3MixedCoreCapture.unsigned_abs_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedCoreCapture.unsigned_abs_returns

/-- info: 'NavierStokes3MixedCoreCapture.ratio_ceil_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedCoreCapture.ratio_ceil_returns

/-- info: 'NavierStokes3MixedCoreCapture.ratio_ceil_domain_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedCoreCapture.ratio_ceil_domain_refusal

/-- info: 'NavierStokes3MixedCoreCapture.ratio_ceil_capacity_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedCoreCapture.ratio_ceil_capacity_refusal
