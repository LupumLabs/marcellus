import Navier.PeriodicPatchTractionSource.Library
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The emitted rational phase for the cell-centred slot of the patch tables. -/

open Aeneas Aeneas.Std Result ControlFlow WP NavierPeriodicPatchTractionSource

namespace Navier.PeriodicPatchTractionSource.RatioRelative

open cartesian.stokes3.stress.patch.geometry (gcd gcd_loop Ratio)

set_option autoImplicit false

private theorem gcd_spec (a b : U128) :
    gcd a b ⦃ result => result.val = Nat.gcd a.val b.val ⦄ := by
  unfold cartesian.stokes3.stress.patch.geometry.gcd gcd_loop
  apply loop.spec_decr_nat
    (measure := fun state : U128 × U128 => state.2.val)
    (inv := fun state => Nat.gcd state.1.val state.2.val = Nat.gcd a.val b.val)
    (body := fun (first, second) => gcd_loop.body first second)
    (x := (a,b))
  · rintro ⟨first, second⟩ invariant
    dsimp only at invariant ⊢
    by_cases zero : second = 0#u128
    · simpa [gcd_loop.body, zero] using invariant
    · have nonzero : second.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
      obtain ⟨rest, called, value⟩ := spec_imp_exists (U128.rem_spec first (y := second) nonzero)
      simp only [gcd_loop.body, bne_iff_ne, if_pos zero, called, bind_tc_ok, spec_ok]
      refine ⟨?_, ?_⟩
      · rw [value, Nat.gcd_comm second.val, ← Nat.gcd_rec second.val first.val,
          Nat.gcd_comm second.val first.val]
        exact invariant
      · rw [value]
        exact Nat.mod_lt _ (Nat.pos_of_ne_zero nonzero)
  · rfl

theorem gcd_returns (a b : U128) :
    ∃ result, gcd a b = ok result ∧ result.val = Nat.gcd a.val b.val :=
  spec_imp_exists (gcd_spec a b)

/-- The constructor cancels the actual gcd and preserves the normalized real ratio. -/
theorem new_returns (n d : U128) (positive : 0 < d.val) :
    ∃ output : Ratio, Ratio.new n d = ok (.Ok output) ∧
      output.n.val < output.d.val ∧ 0 < output.d.val ∧ output.d.val ≤ d.val ∧
      Nat.Coprime output.n.val output.d.val ∧
      (output.n.val : ℝ) / (output.d.val : ℝ) = ((n.val % d.val : ℕ) : ℝ) / (d.val : ℝ) := by
  have nonzero : d ≠ 0#u128 := by
    rintro rfl
    exact Nat.lt_irrefl _ positive
  obtain ⟨residue, modCall, modValue⟩ := spec_imp_exists (U128.rem_spec n (y := d) positive.ne')
  obtain ⟨common, gcdCall, gcdValue⟩ := gcd_returns residue d
  have gcdPositive : 0 < Nat.gcd residue.val d.val := Nat.gcd_pos_of_pos_right residue.val positive
  have commonPositive : 0 < common.val := gcdValue.symm ▸ gcdPositive
  obtain ⟨num, numCall, numValue⟩ :=
    spec_imp_exists (U128.div_spec residue (y := common) commonPositive.ne')
  obtain ⟨den, denCall, denValue⟩ :=
    spec_imp_exists (U128.div_spec d (y := common) commonPositive.ne')
  have numCancel : num.val * common.val = residue.val := by
    rw [numValue, gcdValue, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  have denCancel : den.val * common.val = d.val := by
    rw [denValue, gcdValue, Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  have reduced : num.val < den.val := by
    apply Nat.lt_of_mul_lt_mul_right (a := common.val)
    simpa only [numCancel, denCancel, modValue] using Nat.mod_lt n.val positive
  have denPositive : 0 < den.val := Nat.zero_lt_of_lt reduced
  have denBound : den.val ≤ d.val := denValue.symm ▸ Nat.div_le_self _ _
  have coprime : Nat.Coprime num.val den.val := by
    rw [numValue, denValue, gcdValue]
    exact Nat.coprime_div_gcd_div_gcd gcdPositive
  have commonNonzeroR : (common.val : ℝ) ≠ 0 := by exact_mod_cast commonPositive.ne'
  have numCancelR : (num.val : ℝ) * (common.val : ℝ) = (residue.val : ℝ) := by
    exact_mod_cast numCancel
  have denCancelR : (den.val : ℝ) * (common.val : ℝ) = (d.val : ℝ) := by
    exact_mod_cast denCancel
  have exactRatio : (num.val : ℝ) / (den.val : ℝ) =
      ((n.val % d.val : ℕ) : ℝ) / (d.val : ℝ) := by
    rw [← mul_div_mul_right _ _ commonNonzeroR, numCancelR, denCancelR, modValue]
  refine ⟨⟨num, den⟩, ?_, reduced, denPositive, denBound, coprime, exactRatio⟩
  simp only [Ratio.new, if_neg nonzero, modCall, bind_tc_ok, gcdCall, numCall, denCall]

private theorem widen_usize (word : Usize) : (UScalar.cast .U128 word).val = word.val := by
  simp only [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have bound := word.hBounds
  cases System.Platform.numBits_eq <;> scalar_tac

private theorem fits {n : ℕ} (bound : n ≤ 2 ^ 118) : n ≤ U128.max :=
  bound.trans (by norm_num [U128.max, U128.numBits])

private theorem checked_product (a b : U128) (bound : a.val * b.val ≤ U128.max) :
    ∃ output, U128.checked_mul a b = some output ∧ output.val = a.val * b.val := by
  have spec := U128.checked_mul_bv_spec a b
  cases call : U128.checked_mul a b with
  | none =>
    rw [call] at spec
    exact False.elim (Nat.not_lt_of_ge bound spec)
  | some output =>
    rw [call] at spec
    exact ⟨output, rfl, spec.2.1⟩

private theorem wrapped_sub (a b d : U128) (aSmall : a.val < d.val)
    (bSmall : b.val < d.val) :
    ∃ output : U128,
      (if b ≤ a then a - b else do let gap ← b - a; d - gap) = ok output ∧ output.val < d.val ∧
      (output.val : ℝ) / (d.val : ℝ) =
        if b.val ≤ a.val then ((a.val : ℝ) - b.val) / d.val
        else ((a.val : ℝ) - b.val) / d.val + 1 := by
  by_cases straight : b ≤ a
  · have order := (UScalar.le_equiv _ _).mp straight
    obtain ⟨output, called, value, _⟩ := spec_imp_exists (U128.sub_spec order)
    have parts : output.val + b.val = a.val := by omega
    have partsR : (output.val : ℝ) + (b.val : ℝ) = a.val := by exact_mod_cast parts
    refine ⟨output, by rwa [if_pos straight], by omega, ?_⟩
    rw [if_pos order, ← partsR, add_sub_cancel_right]
  · have order : a.val < b.val := by simpa only [UScalar.le_equiv, not_le] using straight
    obtain ⟨gap, gapCall, gapValue, _⟩ := spec_imp_exists (U128.sub_spec order.le)
    have gapSmall : gap.val < d.val := by omega
    obtain ⟨output, outputCall, outputValue, _⟩ := spec_imp_exists (U128.sub_spec gapSmall.le)
    have parts : output.val + b.val = d.val + a.val := by omega
    have partsR : (output.val : ℝ) + (b.val : ℝ) = (d.val : ℝ) + a.val := by exact_mod_cast parts
    have wrappedValue : (output.val : ℝ) = (a.val : ℝ) - b.val + d.val := by
      linarith only [partsR]
    have denominator : (d.val : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt aSmall).ne'
    refine ⟨output, ?_, by omega, ?_⟩
    · rw [if_neg straight, gapCall, bind_tc_ok, outputCall]
    · rw [if_neg (Nat.not_le_of_gt order), wrappedValue, add_div, div_self denominator]

/-- Offset word one selects the centre of the original indexed cell. The
returned residue wraps across the seam exactly once when the displacement
is negative, and its denominator remains suitable for Q64 conversion. -/
theorem relative_slot_zero_returns (input : Ratio) (index count : Usize)
    (inputReduced : input.n.val < input.d.val) (inputCap : input.d.val ≤ 2 ^ 64)
    (countMin : 3 ≤ count.val) (countCap : count.val ≤ 2 ^ 53) (inside : index.val < count.val) :
    let delta : ℝ := (input.n.val : ℝ) / (input.d.val : ℝ) - ((index.val : ℝ) + 1 / 2) / count.val
    ∃ output : Ratio, Ratio.relative input index count 1#u8 = ok (.Ok output) ∧
      output.n.val < output.d.val ∧ 0 < output.d.val ∧ output.d.val ≤ 2 ^ 118 ∧
      (output.n.val : ℝ) / (output.d.val : ℝ) =
        if 0 ≤ delta then delta else delta + 1 := by
  let delta : ℝ := (input.n.val : ℝ) / (input.d.val : ℝ) - ((index.val : ℝ) + 1 / 2) / count.val
  change ∃ output : Ratio, Ratio.relative input index count 1#u8 = ok (.Ok output) ∧
    output.n.val < output.d.val ∧ 0 < output.d.val ∧ output.d.val ≤ 2 ^ 118 ∧
    (output.n.val : ℝ) / (output.d.val : ℝ) = if 0 ≤ delta then delta else delta + 1
  have minimum : ¬ count < 3#usize := by scalar_tac
  obtain ⟨limit, shiftCall, limitValue, _⟩ :=
    spec_imp_exists (U128.ShiftLeft_IScalar_spec 1#u128 53#i32 (by decide) (by decide))
  have limitExact : limit.val = 2 ^ 53 := by
    rw [limitValue, U128.size_eq]
    decide
  have maximum : ¬ (UScalar.cast .U128 count) > limit := by
    rw [gt_iff_lt, UScalar.lt_equiv, widen_usize, limitExact]
    exact Nat.not_lt_of_ge countCap
  have inRange : ¬ index ≥ count := by scalar_tac
  have offsetAllowed : core.ops.range.RangeInclusive.contains core.cmp.PartialOrdU8
      core.cmp.PartialOrdU8 core.cmp.PartialOrdU8 ⟨1#u8, 2#u8, false⟩ 1#u8 = ok true := by
    rw [Library.range_contains_unexhausted]
    rfl
  have twiceCount : 2 * count.val ≤ 2 ^ 54 := by omega
  have twiceIndex : 2 * index.val + 1 < 2 * count.val := by omega
  obtain ⟨sampleD, denScale, denValue⟩ := spec_imp_exists
    (U128.mul_spec (x := 2#u128) (y := UScalar.cast .U128 count)
      (fits (by rw [widen_usize]; change 2 * count.val ≤ 2 ^ 118; omega)))
  rw [widen_usize] at denValue
  change sampleD.val = 2 * count.val at denValue
  obtain ⟨doubled, indexScale, indexValue⟩ := spec_imp_exists
    (U128.mul_spec (x := 2#u128) (y := UScalar.cast .U128 index)
      (fits (by rw [widen_usize]; change 2 * index.val ≤ 2 ^ 118; omega)))
  rw [widen_usize] at indexValue
  change doubled.val = 2 * index.val at indexValue
  obtain ⟨indexPlus, offsetAdd, plusValue⟩ := spec_imp_exists
    (U128.add_spec (x := doubled) (y := core.convert.num.FromU128U8.from 1#u8)
      (fits (by rw [indexValue, core.convert.num.FromU128U8.from_val_eq]; change 2 * index.val + 1 ≤ 2 ^ 118; omega)))
  rw [indexValue, core.convert.num.FromU128U8.from_val_eq] at plusValue
  change indexPlus.val = 2 * index.val + 1 at plusValue
  have sampleDPositive : 0 < sampleD.val := by omega
  obtain ⟨sampleN, sampleMod, sampleValue⟩ :=
    spec_imp_exists (U128.rem_spec indexPlus (y := sampleD) sampleDPositive.ne')
  rw [Nat.mod_eq_of_lt (by omega : indexPlus.val < sampleD.val), plusValue] at sampleValue
  have sampleSmall : sampleN.val < sampleD.val := by omega
  have commonBound : input.d.val * sampleD.val ≤ 2 ^ 118 := by
    exact (Nat.mul_le_mul inputCap (denValue.symm ▸ twiceCount)).trans (by decide)
  have leftBelow : input.n.val * sampleD.val < input.d.val * sampleD.val :=
    Nat.mul_lt_mul_of_pos_right inputReduced sampleDPositive
  have rightBelow : sampleN.val * input.d.val < input.d.val * sampleD.val := by
    rw [Nat.mul_comm input.d.val]
    exact Nat.mul_lt_mul_of_pos_right sampleSmall (Nat.zero_lt_of_lt inputReduced)
  obtain ⟨commonD, commonCall, commonValue⟩ :=
    checked_product input.d sampleD (fits commonBound)
  obtain ⟨left, leftCall, leftValue⟩ :=
    checked_product input.n sampleD (fits (leftBelow.le.trans commonBound))
  obtain ⟨right, rightCall, rightValue⟩ :=
    checked_product sampleN input.d (fits (rightBelow.le.trans commonBound))
  have leftSmall : left.val < commonD.val := by simpa only [leftValue, commonValue] using leftBelow
  have rightSmall : right.val < commonD.val := by simpa only [rightValue, commonValue] using rightBelow
  obtain ⟨wrapped, wrapCall, wrapSmall, wrapValue⟩ := wrapped_sub left right commonD leftSmall rightSmall
  obtain ⟨output, newCall, reduced, positive, bounded, _, ratioValue⟩ :=
    new_returns wrapped commonD (Nat.zero_lt_of_lt wrapSmall)
  refine ⟨output, ?_, reduced, positive, bounded.trans (commonValue.symm ▸ commonBound), ?_⟩
  · unfold Ratio.relative
    simp only [if_neg minimum, lift, bind_tc_ok, shiftCall, if_neg maximum, if_neg inRange,
      core.ops.range.RangeInclusive.new, offsetAllowed, if_true, denScale, indexScale,
      offsetAdd, sampleMod, commonCall, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, leftCall, rightCall, wrapCall, newCall]
  · have leftR : (left.val : ℝ) = (input.n.val : ℝ) * (sampleD.val : ℝ) := by exact_mod_cast leftValue
    have rightR : (right.val : ℝ) = (sampleN.val : ℝ) * (input.d.val : ℝ) := by exact_mod_cast rightValue
    have commonR : (commonD.val : ℝ) = (input.d.val : ℝ) * (sampleD.val : ℝ) := by exact_mod_cast commonValue
    have denR : (input.d.val : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt inputReduced).ne'
    have sampleDR : (sampleD.val : ℝ) ≠ 0 := by exact_mod_cast sampleDPositive.ne'
    have countR : (count.val : ℝ) ≠ 0 := by exact_mod_cast (by omega : count.val ≠ 0)
    have sampleR : (sampleN.val : ℝ) / (sampleD.val : ℝ) = ((index.val : ℝ) + 1 / 2) / count.val := by
      rw [sampleValue, denValue]
      push_cast
      field_simp [countR]
    have difference : ((left.val : ℝ) - right.val) / (commonD.val : ℝ) = delta := by
      unfold delta
      rw [sub_div, leftR, rightR, commonR, mul_div_mul_right _ _ sampleDR,
        mul_comm (input.d.val : ℝ) (sampleD.val : ℝ), mul_div_mul_right _ _ denR, sampleR]
    have commonPositive : 0 < (commonD.val : ℝ) := by
      exact_mod_cast Nat.zero_lt_of_lt wrapSmall
    have selected : right.val ≤ left.val ↔ 0 ≤ delta := by
      rw [← difference, le_div_iff₀ commonPositive, zero_mul, sub_nonneg]
      exact_mod_cast (Iff.rfl : right.val ≤ left.val ↔ right.val ≤ left.val)
    rw [ratioValue, Nat.mod_eq_of_lt wrapSmall, wrapValue, difference]
    by_cases straight : right.val ≤ left.val
    · simp only [if_pos straight, if_pos (selected.mp straight)]
    · simp only [if_neg straight, if_neg (fun h => straight (selected.mpr h))]

end Navier.PeriodicPatchTractionSource.RatioRelative

/-- info: 'Navier.PeriodicPatchTractionSource.RatioRelative.gcd_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PeriodicPatchTractionSource.RatioRelative.gcd_returns

/-- info: 'Navier.PeriodicPatchTractionSource.RatioRelative.new_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PeriodicPatchTractionSource.RatioRelative.new_returns

/-- info: 'Navier.PeriodicPatchTractionSource.RatioRelative.relative_slot_zero_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.PeriodicPatchTractionSource.RatioRelative.relative_slot_zero_returns
