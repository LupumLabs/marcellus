import Navier.GraphHeightFootprintSource.Footprint
import Mathlib.Tactic.IntervalCases

/-! Total execution and the exact integer operands of the extracted footprint descriptor. -/

open Aeneas Aeneas.Std Result WP

namespace NavierHeightFootprintSource

set_option autoImplicit false
set_option warningAsError true

abbrev AxisData := Std.U32 × Std.I32 × Std.I32 × Std.I64

/-- The integer limbs of four times the sine at a residue modulo eight. -/
def residueNumerator : ℤ → ℤ × ℤ
  | 1 | 3 => (0, 2)
  | 2 => (4, 0)
  | 5 | 7 => (0, -2)
  | 6 => (-4, 0)
  | _ => (0, 0)

private theorem widened_magnitude (index : Std.I32) :
    let widened := core.convert.num.FromI64I32.from index
    ∃ n : Std.I64,
      (if widened < 0#i64 then -. widened else ok widened) = ok n ∧
      n.val = (index.val.natAbs : ℤ) := by
  dsimp only
  let widened := core.convert.num.FromI64I32.from index
  change ∃ n : Std.I64, (if widened < 0#i64 then -. widened else ok widened) = ok n ∧ _
  have widenedValue : widened.val = index.val := core.convert.num.FromI64I32.from_val_eq index
  have inputBounds := index.hBounds
  have notMin : widened ≠ IScalar.min .I64 := by scalar_tac
  by_cases negative : widened < 0#i64
  · have negativeValue : index.val < 0 := by scalar_tac
    obtain ⟨n, computed, value⟩ := spec_imp_exists (IScalar.neg_step widened notMin)
    exact ⟨n, by simpa only [if_pos negative, HNeg.hNeg] using computed,
      by rw [value, widenedValue, Int.ofNat_natAbs_of_nonpos negativeValue.le]⟩
  · have nonnegative : 0 ≤ index.val := by scalar_tac
    exact ⟨widened, if_neg negative, by rw [widenedValue, Int.natAbs_of_nonneg nonnegative]⟩

theorem axis_weight_data (index : Std.I32) :
    ∃ out : AxisData, axis_weight index = ok out ∧
      if index.val = 0 then out = (0#u32, 1#i32, 0#i32, 1#i64)
      else out.1.val = 1 ∧ out.2.2.2.val = (index.val.natAbs : ℤ) ∧
        (out.2.1.val, out.2.2.1.val) = residueNumerator ((index.val.natAbs : ℤ) % 8) := by
  obtain ⟨n, magnitudeCall, magnitudeValue⟩ := widened_magnitude index
  unfold axis_weight
  simp only [lift, bind_tc_ok]
  rw [magnitudeCall]
  simp only [bind_tc_ok]
  by_cases zero : index.val = 0
  · have nZero : n = 0#i64 := by
      apply IScalar.eq_of_val_eq
      simp [magnitudeValue, zero]
    simp only [zero, nZero]
    exact ⟨_, rfl, rfl⟩
  · have nPos : 0 < n.val := by omega
    have nNonzero : n ≠ 0#i64 := by scalar_tac
    obtain ⟨residue, remCall, remValue⟩ := spec_imp_exists
      (I64.rem_spec n (y := 8#i64) (by decide))
    have residueValue : residue.val = (index.val.natAbs : ℤ) % 8 := by
      change residue.val = Int.tmod n.val 8 at remValue
      rw [remValue, Int.tmod_eq_emod_of_nonneg nPos.le, magnitudeValue]
    simp only [if_neg zero, if_neg nNonzero, remCall]
    simp only [bind_tc_ok, ← residueValue]
    have residueNonneg : 0 ≤ residue.val := residueValue ▸ Int.emod_nonneg _ (by decide)
    have residueSmall : residue.val < 8 := residueValue ▸ Int.emod_lt_of_pos _ (by decide)
    interval_cases h : residue.val <;>
      (first
      | rw [show residue = 0#i64 from IScalar.eq_of_val_eq h]
      | rw [show residue = 1#i64 from IScalar.eq_of_val_eq h]
      | rw [show residue = 2#i64 from IScalar.eq_of_val_eq h]
      | rw [show residue = 3#i64 from IScalar.eq_of_val_eq h]
      | rw [show residue = 4#i64 from IScalar.eq_of_val_eq h]
      | rw [show residue = 5#i64 from IScalar.eq_of_val_eq h]
      | rw [show residue = 6#i64 from IScalar.eq_of_val_eq h]
      | rw [show residue = 7#i64 from IScalar.eq_of_val_eq h]
      ) <;> exact ⟨_, rfl, rfl, magnitudeValue, rfl⟩

end NavierHeightFootprintSource
