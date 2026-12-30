import Mhd.Generated.CoupledPairing
import Mhd.Replay.NativeCtReplay

/-! The binder checks exactly the identities proved for the integer tangent.
Quantization uses the signs of the residual relative to the two half-unit boundaries. -/

namespace Mhd.CoupledBinder

open Aeneas Aeneas.Std Result
open Mhd.Generated.CoupledPairing
open Mhd.Generated.NativeCt.native_ct_replay.kernel (WorkLedger)
open Mhd.NativeCtReplay (Balanced)

set_option autoImplicit false

private theorem cancel_iff (x y : I128) :
    cancel x y = ok true ↔ x.val + y.val = 0 := by
  have h := I128.checked_add_bv_spec x y
  change (match I128.checked_add x y with | some _ => _ | none => _) at h
  cases he : I128.checked_add x y with
  | none =>
    rw [he] at h
    have hn : x.val + y.val ≠ 0 := fun hz ↦ h (by rw [hz, I128.min_eq, I128.max_eq]; decide)
    simp [cancel, lift, he, hn]
  | some z =>
    rw [he] at h
    simp only [cancel, lift, he, bind_tc_ok, Result.ok.injEq, decide_eq_true_eq,
      IScalar.eq_equiv, h.2.2.1, show (0#i128).val = 0 by rfl]

private theorem exchange_iff (e m l : I128) :
    exchange e m l = ok true ↔ m.val = e.val ∧ m.val + l.val = 0 := by
  simp only [exchange, IScalar.eq_equiv]
  split
  · rename_i he
    rw [cancel_iff, and_iff_right he.symm]
  · rename_i he
    simp [Ne.symm he]

private theorem dissipation_iff (loss work : I128) :
    dissipation loss work = ok true ↔ work.val + loss.val = 0 ∧ 0 ≤ loss.val := by
  simp only [dissipation, ge_iff_le, IScalar.le_equiv, show (0#i128).val = 0 by rfl]
  split <;> simp_all [cancel_iff, add_comm]

def check (w : WorkLedger) : Result Bool :=
  paired (w.ideal_edge_work_numerator, w.ideal_magnetic_work_numerator, w.lorentz_work_numerator)
    (w.joule_loss_numerator, w.resistive_magnetic_work_numerator)
    (w.pressure_divergence_work_numerator, w.pressure_force_work_numerator)
    (w.viscous_loss_numerator, w.viscous_force_work_numerator)

private theorem andThen (a b : Result Bool) :
    (do let x ← a; if x then b else ok false) = ok true ↔ a = ok true ∧ b = ok true := by
  cases a with
  | ok v => cases v <;> simp
  | fail e => simp
  | div => simp

/-- Applies in particular to the actual output of NativeCtReplay.replay_spec. -/
theorem check_iff (w : WorkLedger) : check w = ok true ↔ Balanced w := by
  change (do
    let e ← exchange w.ideal_edge_work_numerator w.ideal_magnetic_work_numerator w.lorentz_work_numerator
    if e then
      let r ← dissipation w.joule_loss_numerator w.resistive_magnetic_work_numerator
      if r then
        if w.pressure_divergence_work_numerator = w.pressure_force_work_numerator then
          dissipation w.viscous_loss_numerator w.viscous_force_work_numerator
        else ok false
      else ok false
    else ok false) = ok true ↔ Balanced w
  simp only [andThen, exchange_iff, dissipation_iff, IScalar.eq_equiv]
  split
  · rename_i pressure
    simp only [dissipation_iff]
    exact ⟨fun ⟨⟨hi, he⟩, ⟨hr, hj⟩, hv, hn⟩ ↦ ⟨hi, he, hr, pressure.symm, hv, hj, hn⟩,
      fun h ↦ ⟨⟨h.induction, h.exchange⟩, ⟨h.resistive, h.joule_nonnegative⟩,
        h.viscous, h.viscous_nonnegative⟩⟩
  · rename_i pressure
    exact ⟨fun h ↦ (by cases h.2.2), fun h ↦ (pressure h.pressure.symm).elim⟩

/-- Exact comparison inputs characterize the entire nearest-even cell, including both ties. -/
theorem keep_iff (q : ℤ) (x unit : ℝ) :
    let r := x - q * unit
    adjust (decide (q % 2 ≠ 0)) (decide (unit / 2 < r)) (decide (r = unit / 2))
      (decide (r < -(unit / 2))) (decide (r = -(unit / 2))) = ok .Keep ↔
    |r| < unit / 2 ∨ (|r| = unit / 2 ∧ q % 2 = 0) := by
  intro r
  by_cases h : q % 2 = 0
  · simp [adjust, h, ← le_iff_lt_or_eq, abs_le]
    grind
  · simp [adjust, h, abs_lt]
    grind

/-- Positive units make every retained integer a global nearest neighbor. -/
theorem nearest (q z : ℤ) (x unit : ℝ) (hu : 0 < unit)
    (kept : let r := x - q * unit
            adjust (decide (q % 2 ≠ 0)) (decide (unit / 2 < r)) (decide (r = unit / 2))
              (decide (r < -(unit / 2))) (decide (r = -(unit / 2))) = ok .Keep) :
    |x - q * unit| ≤ |x - z * unit| := by
  have bound : |x - q * unit| ≤ unit / 2 := by
    rcases (keep_iff q x unit).mp kept with h | h
    · exact h.le
    · exact h.1.le
  rcases lt_trichotomy z q with h | h | h
  · have step : (z : ℝ) + 1 ≤ q := by exact_mod_cast (show z + 1 ≤ q by omega)
    apply bound.trans
    apply le_trans _ (le_abs_self _)
    linarith [(abs_le.mp bound).1, mul_le_mul_of_nonneg_right step hu.le]
  · rw [h]
  · have step : (q : ℝ) + 1 ≤ z := by exact_mod_cast (show q + 1 ≤ z by omega)
    apply bound.trans
    apply le_trans _ (neg_le_abs _)
    linarith [(abs_le.mp bound).2, mul_le_mul_of_nonneg_right step hu.le]

end Mhd.CoupledBinder
