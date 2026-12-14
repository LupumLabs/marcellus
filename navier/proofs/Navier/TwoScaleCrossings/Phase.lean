import Navier.FirstGateTransferSource.AffineFlow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! Normal flight across two panels with a common first-panel clock. -/

namespace Navier.TwoScaleCrossings

open Navier.FirstGateTransferSource (AffineFlow)

noncomputable section

/-- Sealed lower outer face and a signed rate of q at the shared face. -/
def lowerNormal (q : ℝ) : AffineFlow := ⟨q, q⟩

/-- Sealed upper outer face and the same signed rate at the shared face. -/
def upperNormal (q : ℝ) : AffineFlow := ⟨q, -q⟩

/-- Launch that leaves residual -r*q₂ at the end of the first panel. -/
def launch (q₁ q₂ hold r : ℝ) : ℝ :=
  (1 - r * q₂) * Real.exp (-(q₁ * hold)) - 1

/-- Algebraic zero time for q > 0 and r*q < 1. The forward-panel domain is 0 ≤ r*q < 1. -/
def crossingTime (q r : ℝ) : ℝ := -Real.log (1 - r * q) / q

theorem lower_evolve {q : ℝ} (hq : q ≠ 0) (start time : ℝ) :
    (lowerNormal q).evolve start time = (1 + start) * Real.exp (q * time) - 1 := by
  simp only [lowerNormal, AffineFlow.evolve, if_neg hq, AffineFlow.rate]
  field_simp
  ring

theorem upper_evolve_from_contact {q : ℝ} (hq : q ≠ 0) (time : ℝ) :
    (upperNormal q).evolve 0 time = 1 - Real.exp (-(q * time)) := by
  simp only [upperNormal, AffineFlow.evolve, if_neg (neg_ne_zero.mpr hq), AffineFlow.rate,
    mul_zero, add_zero, zero_add, neg_mul]
  field_simp
  ring

theorem both_face_rates (q : ℝ) :
    (lowerNormal q).rate 0 = q ∧ (upperNormal q).rate 0 = q := by
  simp [lowerNormal, upperNormal, AffineFlow.rate]

theorem first_flight {q₁ : ℝ} (hq₁ : q₁ ≠ 0) (q₂ hold r t : ℝ) :
    (lowerNormal q₁).evolve (launch q₁ q₂ hold r) t =
      (1 - r * q₂) * Real.exp (q₁ * (t - hold)) - 1 := by
  rw [lower_evolve hq₁]
  unfold launch
  rw [show 1 + ((1 - r * q₂) * Real.exp (-(q₁ * hold)) - 1) =
    (1 - r * q₂) * Real.exp (-(q₁ * hold)) by ring]
  rw [mul_assoc, ← Real.exp_add,
    show -(q₁ * hold) + q₁ * t = q₁ * (t - hold) by ring]

theorem first_stays_in_lower_panel {q₁ q₂ hold r t : ℝ} (hq₁ : 0 < q₁)
    (phase_pos : 0 < r * q₂) (phase_lt_one : r * q₂ < 1) (ht : t ≤ hold) :
    -1 < (lowerNormal q₁).evolve (launch q₁ q₂ hold r) t ∧
      (lowerNormal q₁).evolve (launch q₁ q₂ hold r) t < 0 := by
  rw [first_flight hq₁.ne']
  have ha : 0 < 1 - r * q₂ := sub_pos.mpr phase_lt_one
  have he : Real.exp (q₁ * (t - hold)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hq₁.le (sub_nonpos.mpr ht))
  have positive := mul_pos ha (Real.exp_pos (q₁ * (t - hold)))
  have bounded : (1 - r * q₂) * Real.exp (q₁ * (t - hold)) < 1 := by
    calc
      (1 - r * q₂) * Real.exp (q₁ * (t - hold)) ≤ (1 - r * q₂) * 1 :=
        mul_le_mul_of_nonneg_left he ha.le
      _ = 1 - r * q₂ := mul_one _
      _ < 1 := sub_lt_self _ phase_pos
  exact ⟨by linarith only [positive], by linarith only [bounded]⟩

theorem first_exit_residual {q₁ : ℝ} (hq₁ : q₁ ≠ 0) (q₂ hold r : ℝ) :
    (lowerNormal q₁).evolve (launch q₁ q₂ hold r) hold = -r * q₂ := by
  rw [first_flight hq₁]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, neg_mul]
  ring

theorem second_flight {q : ℝ} (hq : q ≠ 0) (r t : ℝ) :
    (lowerNormal q).evolve (-r * q) t = (1 - r * q) * Real.exp (q * t) - 1 := by
  rw [lower_evolve hq, neg_mul, ← sub_eq_add_neg]

theorem second_strictMono {q r : ℝ} (hq : 0 < q) (phase_lt_one : r * q < 1) :
    StrictMono ((lowerNormal q).evolve (-r * q)) := by
  intro s t hst
  rw [second_flight hq.ne', second_flight hq.ne']
  exact sub_lt_sub_right
    (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hst hq))
      (sub_pos.mpr phase_lt_one)) 1

theorem crossingTime_pos {q r : ℝ} (hq : 0 < q) (phase_pos : 0 < r * q)
    (phase_lt_one : r * q < 1) : 0 < crossingTime q r :=
  div_pos (neg_pos.mpr (Real.log_neg (sub_pos.mpr phase_lt_one)
    (sub_lt_self _ phase_pos))) hq

theorem crossingTime_nonneg {q r : ℝ} (hq : 0 < q) (phase_nonneg : 0 ≤ r * q)
    (phase_lt_one : r * q < 1) : 0 ≤ crossingTime q r :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr phase_lt_one).le
    (sub_le_self _ phase_nonneg))) hq.le

theorem second_algebraic_zero {q r : ℝ} (hq : 0 < q) (phase_lt_one : r * q < 1) :
    (lowerNormal q).evolve (-r * q) (crossingTime q r) = 0 := by
  rw [second_flight hq.ne', crossingTime]
  have phase_pos : 0 < 1 - r * q := sub_pos.mpr phase_lt_one
  rw [mul_div_cancel₀ _ hq.ne', Real.exp_neg, Real.exp_log phase_pos,
    mul_inv_cancel₀ phase_pos.ne', sub_self]

theorem second_algebraic_zero_iff {q r t : ℝ} (hq : 0 < q) (phase_lt_one : r * q < 1) :
    (lowerNormal q).evolve (-r * q) t = 0 ↔ t = crossingTime q r := by
  rw [← second_algebraic_zero hq phase_lt_one]
  exact (second_strictMono hq phase_lt_one).injective.eq_iff

theorem second_contact_iff {q r t : ℝ} (hq : 0 < q) (phase_nonneg : 0 ≤ r * q)
    (phase_lt_one : r * q < 1) :
    (0 ≤ t ∧ (lowerNormal q).evolve (-r * q) t = 0) ↔ t = crossingTime q r := by
  constructor
  · exact fun contact ↦ (second_algebraic_zero_iff hq phase_lt_one).mp contact.2
  · rintro rfl
    exact ⟨crossingTime_nonneg hq phase_nonneg phase_lt_one, second_algebraic_zero hq phase_lt_one⟩

theorem crossing_before_hold_iff {q r hold : ℝ} (hq : 0 < q) (phase_nonneg : 0 ≤ r * q)
    (phase_lt_one : r * q < 1) :
    (0 ≤ crossingTime q r ∧ crossingTime q r < hold) ↔
      0 < (lowerNormal q).evolve (-r * q) hold := by
  have order : crossingTime q r < hold ↔ 0 < (lowerNormal q).evolve (-r * q) hold := by
    rw [← second_algebraic_zero hq phase_lt_one]
    exact ((second_strictMono hq phase_lt_one).lt_iff_lt).symm
  exact ⟨fun crossing ↦ order.mp crossing.2,
    fun afterContact ↦ ⟨crossingTime_nonneg hq phase_nonneg phase_lt_one, order.mpr afterContact⟩⟩

theorem second_positive_of_negative_phase {q r t : ℝ} (hq : 0 < q) (phase_neg : r * q < 0)
    (ht : 0 ≤ t) : 0 < (lowerNormal q).evolve (-r * q) t := by
  rw [second_flight hq.ne']
  have factor : 1 < 1 - r * q := by linarith only [phase_neg]
  have growth : 1 ≤ Real.exp (q * t) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg hq.le ht)
  apply sub_pos.mpr
  calc
    1 < (1 - r * q) * 1 := by simpa only [mul_one] using factor
    _ ≤ (1 - r * q) * Real.exp (q * t) :=
      mul_le_mul_of_nonneg_left growth (zero_lt_one.trans factor).le

theorem negative_phase_no_forward_root_example :
    crossingTime 1 (-(1 / 2 : ℝ)) < 0 ∧
      ∀ t : ℝ, 0 ≤ t → 0 < (lowerNormal 1).evolve (1 / 2) t := by
  constructor
  · unfold crossingTime
    rw [div_one, show 1 - (-(1 / 2 : ℝ)) * 1 = 3 / 2 by norm_num]
    exact neg_neg_of_pos (Real.log_pos (by norm_num))
  · intro t ht
    simpa only [neg_neg, mul_one] using second_positive_of_negative_phase
      (q := (1 : ℝ)) (r := -(1 / 2 : ℝ)) (by norm_num) (by norm_num) ht

theorem upper_stays_above_face {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    0 < (upperNormal q).evolve 0 t ∧ (upperNormal q).evolve 0 t < 1 := by
  rw [upper_evolve_from_contact hq.ne']
  have hlt : Real.exp (-(q * t)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hq ht))
  exact ⟨sub_pos.mpr hlt, sub_lt_self _ (Real.exp_pos _)⟩

/-- The elapsed contact gap exceeds the phase gap at every admissible shared rate. -/
theorem crossing_time_gap {q r s : ℝ} (hq : 0 < q) (hr : 0 ≤ r) (hrs : r < s)
    (hs : s * q < 1) : s - r < crossingTime q s - crossingTime q r := by
  let a := 1 - r * q
  let b := 1 - s * q
  have hb : 0 < b := sub_pos.mpr hs
  have hba : b < a := sub_lt_sub_left (mul_lt_mul_of_pos_right hrs hq) 1
  have ha : 0 < a := hb.trans hba
  have ha_le : a ≤ 1 := sub_le_self _ (mul_nonneg hr hq.le)
  have hratio : b / a < 1 := (div_lt_one ha).2 hba
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hb ha) hratio.ne
  rw [Real.log_div hb.ne' ha.ne'] at hlog
  have hab : a - b = (s - r) * q := by
    dsimp only [a, b]
    ring
  have hlower : (s - r) * q ≤ 1 - b / a := by
    calc
      (s - r) * q ≤ ((s - r) * q) / a := (le_div_iff₀ ha).2 (mul_le_of_le_one_right
        (mul_nonneg (sub_nonneg.mpr hrs.le) hq.le) ha_le)
      _ = 1 - b / a := by rw [← hab, sub_div, div_self ha.ne']
  unfold crossingTime
  rw [← sub_div]
  apply (lt_div_iff₀ hq).2
  change (s - r) * q < -Real.log b - -Real.log a
  linarith only [hlower, hlog]

theorem paired_elapsed_crossing_gap {q : ℝ} (hq : 0 < q) (admitted : (3 / 4 : ℝ) * q < 1)
    (firstHold : ℝ) :
    (1 / 2 : ℝ) <
      (firstHold + crossingTime q (3 / 4)) - (firstHold + crossingTime q (1 / 4)) := by
  have gap := crossing_time_gap hq (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 3 / 4) admitted
  linarith only [gap]

end

end Navier.TwoScaleCrossings
