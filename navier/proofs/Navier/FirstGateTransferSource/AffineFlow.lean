import Navier.FirstGateTransferSource.AffinePhi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The exact real scalar flow in one cell and hold, and directional first contact. -/

namespace Navier.FirstGateTransferSource

open Set

noncomputable section

/-- A scalar velocity `intercept + slope * x` in one affine mode. -/
structure AffineFlow where
  intercept : ℝ
  slope : ℝ

namespace AffineFlow

def rate (flow : AffineFlow) (x : ℝ) : ℝ := flow.intercept + flow.slope * x

def ofEndpoints (lo hi lowerRate upperRate : ℝ) : AffineFlow :=
  let slope := (upperRate - lowerRate) / (hi - lo)
  ⟨lowerRate - slope * lo, slope⟩

theorem rate_ofEndpoints (lo hi lowerRate upperRate x : ℝ) :
    (ofEndpoints lo hi lowerRate upperRate).rate x =
      lowerRate + (upperRate - lowerRate) / (hi - lo) * (x - lo) := by
  simp only [ofEndpoints, rate]
  ring

@[simp] theorem rate_ofEndpoints_left (lo hi lowerRate upperRate : ℝ) :
    (ofEndpoints lo hi lowerRate upperRate).rate lo = lowerRate := by
  simp [rate_ofEndpoints]

theorem rate_ofEndpoints_right {lo hi : ℝ} (width : lo < hi) (lowerRate upperRate : ℝ) :
    (ofEndpoints lo hi lowerRate upperRate).rate hi = upperRate := by
  rw [rate_ofEndpoints, div_mul_cancel₀ _ (sub_ne_zero.mpr width.ne')]
  ring

theorem slope_ofEndpoints_eq_zero_iff {lo hi : ℝ} (width : lo < hi) (lowerRate upperRate : ℝ) :
    (ofEndpoints lo hi lowerRate upperRate).slope = 0 ↔ upperRate = lowerRate := by
  simp [ofEndpoints, div_eq_zero_iff, sub_ne_zero.mpr width.ne', sub_eq_zero]

def evolve (flow : AffineFlow) (start time : ℝ) : ℝ :=
  if flow.slope = 0 then start + flow.rate start * time
  else start + flow.rate start * ((Real.exp (flow.slope * time) - 1) / flow.slope)

@[simp] theorem evolve_zero (flow : AffineFlow) (start : ℝ) : flow.evolve start 0 = start := by
  by_cases constant : flow.slope = 0 <;> simp [evolve, constant]

theorem evolve_of_zero_slope {flow : AffineFlow} (constant : flow.slope = 0) (start time : ℝ) :
    flow.evolve start time = start + flow.rate start * time := by
  simp [evolve, constant]

/-- This form is the exact-real value evaluated by the native interval routine. -/
theorem evolve_eq_phi (flow : AffineFlow) (start time : ℝ) :
    flow.evolve start time = start + flow.rate start * time * affinePhi (flow.slope * time) := by
  by_cases constant : flow.slope = 0
  · simp [evolve, constant]
  by_cases zero : time = 0
  · simp [zero]
  rw [evolve, if_neg constant, affinePhi, if_neg (mul_ne_zero constant zero)]
  field_simp [constant, zero]

theorem rate_evolve (flow : AffineFlow) (start time : ℝ) :
    flow.rate (flow.evolve start time) = flow.rate start * Real.exp (flow.slope * time) := by
  by_cases constant : flow.slope = 0
  · simp [rate, evolve, constant]
  rw [evolve, if_neg constant]
  simp only [rate]
  field_simp [constant]
  ring

private theorem hasDerivAt_exp_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (a * s)) (Real.exp (a * t) * a) t := by
  simpa using ((hasDerivAt_id t).const_mul a).exp

theorem hasDerivAt_evolve (flow : AffineFlow) (start time : ℝ) :
    HasDerivAt (flow.evolve start) (flow.rate start * Real.exp (flow.slope * time)) time := by
  by_cases constant : flow.slope = 0
  · rw [show flow.evolve start = (fun t => start + flow.rate start * t) from
      funext (evolve_of_zero_slope constant start), constant, zero_mul, Real.exp_zero, mul_one]
    exact (hasDerivAt_const_mul (flow.rate start)).const_add start
  rw [show flow.evolve start = (fun t =>
    start + flow.rate start * ((Real.exp (flow.slope * t) - 1) / flow.slope)) from
    funext fun t => by simp [evolve, constant]]
  have displacement := ((hasDerivAt_exp_mul flow.slope time).sub_const 1).div_const flow.slope
  rw [mul_div_cancel_right₀ _ constant] at displacement
  exact (displacement.const_mul (flow.rate start)).const_add start

theorem hasDerivAt_evolve_rate (flow : AffineFlow) (start time : ℝ) :
    HasDerivAt (flow.evolve start) (flow.rate (flow.evolve start time)) time := by
  rw [rate_evolve]
  exact flow.hasDerivAt_evolve start time

theorem continuous_evolve (flow : AffineFlow) (start : ℝ) : Continuous (flow.evolve start) :=
  continuous_iff_continuousAt.mpr fun t => (flow.hasDerivAt_evolve start t).continuousAt

/-- The integrating factor makes the difference of two solutions constant on the panel. -/
theorem eq_evolve_of_derivative_on (flow : AffineFlow) {path : ℝ → ℝ} {stop : ℝ}
    (nonneg : 0 ≤ stop) (continuous : ContinuousOn path (Icc 0 stop))
    (ode : ∀ t ∈ Ioo 0 stop, HasDerivAt path (flow.rate (path t)) t) :
    EqOn path (flow.evolve (path 0)) (Icc 0 stop) := by
  let weighted := fun t => Real.exp (-flow.slope * t) * (path t - flow.evolve (path 0) t)
  have weighted_cont : ContinuousOn weighted (Icc 0 stop) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuous.sub (flow.continuous_evolve (path 0)).continuousOn)
  have weighted_derivative (t : ℝ) (inside : t ∈ interior (Icc 0 stop)) :
      HasDerivWithinAt weighted (0 : ℝ) (interior (Icc 0 stop)) t := by
    have interior_time : t ∈ Ioo (0 : ℝ) stop := by simpa only [interior_Icc] using inside
    have derivative := (hasDerivAt_exp_mul (-flow.slope) t).mul
      ((ode t interior_time).sub (flow.hasDerivAt_evolve_rate (path 0) t))
    apply derivative.hasDerivWithinAt.congr_deriv
    simp only [rate, Pi.sub_apply]
    ring
  have increasing := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) stop)
    weighted_cont weighted_derivative (fun _ _ => le_rfl)
  have decreasing := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) stop)
    weighted_cont weighted_derivative (fun _ _ => le_rfl)
  intro t ht
  have initial : (0 : ℝ) ∈ Icc 0 stop := ⟨le_rfl, nonneg⟩
  have weighted_zero : weighted 0 = 0 := by simp [weighted]
  have eq := le_antisymm (decreasing initial ht ht.1) (increasing initial ht ht.1)
  rw [weighted_zero] at eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (Real.exp_pos _).ne')

/-- Positive orientation points toward the upper face, and negative orientation toward the lower. -/
def directed (positive : Bool) (x : ℝ) : ℝ := if positive then x else -x

theorem directed_eq_zero_iff (positive : Bool) (x : ℝ) : directed positive x = 0 ↔ x = 0 := by
  cases positive <;> simp [directed]

theorem directed_mul (positive : Bool) (a b : ℝ) :
    directed positive (a * b) = directed positive a * b := by
  cases positive <;> simp [directed]

theorem directed_rate_evolve (flow : AffineFlow) (start t : ℝ) (positive : Bool) :
    directed positive (flow.rate (flow.evolve start t)) =
      directed positive (flow.rate start) * Real.exp (flow.slope * t) := by
  rw [rate_evolve, directed_mul]

def error (flow : AffineFlow) (start target : ℝ) (positive : Bool) (t : ℝ) : ℝ :=
  directed positive (flow.evolve start t - target)

@[simp] theorem error_zero (flow : AffineFlow) (start target : ℝ) (positive : Bool) :
    flow.error start target positive 0 = directed positive (start - target) := by
  simp [error]

theorem error_eq_zero_iff (flow : AffineFlow) (start target : ℝ) (positive : Bool) (t : ℝ) :
    flow.error start target positive t = 0 ↔ flow.evolve start t = target := by
  rw [error, directed_eq_zero_iff, sub_eq_zero]

theorem hasDerivAt_error (flow : AffineFlow) (start target : ℝ) (positive : Bool) (t : ℝ) :
    HasDerivAt (flow.error start target positive)
      (directed positive (flow.rate start) * Real.exp (flow.slope * t)) t := by
  cases positive
  · rw [show flow.error start target false = (fun s => target - flow.evolve start s) from
      funext fun s => by simp [error, directed]]
    simpa only [directed, Bool.false_eq_true, if_false, neg_mul] using
      (flow.hasDerivAt_evolve start t).const_sub target
  · rw [show flow.error start target true = (fun s => flow.evolve start s - target) from rfl]
    simpa [directed] using (flow.hasDerivAt_evolve start t).sub_const target

theorem continuous_error (flow : AffineFlow) (start target : ℝ) (positive : Bool) :
    Continuous (flow.error start target positive) :=
  continuous_iff_continuousAt.mpr fun t => (flow.hasDerivAt_error start target positive t).continuousAt

theorem strictMono_error_of_rate_pos {flow : AffineFlow} {start target : ℝ} {positive : Bool}
    (rate_pos : 0 < directed positive (flow.rate start)) : StrictMono (flow.error start target positive) :=
  strictMono_of_hasDerivAt_pos (flow.hasDerivAt_error start target positive)
    fun t => mul_pos rate_pos (Real.exp_pos (flow.slope * t))

theorem antitone_error_of_rate_nonpos {flow : AffineFlow} {start target : ℝ} {positive : Bool}
    (rate_nonpos : directed positive (flow.rate start) ≤ 0) : Antitone (flow.error start target positive) :=
  antitone_of_hasDerivAt_nonpos (flow.hasDerivAt_error start target positive)
    fun t => mul_nonpos_of_nonpos_of_nonneg rate_nonpos (Real.exp_pos (flow.slope * t)).le

theorem error_neg_of_rate_nonpos {flow : AffineFlow} {start target t : ℝ} {positive : Bool}
    (incoming : flow.error start target positive 0 < 0)
    (rate_nonpos : directed positive (flow.rate start) ≤ 0) (nonneg : 0 ≤ t) :
    flow.error start target positive t < 0 :=
  ((antitone_error_of_rate_nonpos rate_nonpos) nonneg).trans_lt incoming

/-- A boundary at the entrance is a candidate when its directed velocity is nonnegative. -/
structure FirstContact (flow : AffineFlow) (start target : ℝ) (positive : Bool) (t : ℝ) : Prop where
  time_nonneg : 0 ≤ t
  at_target : flow.error start target positive t = 0
  enters_at_zero : t = 0 → 0 ≤ directed positive (flow.rate start)
  before_target : ∀ s ∈ Ico 0 t, flow.error start target positive s < 0

variable {flow : AffineFlow} {start target t : ℝ} {positive : Bool}

theorem firstContact_unique {s : ℝ} (first : flow.FirstContact start target positive t)
    (second : flow.FirstContact start target positive s) : t = s := by
  rcases lt_trichotomy t s with earlier | same | later
  · exact ((second.before_target t ⟨first.time_nonneg, earlier⟩).ne first.at_target).elim
  · exact same
  · exact ((first.before_target s ⟨second.time_nonneg, later⟩).ne second.at_target).elim

theorem FirstContact.time_pos_of_strict_entry (contact : flow.FirstContact start target positive t)
    (incoming : flow.error start target positive 0 < 0) : 0 < t := by
  refine lt_of_le_of_ne contact.time_nonneg ?_
  intro zero
  exact incoming.ne (zero ▸ contact.at_target)

theorem FirstContact.rate_pos (contact : flow.FirstContact start target positive t) (later : 0 < t) :
    0 < directed positive (flow.rate start) := by
  by_contra! nonpos
  exact (error_neg_of_rate_nonpos (contact.before_target 0 ⟨le_rfl, later⟩) nonpos
    contact.time_nonneg).ne contact.at_target

theorem FirstContact.target_rate_pos (contact : flow.FirstContact start target positive t) (later : 0 < t) :
    0 < directed positive (flow.rate target) := by
  rw [← (flow.error_eq_zero_iff start target positive t).mp contact.at_target, directed_rate_evolve]
  exact mul_pos (contact.rate_pos later) (Real.exp_pos _)

theorem firstContact_of_error_nonneg {cap : ℝ} (nonneg : 0 ≤ cap)
    (incoming : flow.error start target positive 0 < 0)
    (reached : 0 ≤ flow.error start target positive cap) :
    ∃ t ∈ Icc 0 cap, flow.FirstContact start target positive t := by
  have rate_pos : 0 < directed positive (flow.rate start) := by
    by_contra! rate_nonpos
    exact (error_neg_of_rate_nonpos incoming rate_nonpos nonneg).not_ge reached
  obtain ⟨t, inCap, atTarget⟩ := intermediate_value_Icc nonneg
    (flow.continuous_error start target positive).continuousOn ⟨incoming.le, reached⟩
  refine ⟨t, inCap, ⟨inCap.1, atTarget, fun _ => rate_pos.le, ?_⟩⟩
  intro s before
  rw [← atTarget]
  exact (strictMono_error_of_rate_pos rate_pos) before.2

theorem error_neg_of_target_rate_nonpos (incoming : flow.error start target positive 0 < 0)
    (rate_nonpos : directed positive (flow.rate target) ≤ 0) (nonneg : 0 ≤ t) :
    flow.error start target positive t < 0 := by
  by_contra! reached
  obtain ⟨root, _, contact⟩ := firstContact_of_error_nonneg nonneg incoming reached
  exact (contact.target_rate_pos (contact.time_pos_of_strict_entry incoming)).not_ge rate_nonpos

theorem firstContact_at_target_iff (atEntrance : start = target) :
    flow.FirstContact start target positive t ↔ t = 0 ∧ 0 ≤ directed positive (flow.rate start) := by
  have error_at_zero : flow.error start target positive 0 = 0 := by
    simp [error_zero, atEntrance, (directed_eq_zero_iff positive _).mpr rfl]
  constructor
  · intro contact
    have zero : t = 0 := by
      by_contra differs
      have later := lt_of_le_of_ne contact.time_nonneg (Ne.symm differs)
      exact (contact.before_target 0 ⟨le_rfl, later⟩).ne error_at_zero
    exact ⟨zero, contact.enters_at_zero zero⟩
  · rintro ⟨rfl, allowed⟩
    exact ⟨le_rfl, error_at_zero, fun _ => allowed, fun _ before => (before.2.not_ge before.1).elim⟩

theorem error_of_zero_slope (constant : flow.slope = 0) :
    flow.error start target positive t =
      flow.error start target positive 0 + directed positive (flow.rate start) * t := by
  cases positive <;> simp [error, directed, evolve_of_zero_slope constant] <;> ring

theorem firstContact_of_zero_slope_iff (constant : flow.slope = 0)
    (incoming : flow.error start target positive 0 < 0)
    (rate_pos : 0 < directed positive (flow.rate start)) :
    flow.FirstContact start target positive t ↔
      t = -flow.error start target positive 0 / directed positive (flow.rate start) := by
  constructor
  · intro contact
    apply (eq_div_iff rate_pos.ne').2
    have atTarget := contact.at_target
    rw [error_of_zero_slope constant] at atTarget
    rw [mul_comm]
    exact eq_neg_of_add_eq_zero_right atTarget
  · intro time
    have nonneg : 0 ≤ t := time ▸ (div_nonneg (neg_nonneg.mpr incoming.le) rate_pos.le)
    have atTarget : flow.error start target positive t = 0 := by
      rw [error_of_zero_slope constant, time, mul_div_cancel₀ _ rate_pos.ne']
      exact add_neg_cancel _
    refine ⟨nonneg, atTarget, fun _ => rate_pos.le, ?_⟩
    intro s before
    rw [← atTarget]
    exact (strictMono_error_of_rate_pos rate_pos) before.2

end AffineFlow

end

end Navier.FirstGateTransferSource
