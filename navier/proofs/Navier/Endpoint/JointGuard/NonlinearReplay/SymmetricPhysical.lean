import Navier.Endpoint.JointGuard.BenchmarkReplay.Physical
import Navier.Endpoint.JointGuard.Isolation
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The physical comparison for flat initial density and λ = 1/20.
The weak balance uses the true spatial moments and flux on the closed horizon. -/

namespace Navier.Endpoint.JointGuard.NonlinearReplay.SymmetricPhysical

open MeasureTheory Set DirectionalBenchmark

noncomputable section

def source (x : ℝ) : ℝ := x * (1 - x) / 2

def flux (x v : ℝ) : ℝ := source x * (1 + v ^ 2 / 20)

structure History where
  deviation : ℝ → ℝ → ℝ
  continuousSpace : ∀ t ∈ Icc 0 1, ContinuousOn (deviation t) (Icc 0 1)
  amplitude : ∀ t ∈ Icc 0 1, ∀ x ∈ Icc 0 1, |deviation t x| ≤ 57 / 100
  initial : ∀ x ∈ Icc 0 1, deviation 0 x = 0
  reflection : ∀ t ∈ Icc 0 1, ∀ x ∈ Icc 0 1, deviation t (1 - x) = -deviation t x
  balance : ∀ (w dw : ℝ → ℝ), (∀ x, HasDerivAt w (dw x) x) →
    ContinuousOn dw (Icc 0 1) →
    ∀ t ∈ Icc 0 1, HasDerivWithinAt (fun s => ∫ x in (0 : ℝ)..1, w x * (1 + deviation s x))
      (∫ x in (0 : ℝ)..1, dw x * flux x (deviation t x)) (Icc 0 1) t

def leading (h : History) (t : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, (1 + x) * (1 + h.deviation t x)) - 37 / 24

def companion (h : History) (t : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, (1 + x + chi x / 16) * (1 + h.deviation t x)) - (37 / 24 + 1 / 100)

def guard (h : History) (t : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then leading h t else companion h t

def rate (h : History) (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, flux x (h.deviation t x)

theorem density_positive (h : History) {t x : ℝ} (time : t ∈ Icc 0 1) (space : x ∈ Icc 0 1) :
    0 < 1 + h.deviation t x := by
  linarith only [(abs_le.mp (h.amplitude t time x space)).1]

/-- Testing the law by the spatial constant preserves the physical inventory. -/
theorem inventory_one (h : History) {t : ℝ} (within : t ∈ Icc 0 1) :
    (∫ x in (0 : ℝ)..1, 1 + h.deviation t x) = 1 := by
  let mass (s : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, 1 + h.deviation s x
  have initial : mass 0 = 1 := by
    calc
      _ = ∫ x in (0 : ℝ)..1, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x space
        rw [uIcc_of_le zero_le_one] at space
        simp [h.initial x space]
      _ = 1 := by norm_num
  have derivative (s : ℝ) (mem : s ∈ Icc 0 1) : HasDerivWithinAt mass 0 (Icc 0 1) s := by
    simpa only [mass, one_mul, zero_mul, intervalIntegral.integral_zero] using
      h.balance (fun _ => 1) (fun _ => 0) (fun x => hasDerivAt_const x 1) continuousOn_const s mem
  change mass t = 1
  rcases within.1.eq_or_lt with timeZero | timePositive
  · rwa [← timeZero]
  · have continuous : ContinuousOn mass (Icc 0 1) := fun s mem => (derivative s mem).continuousWithinAt
    obtain ⟨_, _, equal⟩ := exists_hasDerivAt_eq_slope mass (fun _ => 0) timePositive
      (continuous.mono (Icc_subset_Icc_right within.2)) (fun s mem =>
        (derivative s ⟨mem.1.le, mem.2.le.trans within.2⟩).hasDerivAt
          (Icc_mem_nhds mem.1 (mem.2.trans_le within.2)))
    have scaled := (eq_div_iff (sub_ne_zero.mpr timePositive.ne')).mp equal
    linarith only [scaled, initial]

theorem leading_derivative (h : History) {t : ℝ} (within : t ∈ Icc 0 1) :
    HasDerivWithinAt (leading h) (rate h t) (Icc 0 1) t := by
  have derivative (x : ℝ) : HasDerivAt (fun x => 1 + x) 1 x := (hasDerivAt_id x).const_add 1
  unfold leading rate
  simpa only [one_mul] using (h.balance _ _ derivative continuousOn_const t within).sub_const (37 / 24 : ℝ)

theorem leading_continuous (h : History) : ContinuousOn (leading h) (Icc 0 1) :=
  fun _ mem => (leading_derivative h mem).continuousWithinAt

theorem leading_initial (h : History) : leading h 0 = -(1 / 24) := by
  have agree : (∫ x in (0 : ℝ)..1, (1 + x) * (1 + h.deviation 0 x)) =
      ∫ x in (0 : ℝ)..1, (1 + x) := by
    apply intervalIntegral.integral_congr
    intro x within
    rw [uIcc_of_le zero_le_one] at within
    simp [h.initial x within]
  rw [leading, agree, intervalIntegral.integral_add]
  · norm_num [intervalIntegral.integral_const, integral_id]
  · exact continuous_const.intervalIntegrable ..
  · exact continuous_id.intervalIntegrable ..

private theorem integral_source : (∫ x in (0 : ℝ)..1, source x) = 1 / 12 := by
  have expand (x : ℝ) : source x = (1 / 2) * x - (1 / 2) * x ^ 2 := by unfold source; ring
  simp_rw [expand]
  rw [intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_const_mul (1 / 2 : ℝ) (fun x => x)]
    norm_num [intervalIntegral.integral_const_mul, integral_id, integral_pow]
  · exact Continuous.intervalIntegrable (by fun_prop) ..
  · exact Continuous.intervalIntegrable (by fun_prop) ..

theorem rate_bounds (h : History) {t : ℝ} (within : t ∈ Icc 0 1) :
    1 / 12 ≤ rate h t ∧ rate h t ≤ 203249 / 2400000 := by
  have sourceContinuous : Continuous source := by unfold source; fun_prop
  have fluxContinuous : ContinuousOn (fun x => flux x (h.deviation t x)) (Icc 0 1) := by
    unfold flux
    exact sourceContinuous.continuousOn.mul (continuousOn_const.add (((h.continuousSpace t within).pow 2).div_const _))
  have sourceInt := sourceContinuous.intervalIntegrable (μ := volume) 0 1
  have fluxInt := fluxContinuous.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have upperInt : IntervalIntegrable (fun x => (203249 / 200000 : ℝ) * source x) volume 0 1 :=
    (continuous_const.mul sourceContinuous).intervalIntegrable ..
  have qNonneg (x : ℝ) (mem : x ∈ Icc 0 1) : 0 ≤ source x := by
    unfold source
    exact div_nonneg (mul_nonneg mem.1 (sub_nonneg.mpr mem.2)) (by norm_num)
  constructor
  · rw [← integral_source, rate]
    apply intervalIntegral.integral_mono_on zero_le_one sourceInt fluxInt
    intro x mem
    unfold flux
    exact le_mul_of_one_le_right (qNonneg x mem) (by linarith only [sq_nonneg (h.deviation t x)])
  · have bound := intervalIntegral.integral_mono_on zero_le_one fluxInt upperInt (fun x mem => by
      have sq : h.deviation t x ^ 2 ≤ (57 / 100 : ℝ) ^ 2 := by
        rw [← sq_abs (h.deviation t x)]
        exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr (h.amplitude t within x mem)
      unfold flux
      rw [mul_comm (203249 / 200000 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (qNonneg x mem)
      linarith only [sq])
    rw [intervalIntegral.integral_const_mul, integral_source] at bound
    exact bound.trans (by norm_num)

theorem leading_bounds (h : History) {t : ℝ} (within : t ∈ Icc 0 1) :
    physicalGuardOne 0 0 t ≤ leading h t ∧
      leading h t ≤ physicalGuardOne 0 0 t + (1083 / 800000) * t := by
  rw [physical_guard_one]
  rcases within.1.eq_or_lt with same | positive
  · subst t
    rw [leading_initial]
    norm_num
  · have cont : ContinuousOn (leading h) (Icc 0 t) :=
      (leading_continuous h).mono (Icc_subset_Icc_right within.2)
    have derivative (s : ℝ) (mem : s ∈ Ioo 0 t) : HasDerivAt (leading h) (rate h s) s :=
      (leading_derivative h ⟨mem.1.le, mem.2.le.trans within.2⟩).hasDerivAt
        (Icc_mem_nhds mem.1 (mem.2.trans_le within.2))
    obtain ⟨s, mem, equal⟩ := exists_hasDerivAt_eq_slope (leading h) (rate h) positive cont derivative
    rw [leading_initial, sub_zero] at equal
    have scaled := (eq_div_iff positive.ne').mp equal
    obtain ⟨lower, upper⟩ := rate_bounds h ⟨mem.1.le, mem.2.le.trans within.2⟩
    exact ⟨by linarith only [scaled, mul_le_mul_of_nonneg_right lower positive.le],
      by linarith only [scaled, mul_le_mul_of_nonneg_right upper positive.le]⟩

private theorem integral_chi_zero : (∫ x in (0 : ℝ)..1, chi x) = 0 := by
  have fact := DirectionalBenchmark.Replay.integral_gap_weight 0 1
  have scale (x : ℝ) : -chi x / 16 = (-(1 / 16) : ℝ) * chi x := by ring
  simp_rw [scale, intervalIntegral.integral_const_mul] at fact
  norm_num at fact
  linarith only [fact]

theorem exact_gap (h : History) {t : ℝ} (within : t ∈ Icc 0 1) :
    leading h t - companion h t = 1 / 100 := by
  let oddPart (x : ℝ) := chi x * h.deviation t x
  have reflected : (∫ x in (0 : ℝ)..1, oddPart (1 - x)) = -(∫ x in (0 : ℝ)..1, oddPart x) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x mem
    rw [uIcc_of_le zero_le_one] at mem
    simp only [oddPart, h.reflection t within x mem]
    unfold chi
    ring
  rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero] at reflected
  have zero : (∫ x in (0 : ℝ)..1, oddPart x) = 0 := by linarith only [reflected]
  have chiCont : Continuous chi := by unfold chi; fun_prop
  have oddInt : IntervalIntegrable oddPart volume 0 1 :=
    (chiCont.continuousOn.mul (h.continuousSpace t within)).intervalIntegrable_of_Icc zero_le_one
  have combined : (∫ x in (0 : ℝ)..1, chi x * (1 + h.deviation t x)) = 0 := by
    simp_rw [mul_add, mul_one]
    rw [intervalIntegral.integral_add (chiCont.intervalIntegrable ..) oddInt, integral_chi_zero, zero, add_zero]
  have split (x : ℝ) :
      (1 + x + chi x / 16) * (1 + h.deviation t x) =
        (1 + x) * (1 + h.deviation t x) + (1 / 16) * (chi x * (1 + h.deviation t x)) := by ring
  have densityCont : ContinuousOn (fun x => 1 + h.deviation t x) (Icc 0 1) :=
    continuousOn_const.add (h.continuousSpace t within)
  rw [leading, companion]
  simp_rw [split]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, combined]
  · ring
  · exact ((show Continuous (fun x : ℝ => 1 + x) by fun_prop).continuousOn.mul densityCont).intervalIntegrable_of_Icc zero_le_one
  · exact (continuousOn_const.mul (chiCont.continuousOn.mul densityCont)).intervalIntegrable_of_Icc zero_le_one

theorem before_bracket (h : History) {t : ℝ} (within : t ∈ Icc 0 (3 / 8)) (i : Fin 2) :
    guard h t i < 0 := by
  have mem : t ∈ Icc 0 1 := ⟨within.1, within.2.trans (by norm_num)⟩
  have leadingUpper := (leading_bounds h mem).2
  rw [physical_guard_one] at leadingUpper
  have leadNegative : leading h t < 0 := by linarith only [leadingUpper, within.2]
  have gap := exact_gap h mem
  by_cases same : i = 0
  · simpa [guard, same] using leadNegative
  · simp only [guard, if_neg same]
    linarith only [gap, leadNegative]

theorem after_bracket (h : History) : 0 ≤ guard h (5 / 8) 0 := by
  have lower := (leading_bounds h (t := 5 / 8) (by norm_num)).1
  rw [physical_guard_one] at lower
  change 0 ≤ leading h (5 / 8)
  linarith only [lower]

end

end Navier.Endpoint.JointGuard.NonlinearReplay.SymmetricPhysical
