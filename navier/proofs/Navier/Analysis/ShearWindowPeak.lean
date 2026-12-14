import Navier.Analysis.ShearTaylorBound

/-!
# The unique reoptimized time in the certified Fourier window

The closed outer endpoints need only a value estimate. The stationary
point is interior to the smaller interval of controlled curvature.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set Filter Topology
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

open scoped ContDiff

variable {T t ε : ℝ}

private theorem value_close (checks : ValidMargins) (ht : t ∈ Icc (0.598:ℝ) 0.7)
    (he : |ε| ≤ 1 / 10^19) : |normalized (t,ε) - G t| ≤ 0.000000002 := by
  obtain ⟨z,hz⟩ := realizes ht (ε := 0) (checks (by norm_num))
  obtain ⟨w,hw⟩ := realizes ht (checks ⟨abs_nonneg _, he.trans (by norm_num)⟩)
  let a := detectorCLM ht
  let y := (pullPair ht ht w).1
  have same : a y = a w.1 := by
    unfold a y pullPair
    rw [detectorCLM_apply, detectorCLM_apply, coeff_dilate, dilateTime_start]
  have diff : |a y - a z.1| ≤ 35000000 * |ε| := by
    rw [← map_sub, ← Real.norm_eq_abs]
    refine (detector_bound _).trans ((norm_fst_le (pullPair ht ht w - z)).trans ?_)
    simpa using sensitivity hz hw (by norm_num) (he.trans (by norm_num))
  have bound (x : Trajectory t × Trajectory t) (h : (system ht).InRealBall x) :
      |a x.1| ≤ 250 := (detector_bound x.1).trans ((system ht).norm_le_real (bounds ht) h).1
  have sum := (abs_add_le _ _).trans (add_le_add (bound w hw.mem) (bound z hz.mem))
  rw [same] at diff
  rw [← normalized_zero, hw.value, hz.value, sq_sub_sq, abs_mul]
  have h := mul_le_mul sum diff (abs_nonneg _) (by norm_num)
  linarith only [h,he]

private theorem outside (checks : ValidMargins) (peak : LinearPeak T)
    (he : |ε| ≤ 1 / 10^19) (ht : t ∈ Icc (0.598:ℝ) 0.7)
    (hout : t ∉ Icc (0.62329:ℝ) 0.67330) :
    normalized (t,ε) < normalized (T,ε) := by
  have hT : T ∈ Icc (0.598:ℝ) 0.7 := ⟨by linarith [peak.time.1],by linarith [peak.time.2]⟩
  have dist : 0.02 ≤ |t-T| := by
    rw [mem_Icc,not_and_or] at hout
    rcases hout with h|h
    · linarith only [h,peak.time.1,neg_le_abs (t-T)]
    · linarith only [h,peak.time.2,le_abs_self (t-T)]
  have gap := peak.gap t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have cost := mul_le_mul quarter_lt_gap.le (pow_le_pow_left₀ (by norm_num) dist 2)
    (by norm_num) (by positivity)
  linarith only [gap,cost,(abs_le.mp (value_close checks hT he)).1,
    (abs_le.mp (value_close checks ht he)).2]

structure WindowPeak (T ε p : ℝ) : Prop where
  inside : p ∈ Ioo (0.62329:ℝ) 0.67330
  stationary : deriv (fun s => normalized (s,ε)) p = 0
  strict : ∀ t ∈ Icc (0.598:ℝ) 0.7, t ≠ p → normalized (t,ε) < normalized (p,ε)
  distance : |p-T| ≤ 4 * 10^27 * ε^2

theorem window_peak (checks : ValidMargins) (peak : LinearPeak T) (he : |ε| ≤ 1 / 10^19) :
    ∃ p, WindowPeak T ε p := by
  let F := fun s => normalized (s,ε)
  have ha : T ∈ Icc (0.62329:ℝ) 0.67330 :=
    ⟨by linarith [peak.time.1],by linarith [peak.time.2]⟩
  have inner : Icc (0.62329:ℝ) 0.67330 ⊆ Ioo 0.598 0.7 :=
    fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩
  have ha' := small_change checks (inner ha) he 1 (by decide)
  rw [iteratedDeriv_one,iteratedDeriv_one,peak.stationary,sub_zero] at ha'
  have slope : |deriv F T| ≤ 3 * 10^28 * ε^2 := by norm_num at ha' ⊢; exact ha'
  have sm : ContinuousOn (deriv F) (Icc 0.62329 0.67330) := by
    intro s hs
    exact ((time_smooth checks (he.trans_lt (by norm_num)) (inner hs)).derivWithin
      (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  have c := curvature checks he
  have left := (c.drop _ (left_mem_Icc.mpr (by norm_num)) _ ha (by linarith [peak.time.1])).1
  have right := (c.drop _ ha _ (right_mem_Icc.mpr (by norm_num)) (by linarith [peak.time.2])).1
  have e2 : ε^2 ≤ (1 / 10^19:ℝ)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) he 2
  obtain ⟨p,hp,zero⟩ := intermediate_value_Ioo' (by norm_num : (0.62329:ℝ) ≤ 0.67330) sm
    (show 0 ∈ Ioo (deriv F 0.67330) (deriv F 0.62329) by
      unfold F at *
      constructor <;> linarith only [left,right,e2,(abs_le.mp slope).1,(abs_le.mp slope).2,
        peak.time.1,peak.time.2])
  have pin := Ioo_subset_Icc_self hp
  have loss (s) (hs : s ∈ Icc 0.62329 0.67330) :
      8*(s-p)^2 ≤ 2*(F p-F s) := by
    unfold F at zero ⊢
    simpa only [zero,zero_mul,add_zero] using (c.support pin hs).1
  refine ⟨p,hp,zero,?_,?_⟩
  · intro s hs ne
    by_cases hi : s ∈ Icc 0.62329 0.67330
    · change F s < F p
      linarith only [loss s hi,sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    exact (outside checks peak he hs hi).trans_le
      (show F T ≤ F p by linarith only [loss T ha,sq_nonneg (T-p)])
  · unfold F at zero slope
    rw [abs_le]
    rcases lt_trichotomy p T with lt|rfl|gt
    · constructor <;> linarith only [zero,(c.drop _ pin _ ha lt).1,lt,
        (abs_le.mp slope).1,sq_nonneg ε]
    · simp [show 0 ≤ 4 * 10^27 * ε^2 by positivity]
    · constructor <;> linarith only [zero,(c.drop _ ha _ pin gt).1,gt,
        (abs_le.mp slope).2,sq_nonneg ε]

end
end Navier.Shear.Nonlinear.Fourier


/-- info: 'Navier.Shear.Nonlinear.Fourier.window_peak' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.window_peak
