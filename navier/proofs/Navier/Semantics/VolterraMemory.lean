import Navier.Semantics.VolterraContinuity

/-! Retained emission history across adjacent causal time windows. -/

namespace Navier.Semantics.VolterraComparison

open Filter Set MeasureTheory
open scoped NNReal Topology

noncomputable section

def memory (kernel rate : ℝ → ℝ) (elapsed time : ℝ) : ℝ :=
  ∫ u in 0..elapsed, kernel (elapsed + time - u) * rate u

theorem shifted_kernel_integrable {kernel : ℝ → ℝ} {T t : ℝ}
    (integrable : IntervalIntegrable kernel volume 0 T) (time : t ∈ Icc 0 T) :
    IntervalIntegrable (fun u => kernel (t - u)) volume 0 t := by
  have local_integrable := integrable.mono_set
    ((uIcc_subset_Icc ⟨le_rfl, time.1.trans time.2⟩ time).trans Icc_subset_uIcc)
  simpa only [sub_self, sub_zero] using (local_integrable.comp_sub_left t).symm

/-- Splitting elapsed emissions retains their original lag. -/
theorem causal_integral_split {kernel rate : ℝ → ℝ} {T t : ℝ}
    (elapsed : 0 ≤ T) (time : 0 ≤ t)
    (integrable : IntervalIntegrable kernel volume 0 (T + t)) (continuous : Continuous rate) :
    (∫ u in 0..(T + t), kernel (T + t - u) * rate u) = memory kernel rate T t +
      ∫ u in 0..t, kernel (t - u) * rate (T + u) := by
  have whole := (shifted_kernel_integrable integrable ⟨by positivity, le_rfl⟩).mul_continuousOn
    continuous.continuousOn
  have first := whole.mono_set (by
    rw [uIcc_of_le elapsed, uIcc_of_le (add_nonneg elapsed time)]
    exact Icc_subset_Icc le_rfl (le_add_of_nonneg_right time))
  have last := whole.mono_set (by
    rw [uIcc_of_le (le_add_of_nonneg_right time), uIcc_of_le (add_nonneg elapsed time)]
    exact Icc_subset_Icc elapsed le_rfl)
  have shifted : (∫ u in T..(T + t), kernel (T + t - u) * rate u) =
      ∫ u in 0..t, kernel (t - u) * rate (T + u) := by
    have eq := intervalIntegral.integral_comp_add_left
      (a := 0) (b := t) (fun u => kernel (T + t - u) * rate u) T
    simpa only [add_zero, show ∀ u, T + t - (T + u) = t - u by intro u; ring] using eq.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals first last, shifted]
  rfl

theorem memory_continuous {kernel rate : ℝ → ℝ} {T S Q : ℝ}
    (elapsed : 0 ≤ T) (duration : 0 ≤ S) (cap : 0 ≤ Q)
    (integrable : IntervalIntegrable kernel volume 0 (T + S))
    (continuous : Continuous rate) (bounded : ∀ u, |rate u| ≤ Q) :
    ContinuousOn (memory kernel rate T) (Icc 0 S) := by
  have local_integrable : IntervalIntegrable kernel volume 0 S := integrable.mono_set (by
    rw [uIcc_of_le duration, uIcc_of_le (add_nonneg elapsed duration)]
    exact Icc_subset_Icc le_rfl (le_add_of_nonneg_left elapsed))
  have full : ContinuousOn (fun t => ∫ u in 0..(T + t), kernel (T + t - u) * rate u) (Icc 0 S) :=
    (causal_integral_continuous (add_nonneg elapsed duration) cap integrable continuous bounded).comp
    (continuous_const.add continuous_id).continuousOn (by
      intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have shifted := causal_integral_continuous duration cap local_integrable
    (continuous.comp (continuous_const.add continuous_id)) (fun u => bounded (T + u))
  apply (full.sub shifted).congr
  intro t ht
  have subinterval : IntervalIntegrable kernel volume 0 (T + t) := integrable.mono_set (by
    rw [uIcc_of_le (add_nonneg elapsed ht.1), uIcc_of_le (add_nonneg elapsed duration)]
    exact Icc_subset_Icc le_rfl (by linarith [ht.2]))
  have split := causal_integral_split elapsed ht.1 subinterval continuous
  dsimp only [Function.comp_def, Pi.add_apply, id_eq]
  linarith

theorem memory_nonnegative {kernel rate : ℝ → ℝ} {T S t : ℝ}
    (elapsed : 0 ≤ T) (time : t ∈ Icc 0 S)
    (kernel_nonnegative : ∀ u ∈ Icc 0 (T + S), 0 ≤ kernel u)
    (rate_nonnegative : ∀ u ∈ Icc 0 T, 0 ≤ rate u) : 0 ≤ memory kernel rate T t := by
  apply intervalIntegral.integral_nonneg elapsed
  intro u hu
  exact mul_nonneg (kernel_nonnegative (T + t - u) ⟨by linarith [hu.2, time.1],
    by linarith [hu.1, time.2]⟩) (rate_nonnegative u hu)

private theorem memory_kernel_integrable {kernel : ℝ → ℝ} {T S t : ℝ}
    (elapsed : 0 ≤ T) (time : t ∈ Icc 0 S)
    (integrable : IntervalIntegrable kernel volume 0 (T + S)) :
    IntervalIntegrable (fun u => kernel (T + t - u)) volume 0 T := by
  apply (shifted_kernel_integrable integrable ⟨by linarith [time.1], by linarith [time.2]⟩).mono_set
  rw [uIcc_of_le elapsed, uIcc_of_le (add_nonneg elapsed time.1)]
  exact Icc_subset_Icc le_rfl (le_add_of_nonneg_right time.1)

private theorem memory_kernel_mass {kernel : ℝ → ℝ} {T S t : ℝ}
    (elapsed : 0 ≤ T) (time : t ∈ Icc 0 S)
    (integrable : IntervalIntegrable kernel volume 0 (T + S)) :
    (∫ u in 0..T, |kernel (T + t - u)|) ≤ ∫ u in 0..(T + S), |kernel u| := by
  rw [intervalIntegral.integral_comp_sub_left (f := fun u => |kernel u|), sub_zero,
    show T + t - T = t by ring]
  exact intervalIntegral.integral_mono_interval time.1 (le_add_of_nonneg_left elapsed)
    (by linarith [time.2]) (Eventually.of_forall (fun _ => abs_nonneg _)) integrable.abs

/-- A restart carries the earlier rate and kernel discrepancies into its background budget. -/
theorem memory_difference {a b q r : ℝ → ℝ} {T S t : ℝ}
    (elapsed : 0 ≤ T) (time : t ∈ Icc 0 S)
    (ha : IntervalIntegrable a volume 0 (T + S)) (hb : IntervalIntegrable b volume 0 (T + S))
    (hq : Continuous q) (hr : Continuous r) (E Q : ℝ≥0)
    (difference : ∀ u ∈ Icc 0 T, |q u - r u| ≤ E)
    (bounded : ∀ u ∈ Icc 0 T, |r u| ≤ Q) :
    |memory a q T t - memory b r T t| ≤
      (∫ u in 0..(T + S), |a u|) * E + (∫ u in 0..(T + S), |a u - b u|) * Q := by
  have ka := memory_kernel_integrable elapsed time ha
  have kb := memory_kernel_integrable elapsed time hb
  have qa := ka.mul_continuousOn hq.continuousOn
  have rb := kb.mul_continuousOn hr.continuousOn
  have bound := intervalIntegral.norm_integral_le_of_norm_le elapsed
    (f := fun u => a (T + t - u) * q u - b (T + t - u) * r u)
    (g := fun u => |a (T + t - u)| * E + |a (T + t - u) - b (T + t - u)| * Q) ?_
    ((ka.abs.mul_const (E : ℝ)).add ((ka.sub kb).abs.mul_const (Q : ℝ)))
  · rw [memory, memory, ← intervalIntegral.integral_sub qa rb]
    apply bound.trans
    rw [intervalIntegral.integral_add (ka.abs.mul_const (E : ℝ)) ((ka.sub kb).abs.mul_const (Q : ℝ)),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (memory_kernel_mass elapsed time ha) E.coe_nonneg)
      (mul_le_mul_of_nonneg_right (memory_kernel_mass elapsed time (ha.sub hb)) Q.coe_nonneg)
  · apply Eventually.of_forall
    intro u hu
    have member : u ∈ Icc 0 T := ⟨hu.1.le, hu.2⟩
    rw [Real.norm_eq_abs, show a (T + t - u) * q u - b (T + t - u) * r u =
      a (T + t - u) * (q u - r u) + (a (T + t - u) - b (T + t - u)) * r u by ring]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (difference u member) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (bounded u member) (abs_nonneg _)))

end
end Navier.Semantics.VolterraComparison

/-- info: 'Navier.Semantics.VolterraComparison.memory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraComparison.memory

/-- info: 'Navier.Semantics.VolterraComparison.shifted_kernel_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraComparison.shifted_kernel_integrable

/-- info: 'Navier.Semantics.VolterraComparison.causal_integral_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraComparison.causal_integral_split

/-- info: 'Navier.Semantics.VolterraComparison.memory_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraComparison.memory_continuous

/-- info: 'Navier.Semantics.VolterraComparison.memory_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraComparison.memory_nonnegative

/-- info: 'Navier.Semantics.VolterraComparison.memory_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraComparison.memory_difference
