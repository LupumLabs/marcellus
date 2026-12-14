import Navier.Semantics.DriftDepthMonotoneNative

/-! The exact integrated physical base stress on a from-rest affine window. -/

namespace Navier.Semantics.DriftAffineFlux

open Set MeasureTheory

set_option autoImplicit false

noncomputable section

/-- Uniform along-wind physical traction on the original window. -/
def affineStress (T first last t : ℝ) : ℝ :=
  (1 - t / T) * first + (t / T) * last

/-- Integrated stress per density over the full window. -/
theorem affine_impulse_end {T ρ first last : ℝ} (duration : 0 < T) (density : 0 < ρ) :
    (∫ t in 0..T, affineStress T first last t / ρ) = T * (first + last) / (2 * ρ) := by
  have expand (t : ℝ) : affineStress T first last t / ρ =
      first / ρ + ((last - first) / (T * ρ)) * t := by
    unfold affineStress
    field_simp [duration.ne', density.ne']
    ring
  have finite : IntervalIntegrable (fun t : ℝ => t) volume 0 T :=
    continuous_id.intervalIntegrable _ _
  simp_rw [expand]
  rw [intervalIntegral.integral_add intervalIntegrable_const (finite.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), smul_eq_mul]
  field_simp [duration.ne', density.ne']
  ring

/-- Every prefix impulse is nonnegative and bounded by a checked
upper of the full affine window integral. -/
theorem affine_impulse_bounded {T ρ first last Qhi : ℝ}
    (duration : 0 < T) (density : 0 < ρ) (first_nonneg : 0 ≤ first) (last_nonneg : 0 ≤ last)
    (checked : T * (first + last) / (2 * ρ) ≤ Qhi) :
    ∀ t ∈ Icc 0 T, 0 ≤ (∫ s in 0..t, affineStress T first last s / ρ) ∧
      (∫ s in 0..t, affineStress T first last s / ρ) ≤ Qhi := by
  have nonneg (s : ℝ) (hs : s ∈ Icc 0 T) : 0 ≤ affineStress T first last s / ρ := by
    have unit := (div_le_one duration).2 hs.2
    unfold affineStress
    exact div_nonneg
      (add_nonneg (mul_nonneg (sub_nonneg.mpr unit) first_nonneg)
        (mul_nonneg (div_nonneg hs.1 duration.le) last_nonneg)) density.le
  have continuous : Continuous (fun s => affineStress T first last s / ρ) := by
    unfold affineStress
    fun_prop
  have end_upper : (∫ s in 0..T, affineStress T first last s / ρ) ≤ Qhi :=
    (affine_impulse_end duration density).trans_le checked
  intro t ht
  refine ⟨intervalIntegral.integral_nonneg ht.1 (fun s hs => nonneg s ⟨hs.1, hs.2.trans ht.2⟩), ?_⟩
  have ae_nonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] (fun s => affineStress T first last s / ρ) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs => nonneg s ⟨hs.1.le, hs.2⟩
  exact (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ae_nonneg
    (continuous.intervalIntegrable _ _)).trans end_upper

end

end Navier.Semantics.DriftAffineFlux

/-- info: 'Navier.Semantics.DriftAffineFlux.affine_impulse_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAffineFlux.affine_impulse_end

/-- info: 'Navier.Semantics.DriftAffineFlux.affine_impulse_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAffineFlux.affine_impulse_bounded
