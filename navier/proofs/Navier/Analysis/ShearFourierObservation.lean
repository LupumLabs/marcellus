import Navier.Analysis.ShearFourierMaximum

/-!
# Identification at weak endpoints

Reality holds almost everywhere from the form representatives. Weak
continuity recovers it at every time, including the observation itself.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {T ε : ℝ} {v : ℝ → FullEnergy}

/-- Remove the kinetic energy normalization at the positive frequency. -/
def reading (x : FullEnergy) : ℂ := (Real.sqrt 2 : ℂ) * x (0,1,1) 0

theorem real_trace (hT : 0 < T) (hv : v ∈ competitors forms T ε)
    (t : ℝ) (ht : t ∈ Icc 0 T) (l : Wave) : reflect (v t l) = v t (-l) := by
  obtain ⟨_,u,hu⟩ := hv
  have weak (z : Vec) (m : Wave) : ContinuousOn (fun s => ⟪z, v s m⟫_ℝ) (Icc 0 T) := by
    simpa only [lp.inner_single_left] using hu.weak (lp.single 2 m z)
  have eq (z : Vec) : ⟪z, reflect (v t l)⟫_ℝ = ⟪z, v t (-l)⟫_ℝ := by
    rw [← reflect_inner, reflect_twice]
    refine Measure.eqOn_Icc_of_ae_eq volume hT.ne ?_ (weak (reflect z) l) (weak z (-l)) ht
    filter_upwards [hu.traces] with s hs
    have a : reflect (v s l) = v s (-l) := by
      rw [← hs]
      change reflect (lift (u s) l) = lift (u s) (-l)
      rw [lift_apply, lift_apply, map_smul, form_real]
    rw [← a, ← reflect_inner z, reflect_twice]
  have h := eq (reflect (v t l) - v t (-l))
  rw [← sub_eq_zero, ← inner_sub_right, real_inner_self_eq_norm_sq] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

theorem sensor_eq_reading (hT : 0 < T) (hv : v ∈ competitors forms T ε)
    {t : ℝ} (ht : t ∈ Icc 0 T) : sensor (v t) = reading (v t) := by
  have h := real_trace hT hv t ht (0,1,1)
  rw [show -((0,1,1) : Wave) = (0,-1,-1) by decide] at h
  have htwo : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [sensor, reading, ← h, reflect_apply, star_star, div_eq_iff (Complex.ofReal_ne_zero.mpr (by positivity))]
  rw [mul_right_comm, ← sq, htwo, two_mul]

variable {hT : T ∈ Icc (0.598 : ℝ) 0.7} {W : ℝ → FullEnergy}

theorem Maximum.physical (h : Maximum hT ε W) :
    IsGreatest (energies (competitors forms T ε) reading T) (‖reading (W T)‖^2) := by
  have ht : 0 < T := by linarith [hT.1]
  have last := right_mem_Icc.mpr ht.le
  have eq : energies (competitors forms T ε) sensor T = energies (competitors forms T ε) reading T :=
    Set.image_congr fun _ hv => by rw [sensor_eq_reading ht hv last]
  rw [← eq, ← sensor_eq_reading ht h.selected.witness last]
  exact h.attained

theorem Maximum.unique_phase (h : Maximum hT ε W) (hv : v ∈ competitors forms T ε)
    (tie : ‖reading (v T)‖^2 = ‖reading (W T)‖^2) :
    ∃ q : Circle, EqOn (fun s => translateEnergy q (v s)) W (Icc 0 T) := by
  have ht : 0 < T := by linarith [hT.1]
  have last := right_mem_Icc.mpr ht.le
  apply h.rigid v hv
  rwa [sensor_eq_reading ht hv last, sensor_eq_reading ht h.selected.witness last]

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.real_trace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.real_trace

/-- info: 'Navier.Shear.Nonlinear.Fourier.sensor_eq_reading' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.sensor_eq_reading

/-- info: 'Navier.Shear.Nonlinear.Fourier.Maximum.physical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.Maximum.physical

/-- info: 'Navier.Shear.Nonlinear.Fourier.Maximum.unique_phase' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.Maximum.unique_phase
