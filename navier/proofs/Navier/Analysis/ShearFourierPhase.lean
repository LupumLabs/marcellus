import Navier.Analysis.ShearFourierPhaseAction
import Navier.Analysis.ShearFourierForms

/-!
# Phase alignment for all weak competitors

A single translation acts on the entire path. The inverse translation
of a fixed spatial test is another fixed test, so no extra time regularity
is required of the competing solution.
-/

namespace Navier.Shear.Nonlinear.Fourier

open scoped InnerProductSpace ComplexConjugate

set_option autoImplicit false
noncomputable section

theorem translate_diffusion (q : Circle) (x y : Form) :
    diffusion (translateForm q x) (translateForm q y) = diffusion x y := by
  rw [← (diffusion_sum _ _).tsum_eq, ← (diffusion_sum x y).tsum_eq]
  exact tsum_congr fun l => by rw [translateForm_apply, translate_linearRate, phase_real_inner]

private theorem translate_drift (q : Circle) (x y : Form) :
    forms.drift (translateForm q x) (translateForm q y) = forms.drift x y := by
  simp only [forms, EnergyForms.drift, LinearMap.add_apply, translate_diffusion,
    translate_transport]

variable {T ε : ℝ}

/-- Translation preserves the weak equations, the energy inequality, and
the closed initial ball for arbitrary three-dimensional competitors. -/
theorem translate_competitor (q : Circle) (v : ℝ → FullEnergy)
    (hv : v ∈ competitors forms T ε) :
    (fun s => translateEnergy q (v s)) ∈ competitors forms T ε := by
  obtain ⟨ball, u, h⟩ := hv
  refine ⟨by rw [translateEnergy_norm]; exact ball, fun s => translateForm q (u s), ?_⟩
  have he (x : Form) : forms.L (translateForm q x) (translateForm q x) = forms.L x x :=
    translate_diffusion q x x
  have hl (x : Form) : forms.lift (translateForm q x) = translateEnergy q (forms.lift x) :=
    translate_lift q x
  refine { weak := ?_, bounded := ?_, traces := ?_, energy := ?_, fixed := ?_, inequality := ?_ }
  · intro x
    have hw := h.weak (translateEnergy q⁻¹ x)
    have ht (s : ℝ) : ⟪x, translateEnergy q (v s)⟫_ℝ = ⟪translateEnergy q⁻¹ x, v s⟫_ℝ := by
      rw [← translateEnergy_inner q (translateEnergy q⁻¹ x), translateEnergy_cancel]
    simp_rw [ht]
    exact hw
  · simpa only [translateEnergy_norm] using h.bounded
  · filter_upwards [h.traces] with s hs
    rw [hl, hs]
  · simp_rw [he]
    exact h.energy
  · intro x
    have hfixed := h.fixed (translateForm q⁻¹ x)
    have hd (s : ℝ) : forms.drift (translateForm q (u s)) x =
        forms.drift (u s) (translateForm q⁻¹ x) := by
      rw [← translate_drift q (u s), translateForm_cancel]
    have hi (s : ℝ) : ⟪forms.lift x, translateEnergy q (v s)⟫_ℝ =
        ⟪forms.lift (translateForm q⁻¹ x), v s⟫_ℝ := by
      rw [← translateEnergy_inner q (forms.lift (translateForm q⁻¹ x)), ← hl,
        translateForm_cancel]
    simp_rw [hd, hi]
    exact hfixed
  · simp_rw [translateEnergy_norm, he]
    exact h.inequality

/-- On a physical field the signed sensor reads the unscaled positive mode. -/
theorem sensor_physical (x : Form) : sensor (lift x) = x.val (0,1,1) 0 := by
  have hm : x.val (0,-1,-1) 0 = star (x.val (0,1,1) 0) := by
    rw [← reflect_apply, form_real, show -((0,1,1) : Wave) = (0,-1,-1) by decide]
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  rw [sensor, lift_apply, lift_apply, PiLp.smul_apply, PiLp.smul_apply, hm, star_smul,
    star_star, star_trivial, Complex.real_smul, Complex.ofReal_inv]
  field_simp
  rw [hs]
  ring

theorem sensor_translate (q : Circle) (x : FullEnergy) :
    sensor (translateEnergy q x) = (q : ℂ) * sensor x := by
  have hp : phase q (0,1,1) = (q : ℂ) := by simp [phase]
  have hm : phase q (0,-1,-1) = star (q : ℂ) := by
    rw [show ((0,-1,-1) : Wave) = -((0,1,1) : Wave) by decide, phase_neg, hp]
  rw [sensor, sensor, translateEnergy_apply, translateEnergy_apply, PiLp.smul_apply,
    PiLp.smul_apply, hp, hm, smul_eq_mul, smul_eq_mul, star_mul', star_star,
    ← mul_add, mul_div_assoc]

theorem choose_phase (a : ℂ) : ∃ q : Circle, ‖a‖ = ((q : ℂ) * a).re := by
  by_cases ha : a = 0
  · exact ⟨1, by simp [ha]⟩
  have h : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hn : ‖conj a / (‖a‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self h]
  refine ⟨⟨_, mem_sphere_zero_iff_norm.mpr hn⟩, ?_⟩
  change ‖a‖ = (conj a / (‖a‖ : ℂ) * a).re
  rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_div, Complex.ofReal_re, sq, mul_div_cancel_right₀ _ h]

/-- The phase-alignment premise of `Selected.modulus`, with the detector
written as the real part of the signed sensor. -/
theorem align (v : ℝ → FullEnergy) (hv : v ∈ competitors forms T ε) :
    ∃ u ∈ competitors forms T ε, ‖sensor (v T)‖ = (sensor (u T)).re := by
  obtain ⟨q, hq⟩ := choose_phase (sensor (v T))
  exact ⟨_, translate_competitor q v hv, by rw [sensor_translate, hq]⟩

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.translate_diffusion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.translate_diffusion

/-- info: 'Navier.Shear.Nonlinear.Fourier.translate_competitor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.translate_competitor

/-- info: 'Navier.Shear.Nonlinear.Fourier.sensor_physical' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.sensor_physical

/-- info: 'Navier.Shear.Nonlinear.Fourier.sensor_translate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.sensor_translate

/-- info: 'Navier.Shear.Nonlinear.Fourier.align' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.align
