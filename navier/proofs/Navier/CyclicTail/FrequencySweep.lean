import Navier.CyclicTail.FrequencyFloor

/-! A finite frequency sweep with a quadratic mesh charge. Only minimum moduli
are needed at the sample points. The high-frequency tail supplies the range. -/

namespace Navier.CyclicTail.Lattice.Relaxation

open Navier.Analysis ContinuousLinearMap
open scoped InnerProductSpace

set_option autoImplicit false

private theorem quadratic (a ω : ℝ) (z : Quadratures) :
    ‖frequencyOperator a 0 ω z‖ ^ 2 =
      ‖frequencyOperator a 0 0 z‖ ^ 2 + ω ^ 2 * ‖z‖ ^ 2 +
        2 * ω * (⟪atAmplitude a z.snd, z.fst⟫_ℝ - ⟪atAmplitude a z.fst, z.snd⟫_ℝ) := by
  simp only [WithLp.prod_norm_sq_eq_of_L2, frequencyOperator_apply, WithLp.toLp_fst,
    WithLp.toLp_snd, zero_smul, add_zero, sub_zero, norm_add_sq_real, norm_sub_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Squared norms have exactly the same curvature for every generator.
The maximal interpolation loss is one quarter of the squared spacing. -/
theorem frequency_cell {a l r ω γ : ℝ} (hl : l ≤ ω) (hr : ω ≤ r)
    (test : ∀ u ∈ ({l, r} : Set ℝ), ∀ z : Quadratures,
      (γ ^ 2 + (r - l) ^ 2 / 4) * ‖z‖ ^ 2 ≤ ‖frequencyOperator a 0 u z‖ ^ 2)
    (z : Quadratures) : γ * ‖z‖ ≤ ‖frequencyOperator a 0 ω z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow]
  have lo := test l (by simp) z
  have hi := test r (by simp) z
  rcases (hl.trans hr).eq_or_lt with eq | lt
  · rw [← le_antisymm hl (hr.trans_eq eq.symm)]
    simpa [eq] using lo
  have loss := mul_nonneg (sq_nonneg (2 * ω - l - r)) (sq_nonneg ‖z‖)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  rw [quadratic a l] at lo
  rw [quadratic a r] at hi
  rw [quadratic a ω]
  linarith only [mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hl), mul_nonneg (sub_nonneg.mpr lt.le) loss]

private theorem reflect_floor {a ω γ : ℝ}
    (h : ∀ z, γ * ‖z‖ ≤ ‖frequencyOperator a 0 |ω| z‖) (z : Quadratures) :
    γ * ‖z‖ ≤ ‖frequencyOperator a 0 ω z‖ := by
  rcases le_total 0 ω with hp | hn
  · rw [abs_of_nonneg hp] at h
    exact h z
  have t := h (WithLp.toLp 2 (z.fst, -z.snd))
  rw [abs_of_nonpos hn] at t
  have e : ‖WithLp.toLp 2 (z.fst, -z.snd)‖ = ‖z‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp [WithLp.prod_norm_sq_eq_of_L2]
  rw [e] at t
  refine t.trans_eq ?_
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [quadratic a (-ω), quadratic a ω, e]
  simp [frequencyOperator_apply, WithLp.prod_norm_sq_eq_of_L2]
  ring

/-- The cells may overlap and have different widths. Reflection supplies negative
frequencies. No assumption of surjectivity at any sampled frequency is needed. -/
theorem frequency_sweep {a Ω γ : ℝ} (hΩ : 0 ≤ Ω) (hg : 0 < γ)
    (far : γ + 4 / 3 * |a| ≤ Real.sqrt (1 + Ω ^ 2))
    (cells : Finset (ℝ × ℝ))
    (cover : ∀ t ∈ Set.Icc 0 Ω, ∃ p ∈ cells, p.1 ≤ t ∧ t ≤ p.2)
    (test : ∀ p ∈ cells, ∀ u ∈ ({p.1, p.2} : Set ℝ), ∀ z : Quadratures,
      (γ ^ 2 + (p.2 - p.1) ^ 2 / 4) * ‖z‖ ^ 2 ≤ ‖frequencyOperator a 0 u z‖ ^ 2)
    (ω : ℝ) :
    ∃ H : Quadratures ≃L[ℝ] Quadratures, H.toContinuousLinearMap = frequencyOperator a 0 ω ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ γ⁻¹ := by
  have tail (u : ℝ) (hu : Ω ≤ |u|) : γ + 4 / 3 * |a| ≤ Real.sqrt (1 + u ^ 2) := by
    apply far.trans
    apply Real.sqrt_le_sqrt
    have h := pow_le_pow_left₀ hΩ hu 2
    rw [sq_abs] at h
    exact add_le_add le_rfl h
  have lower (u : ℝ) (_ : u ∈ Set.univ) (z : Quadratures) :
      γ * ‖z‖ ≤ ‖frequencyOperator a 0 u z‖ := by
    rcases le_total |u| Ω with hu | hu
    · obtain ⟨p, hp, l, r⟩ := cover _ ⟨abs_nonneg u, hu⟩
      exact reflect_floor (fun w => frequency_cell l r (test p hp) w) z
    have gap := tail u hu
    obtain ⟨H, he, b⟩ := frequency_far (a := a) (ω := u) (by linarith only [gap, hg])
    have k := (H.symm.toContinuousLinearMap.le_opNorm (H z)).trans
      (mul_le_mul_of_nonneg_right b (norm_nonneg _))
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
      le_inv_mul_iff₀ (by linarith only [gap, hg])] at k
    rw [← he]
    exact (mul_le_mul_of_nonneg_right (by linarith only [gap]) (norm_nonneg z)).trans k
  obtain ⟨H, he, _⟩ := frequency_far (a := a) (ω := Ω) (by linarith only [far, hg])
  have unit : IsUnit (frequencyOperator a 0 Ω) := by
    rw [← he, isUnit_iff_bijective]
    exact H.bijective
  have cont : Continuous (frequencyOperator a 0) := by
    have affine : frequencyOperator a 0 = fun u : ℝ =>
        frequencyOperator a 0 0 + u • (frequencyOperator a 0 1 - frequencyOperator a 0 0) := by
      funext u
      apply ContinuousLinearMap.ext
      intro z
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ Lattice Lattice).injective
      apply Prod.ext <;> simp [frequencyOperator_apply]
      module
    rw [affine]
    fun_prop
  exact inverse_on_path isPreconnected_univ cont.continuousOn hg lower
    (Set.mem_univ Ω) (Set.mem_univ ω) unit

end Navier.CyclicTail.Lattice.Relaxation

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.frequency_cell' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.frequency_cell

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.frequency_sweep' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.frequency_sweep
