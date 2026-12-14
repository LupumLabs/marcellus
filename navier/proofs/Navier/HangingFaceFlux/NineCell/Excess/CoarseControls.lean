import Navier.HangingFaceFlux.NineCell.Excess.Coarse

/-! Exact controls for detector conditioning and the coarse threshold. -/

namespace Navier.HangingFaceFlux.NineCell.Excess

open Module

/-- Two unweighted lines span the plane for every positive opening parameter, while a unit
error can have arbitrarily small total detected energy. -/
theorem spanning_lines_do_not_bound_excess (C : ℝ) :
    ∃ V W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)), V ⊔ W = ⊤ ∧
      ∃ x, ‖x‖ = 1 ∧ C * (‖V.starProjection x‖ ^ 2 + ‖W.starProjection x‖ ^ 2) < ‖x‖ ^ 2 := by
  let basis := EuclideanSpace.basisFun (Fin 2) ℝ
  let a := basis 0
  let b := basis 1
  let δ : ℝ := 1 / (1 + |C|)
  have hden : 0 < 1 + |C| := by positivity
  have hδ : 0 < δ := div_pos zero_lt_one hden
  have hδ_le : δ ≤ 1 := (div_le_iff₀ hden).mpr (by linarith [abs_nonneg C])
  let V := ℝ ∙ a
  let W := ℝ ∙ (a + δ • b)
  have ha : a ∈ V ⊔ W := Submodule.mem_sup_left (Submodule.mem_span_singleton_self a)
  have htilt : a + δ • b ∈ V ⊔ W :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self (a + δ • b))
  have hb : b ∈ V ⊔ W := by
    have hs := (V ⊔ W).smul_mem δ⁻¹ ((V ⊔ W).sub_mem htilt ha)
    simpa [inv_smul_smul₀ hδ.ne'] using hs
  have hspan : V ⊔ W = ⊤ := by
    refine top_unique fun x _ => ?_
    rw [← basis.sum_repr x]
    refine Submodule.sum_mem _ fun i _ => (V ⊔ W).smul_mem _ ?_
    fin_cases i
    · exact ha
    · exact hb
  have horth : inner ℝ a b = 0 := basis.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  have hnorm_a : ‖a‖ = 1 := basis.orthonormal.norm_eq_one 0
  have hnorm_b : ‖b‖ = 1 := basis.orthonormal.norm_eq_one 1
  have hzero : V.starProjection b = 0 := by
    change (ℝ ∙ a).starProjection b = 0
    rw [Submodule.starProjection_singleton, horth, zero_div, zero_smul]
  have htilt_inner : inner ℝ (a + δ • b) b = δ := by
    rw [inner_add_left, horth, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hnorm_b, one_pow, mul_one]
  have htilt_norm : ‖a + δ • b‖ ^ 2 = 1 + δ ^ 2 := by
    have h : inner ℝ a (δ • b) = 0 := by rw [real_inner_smul_right, horth, mul_zero]
    calc
      ‖a + δ • b‖ ^ 2 = ‖a‖ ^ 2 + ‖δ • b‖ ^ 2 := by
        simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
      _ = _ := by rw [norm_smul, hnorm_a, hnorm_b, Real.norm_eq_abs, mul_one, sq_abs, one_pow]
  have hdet : ‖W.starProjection b‖ ^ 2 = δ ^ 2 / (1 + δ ^ 2) := by
    change ‖(ℝ ∙ (a + δ • b)).starProjection b‖ ^ 2 = _
    rw [Submodule.starProjection_singleton, htilt_inner, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, htilt_norm]
    change (δ / (1 + δ ^ 2)) ^ 2 * (1 + δ ^ 2) = δ ^ 2 / (1 + δ ^ 2)
    field_simp
  have hsmall : |C| * δ < 1 := by
    dsimp [δ]
    rw [mul_one_div, div_lt_iff₀ hden, one_mul]
    linarith
  have hdet_le : δ ^ 2 / (1 + δ ^ 2) ≤ δ := by
    refine (div_le_iff₀ (by positivity)).mpr ?_
    nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hδ_le), pow_nonneg hδ.le 3]
  refine ⟨V, W, hspan, b, hnorm_b, ?_⟩
  rw [hzero, hdet, norm_zero, zero_pow (by decide), zero_add, hnorm_b, one_pow]
  exact ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
    (mul_le_mul_of_nonneg_left hdet_le (abs_nonneg C))).trans_lt hsmall

/-- Exact threshold modes need no coarse dimension. -/
theorem identity_detector_at_threshold :
    ∃ W : Submodule ℝ ℝ, finrank ℝ W ≤ 0 ∧
      ∀ x : ℝ, ‖x‖ ^ 2 ≤ detectorForm LinearMap.id x + ‖W.starProjection x‖ ^ 2 := by
  have hs : (LinearMap.id : ℝ →ₗ[ℝ] ℝ).IsSymmetric := fun _ _ => rfl
  have hp : ∀ x : ℝ, 0 ≤ detectorForm LinearMap.id x := fun x => by
    rw [detectorForm_id_apply]
    exact sq_nonneg _
  have hc := (exists_coarse_projection_iff hs hp (θ := 1) le_rfl 0).mpr
    (RepairContract.FiniteComparison.ModeCount.modeCount_eq_zero_of_le
      (QB := detectorForm LinearMap.id) (QR := detectorForm LinearMap.id) (by simp)).le
  simp only [one_mul] at hc
  exact hc

/-- A single unweighted projection cannot raise a null detector above threshold one. -/
theorem zero_detector_above_one {θ : ℝ} (hθ : 1 < θ) (W : Submodule ℝ ℝ) :
    ‖W.starProjection (1 : ℝ)‖ ^ 2 < θ * ‖(1 : ℝ)‖ ^ 2 := by
  simp only [norm_one, one_pow, mul_one]
  have h := pow_le_pow_left₀ (norm_nonneg _) (W.norm_starProjection_apply_le 1) 2
  exact (by simpa using h : ‖W.starProjection (1 : ℝ)‖ ^ 2 ≤ 1).trans_lt hθ

end Navier.HangingFaceFlux.NineCell.Excess
