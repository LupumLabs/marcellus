import Max.Hypotheses.PolyMax.Energy.Newton.Mass

/-! # The smooth Newton sources form an approximate identity

Outside each ball, the source at scale ε is bounded by a constant times
ε² times the source at scale one. Inside the ball, use continuity only
at the evaluation point and the exact source mass.
-/

namespace Max.Hypotheses.PolyMax.Energy.Newton

open MeasureTheory Filter Topology Laplacian
open scoped Real

set_option autoImplicit false
noncomputable section

variable {f : Space → ℝ} {x y : Space} {ε r : ℝ}

private theorem tail (hr : 0 < r) (h : r ≤ dist y x) (hε : 0 < ε) :
    source x ε y ≤ ((1 + r⁻¹)^5 * ε^2) * source x 1 y := by
  rw [dist_eq_norm] at h
  have b : Real.sqrt (‖y-x‖^2 + (1:ℝ)^2) ≤
      (1+r⁻¹) * Real.sqrt (‖y-x‖^2 + ε^2) := by
    have u : 1 ≤ r⁻¹ * ‖y-x‖ := by rwa [inv_mul_eq_div, le_div_iff₀ hr, one_mul]
    calc
      _ ≤ ‖y-x‖ + 1 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg (y-x)]⟩
      _ ≤ (1+r⁻¹) * ‖y-x‖ := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left ((Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε)))) (by positivity)
  have c := pow_le_pow_left₀ (by positivity) b 5
  rw [mul_pow] at c
  unfold source
  field_simp at c ⊢
  simpa only [mul_comm, mul_left_comm, mul_assoc] using c

private theorem estimate (ct : ContinuousAt f x)
    (int : ∀ ε : ℝ, 0 < ε → Integrable (fun y => f y * source x ε y)) {η : ℝ}
    (hη : 0 < η) : ∃ C : ℝ, ∀ ε : ℝ, 0 < ε →
      dist (∫ y, f y * source x ε y) (4 * π * f x) ≤ η * (4*π) + C * ε^2 := by
  obtain ⟨r,hr,small⟩ := Metric.continuousAt_iff.mp ct η hη
  let G (y) := ‖f y - f x‖ * source x 1 y
  have ig : Integrable G := by
    have h := ((int _ one_pos).sub ((source_mass x one_pos).1.const_mul (f x))).norm
    simpa only [Pi.sub_apply, ← sub_mul, norm_mul,
      Real.norm_of_nonneg (source_nonneg x 1 _)] using! h
  refine ⟨(1+r⁻¹)^5 * ∫ y, G y, fun ε hε => ?_⟩
  obtain ⟨iε, mass⟩ := source_mass x hε
  have eq : 4 * π * f x = ∫ y, f x * source x ε y := by
    rw [integral_const_mul, mass, mul_comm]
  let c := (1+r⁻¹)^5 * ε^2
  have upper : η * (4*π) + ((1+r⁻¹)^5 * ∫ y, G y) * ε^2 =
      ∫ y, η * source x ε y + c * G y := by
    rw [integral_add (iε.const_mul η) (ig.const_mul c), integral_const_mul, mass,
      integral_const_mul]
    unfold c
    ring
  rw [dist_eq_norm, eq, ← integral_sub (int _ hε) (iε.const_mul (f x)), upper]
  apply norm_integral_le_of_norm_le ((iε.const_mul η).add (ig.const_mul c))
  filter_upwards with y
  rw [← sub_mul, norm_mul, Real.norm_of_nonneg (source_nonneg x ε y)]
  have hp := source_nonneg x ε y
  change _ ≤ η * source x ε y + c * G y
  by_cases hy : dist y x < r
  · have lt := small hy
    rw [dist_eq_norm] at lt
    refine (mul_le_mul_of_nonneg_right lt.le hp).trans (le_add_of_nonneg_right ?_)
    have := source_nonneg x 1 y
    unfold c G
    positivity
  refine (mul_le_mul_of_nonneg_left (tail hr (le_of_not_gt hy) hε) (norm_nonneg _)).trans ?_
  rw [mul_left_comm ‖f y - f x‖]
  exact le_add_of_nonneg_left (mul_nonneg hη.le hp)

theorem source_limit (ct : ContinuousAt f x)
    (int : ∀ ε : ℝ, 0 < ε → Integrable (fun y => f y * source x ε y)) :
    Tendsto (fun ε => ∫ y, f y * source x ε y) (𝓝[>] (0 : ℝ)) (𝓝 (4 * π * f x)) := by
  refine Metric.tendsto_nhds.mpr fun d hd => ?_
  let η := d / (4 * π + 1)
  have hη : 0 < η := by unfold η; positivity
  have lt : η * (4*π) < d := by
    have h : η * (4*π + 1) = d := div_mul_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨C, bound⟩ := estimate ct int hη
  have t : Tendsto (fun ε : ℝ => η * (4*π) + C * ε^2) (𝓝[>] 0) (𝓝 (η * (4*π))) := by
    have c : Continuous (fun ε : ℝ => η * (4*π) + C * ε^2) := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [t.eventually (gt_mem_nhds lt), self_mem_nhdsWithin] with ε h hε
  exact (bound ε hε).trans_lt h

theorem laplacian_limit_of_bound (ct : ContinuousAt f x) (loc : LocallyIntegrable f)
    {C : ℝ} (b : ∀ᶠ y in cocompact Space, ‖f y‖ ≤ C) :
    Tendsto (fun ε => ∫ y, f y * (Δ (kernel x ε)) y) (𝓝[>] (0:ℝ)) (𝓝 (-4 * π * f x)) := by
  have t := (source_limit ct (fun _ hε => integrable_source_of_bound loc b x hε)).neg
  rw [neg_mul, neg_mul]
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp_rw [laplacian_eq x hε, mul_neg, integral_neg]

theorem laplacian_limit (ct : ContinuousAt f x) (loc : LocallyIntegrable f)
    (lim : Tendsto f (cocompact Space) (𝓝 0)) :
    Tendsto (fun ε => ∫ y, f y * (Δ (kernel x ε)) y) (𝓝[>] (0:ℝ)) (𝓝 (-4 * π * f x)) :=
  laplacian_limit_of_bound ct loc (bounded_tail lim)

end
end Max.Hypotheses.PolyMax.Energy.Newton
