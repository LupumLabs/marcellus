import Max.Hypotheses.PolyMax.Energy.Ratio

/-! # Distributional subharmonicity of the square root of the field magnitude

The fourth root of ‖F‖² + δ is smooth off the sites. As a function of
√‖F‖ it is convex and nondecreasing. The chain rule gives a lower bound
for the regularized Laplacian and Fatou's lemma passes it to the limit.
-/

namespace Max.Hypotheses.PolyMax.Energy.RootTest

open Electrostatics Filter Topology MeasureTheory Laplacian Ratio
open scoped RealInnerProductSpace Classical ENNReal

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {δ : ℝ}
  {φ : Space → ℝ}

def root (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : ℝ := Real.sqrt ‖field p q x‖

theorem continuous_root (away : ∀ i, x ≠ p i) (q : Fin n → ℝ) : ContinuousAt (root p q) x :=
  (analyticAt_field away q).continuousAt.norm.sqrt

theorem smooth_root (ok : domain p q x) : ContDiffAt ℝ 2 (root p q) x :=
  ((analyticAt_field ok.1 q).contDiffAt.norm ℝ ok.2).sqrt (norm_ne_zero_iff.mpr ok.2)

theorem laplacian_root (ok : domain p q x) :
    (Δ (root p q)) x = root p q x * defect p q x / 4 := by
  unfold root
  rw [laplacian_sqrt_norm ok.1 ok.2, ← gaussian_defect ok.1 ok.2, defect]
  ring

def density (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : ℝ :=
  if domain p q x then (Δ (root p q)) x else 0

theorem density_nonneg (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    0 ≤ density p q x := by
  unfold density
  split_ifs with h
  · exact laplacian_sqrt_norm_nonneg h.1 h.2
  exact le_rfl

private def fourth (δ t : ℝ) : ℝ := Real.sqrt (Real.sqrt (t^4 + δ))

private def coeff (δ t : ℝ) : ℝ := (t / fourth δ t)^3

private theorem fourth_pos (hδ : 0 < δ) (t : ℝ) : 0 < fourth δ t := by
  unfold fourth
  positivity

private theorem fourth_deriv (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (fourth δ) (coeff δ t) t := by
  have h := (((hasDerivAt_pow 4 t).add_const δ).sqrt (by positivity)).sqrt (by positivity)
  convert! h using 1
  norm_num [coeff, fourth]
  rw [div_pow, pow_succ (Real.sqrt _) 2, Real.sq_sqrt (by positivity)]
  ring

private theorem coeff_deriv (hδ : 0 < δ) (t : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ HasDerivAt (coeff δ) c t := by
  have pos := fourth_pos hδ t
  have eq : fourth δ t ^ 4 = t^4 + δ := by
    rw [fourth, show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (show 0 ≤ t^4 + δ by positivity)]
  have d := (hasDerivAt_id' t).fun_div (fourth_deriv hδ _) pos.ne'
  refine ⟨_, ?_, d.pow 3⟩
  norm_num
  apply mul_nonneg (by positivity)
  apply div_nonneg _ (sq_nonneg _)
  rw [sub_nonneg, coeff, div_pow]
  field_simp
  linarith

private def reg (p : Fin n → Space) (q : Fin n → ℝ) (δ : ℝ) : Space → ℝ :=
  fourth δ ∘ root p q

private theorem reg_eq (p : Fin n → Space) (q : Fin n → ℝ) (δ : ℝ) (x : Space) :
    reg p q δ x = Real.sqrt (Real.sqrt (‖field p q x‖^2 + δ)) := by
  simp only [reg, Function.comp_apply, fourth, root, show 4 = 2 * 2 from rfl,
    pow_mul, Real.sq_sqrt (norm_nonneg _)]

private theorem reg_smooth (away : ∀ i, x ≠ p i) (q : Fin n → ℝ) (hδ : 0 < δ) :
    ContDiffAt ℝ 2 (reg p q δ) x := by
  rw [funext (reg_eq p q δ)]
  have h : ContDiffAt ℝ 2 (field p q) x := (analyticAt_field away q).contDiffAt
  exact (((h.norm_sq ℝ).add contDiffAt_const).sqrt (by positivity)).sqrt (by positivity)

private theorem reg_lower (ok : domain p q x) (hδ : 0 < δ) :
    coeff δ (root p q x) * (Δ (root p q)) x ≤ (Δ (reg p q δ)) x := by
  let g := fun y => (-(1/2:ℝ) * root p q y) • level p q y
  have hg : ∀ᶠ y in 𝓝 x, HasGradientAt (root p q) (g y) y := by
    filter_upwards [(domain_open p q).mem_nhds ok] with y hy
    unfold root
    simpa only [g, root, Real.sqrt_eq_rpow] using gradient_norm_rpow hy.1 hy.2 (1/2)
  have dg : DifferentiableAt ℝ g x :=
    (differentiableAt_const _ |>.mul hg.self_of_nhds.differentiableAt).smul
      (diff_level ok.1 ok.2)
  obtain ⟨c, hc, h⟩ := coeff_deriv hδ (root p q x)
  have df := compose_gradient h hg.self_of_nhds
  have da : ∀ᶠ y in 𝓝 x, HasGradientAt (reg p q δ) ((coeff δ ∘ root p q) y • g y) y :=
    hg.mono fun _ h => compose_gradient (fourth_deriv hδ _) h
  rw [laplacian_gradient hg dg, laplacian_gradient da (df.differentiableAt.smul dg),
    trace_smul df dg, Function.comp_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_right (mul_nonneg hc (sq_nonneg _))

private theorem reg_nonneg (away : ∀ i, x ≠ p i) (q : Fin n → ℝ) (hδ : 0 < δ) :
    0 ≤ (Δ (reg p q δ)) x := by
  by_contra! neg
  have c := laplacian_continuousAt (reg_smooth away q hδ)
  have flat : reg p q δ =ᶠ[𝓝 x] fun _ => fourth δ 0 := by
    filter_upwards [c.eventually (gt_mem_nhds neg),
      eventually_all.mpr fun i => eventually_ne_nhds (away i)] with y hy off
    by_cases zero : field p q y = 0
    · simp [reg, root, zero]
    have h : 0 ≤ coeff δ (root p q y) :=
      pow_nonneg (div_nonneg (Real.sqrt_nonneg _) (fourth_pos hδ _).le) _
    exact False.elim (hy.not_ge ((mul_nonneg h (laplacian_sqrt_norm_nonneg off zero)).trans
      (reg_lower ⟨off,zero⟩ hδ)))
  rw [(InnerProductSpace.laplacian_congr_nhds flat).eq_of_nhds,
    InnerProductSpace.laplacian_const, Pi.zero_apply] at neg
  exact lt_irrefl _ neg

private theorem reg_limit (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    Tendsto (fun m => reg p q (approxStep m) x) atTop (𝓝 (root p q x)) := by
  simp_rw [reg_eq]
  have h := ((tendsto_const_nhds (x := ‖field p q x‖^2)).add approxStep_limit).sqrt.sqrt
  rw [add_zero, Real.sqrt_sq (norm_nonneg (field p q x))] at h
  exact h

private theorem reg_integrable (q : Fin n → ℝ) (h : ContDiff ℝ 2 φ)
    (comp : HasCompactSupport φ) (off : ∀ x ∈ tsupport φ, ∀ i, x ≠ p i) (m : ℕ) :
    Integrable (fun x => φ x * (Δ (reg p q (approxStep m))) x) :=
  integrable_test_mul comp h.continuous fun x hx =>
    laplacian_continuousAt (reg_smooth (off x hx) q (approxStep_pos m))

private theorem reg_test_nonneg (q : Fin n → ℝ) (pos : ∀ x, 0 ≤ φ x)
    (off : ∀ x ∈ tsupport φ, ∀ i, x ≠ p i) (m : ℕ) (x : Space) :
    0 ≤ φ x * (Δ (reg p q (approxStep m))) x := by
  by_cases hx : x ∈ tsupport φ
  · exact mul_nonneg (pos x) (reg_nonneg (off x hx) q (approxStep_pos m))
  simp [image_eq_zero_of_notMem_tsupport hx]

private theorem reg_integral (q : Fin n → ℝ) (h : ContDiff ℝ 2 φ)
    (comp : HasCompactSupport φ) (off : ∀ x ∈ tsupport φ, ∀ i, x ≠ p i) :
    Tendsto (fun m => ∫ x, φ x * (Δ (reg p q (approxStep m))) x) atTop
      (𝓝 (∫ x, root p q x * (Δ φ) x)) := by
  have sm {δ} (hδ : 0 < δ) (x) (hx : x ∈ tsupport φ) := reg_smooth (off x hx) q hδ
  have int {δ} (hδ : 0 < δ) : Integrable (fun x => reg p q δ x * (Δ φ) x) :=
    integrable_mul_laplacian h comp fun x hx => (sm hδ x hx).continuousAt
  simp_rw [integral_test h comp (sm (approxStep_pos _))]
  refine tendsto_integral_of_dominated_convergence
    (fun x => ‖reg p q 1 x * (Δ φ) x‖) (fun m => (int (approxStep_pos m)).aestronglyMeasurable)
    (int one_pos).norm ?_ ?_
  · intro m
    filter_upwards with x
    rw [norm_mul, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simp only [reg_eq, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
      (add_le_add_right (div_le_self zero_le_one (by simp)) _))
  filter_upwards with x using (reg_limit p q x).mul tendsto_const_nhds

theorem test_nonneg (q : Fin n → ℝ) (h : ContDiff ℝ 2 φ) (comp : HasCompactSupport φ)
    (pos : ∀ x, 0 ≤ φ x) (off : ∀ x ∈ tsupport φ, ∀ i, x ≠ p i) :
    0 ≤ ∫ x, root p q x * (Δ φ) x :=
  ge_of_tendsto' (reg_integral q h comp off) fun m =>
    integral_nonneg (reg_test_nonneg q pos off m)

theorem lower (q : Fin n → ℝ) (h : ContDiff ℝ 2 φ) (comp : HasCompactSupport φ)
    (pos : ∀ x, 0 ≤ φ x) (off : ∀ x ∈ tsupport φ, ∀ i, x ≠ p i) :
    (∫⁻ x, ENNReal.ofReal (φ x * density p q x)) ≤
      ENNReal.ofReal (∫ x, root p q x * (Δ φ) x) := by
  let f (m : ℕ) (x : Space) := ENNReal.ofReal (φ x * (Δ (reg p q (approxStep m))) x)
  have meas (m) : AEMeasurable (f m) volume :=
    (reg_integrable q h comp off m).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have conv : Tendsto (fun m => ∫⁻ x, f m x) atTop
      (𝓝 (ENNReal.ofReal (∫ x, root p q x * (Δ φ) x))) :=
    (ENNReal.tendsto_ofReal (reg_integral q h comp off)).congr fun m =>
      ofReal_integral_eq_lintegral_ofReal (reg_integrable q h comp off m)
        (Eventually.of_forall (reg_test_nonneg q pos off m))
  refine le_trans (lintegral_mono ?_)
    ((lintegral_liminf_le' (u := atTop) meas).trans_eq conv.liminf_eq)
  intro x
  by_cases hx : domain p q x
  · have nz := (Real.sqrt_pos_of_pos (norm_pos_iff.mpr hx.2)).ne'
    have one : Tendsto (fun m => coeff (approxStep m) (root p q x)) atTop (𝓝 1) := by
      simpa only [div_self (show root p q x ≠ 0 from nz), one_pow] using!
        ((tendsto_const_nhds (x := root p q x)).div (reg_limit p q x) nz).pow 3
    have tend := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := φ x)).mul
      (one.mul (tendsto_const_nhds (x := (Δ (root p q)) x))))
    simp only [density, if_pos hx, one_mul] at tend ⊢
    rw [← tend.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun m => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (reg_lower hx (approxStep_pos m)) (pos x)))
  simp [density, hx]

end
end Max.Hypotheses.PolyMax.Energy.RootTest
