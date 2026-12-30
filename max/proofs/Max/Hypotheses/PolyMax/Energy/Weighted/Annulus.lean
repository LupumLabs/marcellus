import Max.Hypotheses.PolyMax.Energy.Flux.Convergence

/-! # Vanishing of first derivative terms on rescaled annuli

The gradient of a rescaled test costs one power of the radius. A
coefficient of smaller order than inverse distance squared makes the
resulting annular integral vanish, at either end of the scale range.
-/

namespace Max.Hypotheses.PolyMax.Energy.Flux

open Filter Topology MeasureTheory Index

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {ψ u : Space → ℝ}

private theorem first_limit {l : Filter ℝ} [l.IsCountablyGenerated] {L : Filter Space}
    {c : Space} (smooth : ContDiff ℝ 2 ψ) (compact : HasCompactSupport ψ)
    (one : ∀ᶠ x in 𝓝 (0 : Space), ψ x = 1)
    (meas : Measurable u) (lim : Tendsto (fun x => dist x c ^ 2 * u x) L (𝓝 0))
    (positive : ∀ᶠ r in l, 0 < r)
    (reach : ∀ K : Set Space, IsCompact K → 0 ∉ K →
      ∀ S ∈ L, ∀ᶠ r in l, ∀ y ∈ K, c + r • y ∈ S) (v : Space) :
    Tendsto (fun r => ∫ x, u x * directional (bump ψ c r) v x) l (𝓝 0) ∧
    ∀ᶠ r in l, Integrable (fun x => u x * directional (bump ψ c r) v x) := by
  let K := tsupport (directional ψ v)
  have ck : IsCompact K := compact.fderiv_apply ℝ v
  have nz : 0 ∉ K := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    have eq : ψ =ᶠ[𝓝 0] fun _ => (1:ℝ) := one
    filter_upwards [eq.eventuallyEq_nhds] with y hy
    simp [directional, hy.fderiv_eq]
  have cl : Continuous (directional ψ v) :=
    (smooth.continuous_fderiv (by norm_num)).clm_apply continuous_const
  let g (y : Space) := (‖y‖ ^ 2)⁻¹ * directional ψ v y
  have ig : Integrable g := by
    have ic := Ratio.integrable_test_mul (f := fun y : Space => (‖y‖ ^ 2)⁻¹) ck cl
      (fun y hy => (continuousAt_id.norm.pow 2).inv₀
        (pow_ne_zero _ (norm_ne_zero_iff.mpr (by rintro rfl; exact nz hy))))
    simpa only [g, mul_comm] using ic
  have zero (y) (hy : y ∉ K) : g y = 0 :=
    mul_eq_zero_of_right _ (notMem_tsupport_iff_eventuallyEq.mp hy).eq_of_nhds
  let A (x : Space) := dist x c ^ 2 * u x
  have mA : Measurable A := (show Measurable (fun x : Space => dist x c ^ 2) by fun_prop).mul meas
  obtain ⟨conv, int⟩ := annular_limit mA lim ig zero (reach K ck nz)
  rw [zero_mul] at conv
  have eq (r : ℝ) (hr : 0 < r) :
      (fun y => r^3 * (u (c + r • y) * directional (bump ψ c r) v (c + r • y))) =
        fun y => A (c + r • y) * g y := by
    funext y
    unfold directional bump
    rw [fderiv_comp_sub (f := fun z : Space => ψ (r⁻¹ • z)), fderiv_comp_smul,
      add_sub_cancel_left, inv_smul_smul₀ hr.ne', smul_apply, smul_eq_mul]
    by_cases hy : y = 0
    · have z : directional ψ v 0 = 0 := (notMem_tsupport_iff_eventuallyEq.mp nz).eq_of_nhds
      simp [hy, ← show directional ψ v 0 = fderiv ℝ ψ 0 v from rfl, z, zero _ nz]
    dsimp only [A, g, directional]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    have := norm_ne_zero_iff.mpr hy
    field_simp
  constructor
  · apply conv.congr'
    filter_upwards [positive] with r hr
    rw [integral_rescale (fun x => u x * directional (bump ψ c r) v x) c hr, eq r hr]
  · filter_upwards [positive, int] with r hr hi
    apply integrable_of_rescale c hr
    rwa [eq r hr]

theorem first_cutoff_limit (smooth : ContDiff ℝ 2 ψ) (compact : HasCompactSupport ψ)
    (one : ∀ᶠ x in 𝓝 (0 : Space), ψ x = 1) (meas : Measurable u)
    (pole : ∀ i, Tendsto (fun x => dist x (p i) ^ 2 * u x) (𝓝[≠] (p i)) (𝓝 0))
    (decay : Tendsto (fun x => dist x 0 ^ 2 * u x) (cocompact Space) (𝓝 0)) (v : Space) :
    Tendsto (fun t => ∫ x, u x * directional (cutoff ψ p t) v x) (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ t in 𝓝[>] 0, Integrable (fun x => u x * directional (cutoff ψ p t) v x) := by
  obtain ⟨outer, outInt⟩ := first_limit smooth compact one meas decay
    (eventually_gt_atTop 0) (fun _ => far) v
  have inner (i : Fin n) := first_limit smooth compact one meas (pole i)
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin) (fun _ => near) v
  have lim := (outer.comp tendsto_inv_nhdsGT_zero).sub
    (tendsto_finsetSum Finset.univ (fun i _ => (inner i).1))
  simp only [Finset.sum_const_zero, sub_zero] at lim
  have good := (tendsto_inv_nhdsGT_zero.eventually outInt).and
    (eventually_all.mpr (fun i => (inner i).2))
  have sub (t : ℝ) (x : Space) :
      u x * directional (cutoff ψ p t) v x =
        u x * directional (bump ψ 0 t⁻¹) v x -
          ∑ i, u x * directional (bump ψ (p i) t) v x := by
    have d (i : Fin n) := (bump_smooth smooth (p i) t).differentiable (by norm_num) x
    unfold cutoff directional
    rw [fderiv_fun_sub ((bump_smooth smooth 0 t⁻¹).differentiable (by norm_num) x)
      (DifferentiableAt.fun_sum fun i _ => d i), fderiv_fun_sum (fun i _ => d i),
      sub_apply, sum_apply, mul_sub, Finset.mul_sum]
  constructor
  · apply lim.congr'
    filter_upwards [good] with t h
    simp_rw [sub]
    rw [integral_sub h.1 (integrable_finsetSum _ (fun i _ => h.2 i)),
      integral_finsetSum _ (fun i _ => h.2 i)]
    rfl
  · filter_upwards [good] with t h
    simp_rw [sub]
    exact h.1.sub (integrable_finsetSum _ (fun i _ => h.2 i))

end
end Max.Hypotheses.PolyMax.Energy.Flux
