import Navier.HangingFaceFlux.RepairContract.TargetGap.Witness
import Navier.HangingFaceFlux.RepairContract.TargetGap.WeakGradient
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Failure of frozen discrete/continuous comparison for conforming gradient targets.
The projection constructs a weak Neumann field in the energy closure. Approximating it
by genuine globally C¹ potentials refutes every finite uniform constant. The square
Poincaré inequality realizes the projected field by a scalar in the H¹ graph closure. -/

open MeasureTheory Set InnerProductSpace
open scoped BigOperators

namespace Navier.HangingFaceFlux.RepairContract.TargetGap

open FrozenTrace (gradient)

noncomputable section

private theorem gradient_ae (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u) (c : Child) :
    ((gradientField u hu c) : ℂ → ℂ) =ᵐ[volume.restrict (box c).cell] gradient u :=
  field_ae _ _ _

/-- The range consists of gradients of individual globally C¹ scalar functions,
restricted to the patch with a common potential across all four children. -/
def conformingGradients : Submodule ℝ Field where
  carrier := {g | ∃ (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u), g = gradientField u hu}
  zero_mem' := by
    refine ⟨0, contDiff_const, ?_⟩
    apply PiLp.ext
    intro c
    apply Lp.ext
    filter_upwards [gradient_ae 0 contDiff_const c, Lp.coeFn_zero ℂ 2
      (volume.restrict (box c).cell)] with z hg hz
    simpa [hg, hz, gradient]
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    refine ⟨u+v, hu.add hv, ?_⟩
    apply PiLp.ext
    intro c
    apply Lp.ext
    have he := Lp.coeFn_add (gradientField u hu c) (gradientField v hv c)
    filter_upwards [he, gradient_ae u hu c, gradient_ae v hv c, gradient_ae (u+v) (hu.add hv) c]
      with z h huv hvv hsum
    change ((gradientField u hu c + gradientField v hv c : Lp ℂ 2 _) z) = _
    rw [h, Pi.add_apply, huv, hvv, hsum]
    apply Complex.ext <;> simp [gradient, fderiv_add (hu.differentiable one_ne_zero z)
      (hv.differentiable one_ne_zero z), add_apply]
  smul_mem' := by
    rintro k _ ⟨u, hu, rfl⟩
    have hku : ContDiff ℝ 1 (k • u) := contDiff_const.smul hu
    refine ⟨k • u, hku, ?_⟩
    apply PiLp.ext
    intro c
    apply Lp.ext
    have he := Lp.coeFn_smul k (gradientField u hu c)
    filter_upwards [he, gradient_ae u hu c, gradient_ae (k • u) hku c] with z h huv hsmul
    change ((k • gradientField u hu c : Lp ℂ 2 _) z) = _
    rw [h, Pi.smul_apply, huv, hsmul]
    apply Complex.ext <;> simp [gradient, fderiv_const_smul_field, smul_apply]

theorem gradient_mem (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u) : gradientField u hu ∈ conformingGradients :=
  ⟨u, hu, rfl⟩

/-- The Riesz representative of the inherited boundary work on the energy completion. -/
def neumannField : Field := conformingGradients.topologicalClosure.starProjection (trialField inherited)

theorem neumann_mem : neumannField ∈ conformingGradients.topologicalClosure :=
  Submodule.starProjection_apply_mem _ _

/-- A real scalar L² representative with the projected field as its H¹ gradient. -/
theorem neumann_potential : ∃ v : Scalar, HasH1Gradient v neumannField := by
  have hc : neumannField ∈ closure (conformingGradients : Set Field) := neumann_mem
  obtain ⟨g, hg, hlim⟩ := mem_closure_iff_seq_limit.1 hc
  choose u hu heq using hg
  apply potential_of_limit u hu
  simpa only [← heq] using hlim

theorem neumann_feasible : ContinuousFeasible neumannField := by
  intro u hu
  have hm := conformingGradients.le_topologicalClosure (gradient_mem u hu)
  have h := (Submodule.mem_orthogonal _ _).1
    (conformingGradients.topologicalClosure.sub_starProjection_mem_orthogonal (trialField inherited)) _ hm
  change ⟪gradientField u hu, trialField inherited - neumannField⟫_ℝ = 0 at h
  rw [inner_sub_right, discrete_continuous inherited_discrete u hu] at h
  linarith

theorem closure_orthogonal {q : Field} (hq : q ∈ conformingGradients.topologicalClosure) :
    ⟪q, testField⟫_ℝ = 0 := by
  have hw : testField ∈ conformingGradients.topologicalClosureᗮ := by
    rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    rintro _ ⟨u, hu, rfl⟩
    exact test_orthogonal u hu
  exact Submodule.inner_right_of_mem_orthogonal hq hw

/-- The distance to the actual feasible set, in the physical L² norm. -/
def discreteDistance (q : Field) : ℝ := Metric.infDist q DiscreteFeasible
def continuousDistance (q : Field) : ℝ := Metric.infDist q {t | ContinuousFeasible t}

theorem distance_lower {q : Field} (hq : q ∈ conformingGradients.topologicalClosure) :
    Real.sqrt (7/102528) ≤ discreteDistance q := by
  apply (Metric.le_infDist ⟨_, inherited_discrete⟩).2
  intro t ht
  rw [dist_comm, dist_eq_norm]
  exact (Real.sqrt_le_iff).2 ⟨norm_nonneg _, discrete_lower (closure_orthogonal hq) ht⟩

/-- Attained continuous distance zero and a strict rational squared discrete gap. -/
theorem neumann_target_gap : ContinuousFeasible neumannField ∧ continuousDistance neumannField = 0 ∧
    7/102528 ≤ (discreteDistance neumannField)^2 := by
  refine ⟨neumann_feasible, Metric.infDist_zero_of_mem neumann_feasible, ?_⟩
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (distance_lower neumann_mem) 2
  rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7/102528)] at h

/-- One actual scalar with this distributional gradient realizes the fully frozen
zero-load Neumann equations and zero continuous distance while all RT₁ trials
obey the strict squared-distance bound. -/
theorem frozen_gradient_target_gap : ∃ v : Scalar, HasH1Gradient v neumannField ∧
    WeakGradient v neumannField ∧ ContinuousFeasible neumannField ∧
    continuousDistance neumannField = 0 ∧ 7/102528 ≤ (discreteDistance neumannField)^2 := by
  obtain ⟨v, hv⟩ := neumann_potential
  exact ⟨v, hv, hv.weakGradient, neumann_target_gap⟩

/-- Even globally C¹ gradient targets violate any proposed finite multiplicative bound.
Only the continuous comparison field needs the energy completion. -/
theorem smooth_counterexample (C : ℝ) : ∃ (u : ℂ → ℝ) (hu : ContDiff ℝ 1 u),
    C * continuousDistance (gradientField u hu) < discreteDistance (gradientField u hu) := by
  let δ : ℝ := Real.sqrt (7/102528)
  have hδ : 0 < δ := Real.sqrt_pos.2 (by norm_num)
  let K := max C 0 + 1
  have hK : 0 < K := by dsimp [K]; linarith [le_max_right C 0]
  have hclose : neumannField ∈ closure (conformingGradients : Set Field) := neumann_mem
  obtain ⟨g, hg, hnear⟩ := Metric.mem_closure_iff.1 hclose (δ/K) (div_pos hδ hK)
  obtain ⟨u, hu, rfl⟩ := hg
  refine ⟨u, hu, ?_⟩
  have hdist : continuousDistance (gradientField u hu) ≤ dist neumannField (gradientField u hu) := by
    rw [dist_comm]
    exact Metric.infDist_le_dist_of_mem neumann_feasible
  have hnonneg : 0 ≤ continuousDistance (gradientField u hu) := Metric.infDist_nonneg
  have mulNear := (lt_div_iff₀ hK).1 (hdist.trans_lt hnear)
  have hCK : C ≤ K := by dsimp [K]; linarith [le_max_left C 0]
  calc
    _ ≤ continuousDistance (gradientField u hu)*K := by
      simpa [mul_comm] using mul_le_mul_of_nonneg_right hCK hnonneg
    _ < δ := mulNear
    _ ≤ _ := distance_lower (conformingGradients.le_topologicalClosure (gradient_mem u hu))

end
end Navier.HangingFaceFlux.RepairContract.TargetGap
