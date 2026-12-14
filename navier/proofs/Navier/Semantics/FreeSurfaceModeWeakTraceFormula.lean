import Navier.Semantics.FreeSurfaceModeWeakEnergy

/-! Boundary mass identities for the continuous weak time trace. -/

namespace Navier.Semantics.FreeSurfaceModeWeakTraceFormula

open Set Filter MeasureTheory FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceHilbertTimeRegularization (timeMeasure regularizedForm regularizedDual)
open FreeSurfaceModeWeakEnergy
open scoped Topology ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private theorem continuousOn_memL2 {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (timeMeasure a b) := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (memLp_const C).mono' (hf.aestronglyMeasurable measurableSet_Icc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact bound t ht

private theorem weighted_integral_map_tendsto {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure ℝ) (L : E →L[ℝ] F) (θ : ℝ → ℝ) (hθ : MemLp θ 2 μ)
    (v : ℕ → ℝ → E) (u : ℝ → E)
    (hv : ∀ n, MemLp (v n) 2 μ) (hu : MemLp u 2 μ)
    (cv : Tendsto (fun n => eLpNorm (v n - u) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t, θ t • L (v n t) ∂μ) atTop
      (𝓝 (∫ t, θ t • L (u t) ∂μ)) := by
  let B : ℝ →L[ℝ] E →L[ℝ] F := (ContinuousLinearMap.id ℝ ℝ).smulRight L
  have evaluation (f : ℝ → E) (hf : MemLp f 2 μ) :
      B.lpPairing μ 2 2 (hθ.toLp θ) (hf.toLp f) = ∫ t, θ t • L (f t) ∂μ := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hθ.coeFn_toLp, hf.coeFn_toLp] with t ht hf'
    simp only [ht, hf', B, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, smul_apply]
  have inLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' v hv u hu).mpr cv
  have result := ((B.lpPairing μ 2 2 (hθ.toLp θ)).continuous.tendsto _).comp inLp
  change Tendsto (fun n => B.lpPairing μ 2 2 (hθ.toLp θ) ((hv n).toLp (v n)))
    atTop (𝓝 (B.lpPairing μ 2 2 (hθ.toLp θ) (hu.toLp u))) at result
  simpa only [evaluation] using result

private theorem classical_weighted_integral {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {a b : ℝ} (hab : a < b)
    (v dv : ℝ → E) (g : ℝ → F)
    (derivative : ∀ t ∈ Icc a b, HasDerivAt v (dv t) t)
    (continuousDual : ContinuousOn g (Icc a b))
    (graph : ∀ t ∈ Icc a b, L (dv t) = g t)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) :
    (∫ t, deriv θ t • L (v t) ∂timeMeasure a b) +
      (∫ t, θ t • g t ∂timeMeasure a b) =
      θ b • L (v b) - θ a • L (v a) := by
  have vc : ContinuousOn v (Icc a b) :=
    fun t ht => (derivative t ht).continuousAt.continuousWithinAt
  have massc := L.continuous.comp_continuousOn vc
  have first := (hθ.continuous_deriv (by norm_num)).continuousOn.smul massc
  have second := hθ.continuous.continuousOn.smul continuousDual
  have product : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s => θ s • L (v s))
        (deriv θ t • L (v t) + θ t • g t) t := by
    intro t ht
    have inside : t ∈ Icc a b := by simpa only [uIcc_of_le hab.le] using ht
    have scalar := (hθ.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := t)
    have mass := L.hasFDerivAt.comp_hasDerivAt t (derivative t inside)
    have result := scalar.smul mass
    rw [graph t inside] at result
    convert result using 1
    · ext s
      rfl
    · exact add_comm _ _
  have totalc : ContinuousOn
      (fun t => deriv θ t • L (v t) + θ t • g t) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    convert first.add second using 1
    ext t
    rfl
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt product
    totalc.intervalIntegrable
  calc
    _ = ∫ t, (deriv θ t • L (v t) + θ t • g t) ∂timeMeasure a b :=
      (integral_add first.integrableOn_Icc second.integrableOn_Icc).symm
    _ = ∫ t in a..b, (deriv θ t • L (v t) + θ t • g t) := by
      rw [timeMeasure, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab.le]
    _ = _ := ftc

theorem classical_boundary_formula (p : Point) (k : Frequency) {a b : ℝ} (hab : a < b)
    (v dv : ℝ → W p k) (g : ℝ → StrongDual ℝ (W p k))
    (derivative : ∀ t ∈ Icc a b, HasDerivAt v (dv t) t)
    (continuousDual : ContinuousOn g (Icc a b))
    (graph : ∀ t ∈ Icc a b, formPivot p k (dv t) = g t)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) :
    (∫ t, deriv θ t • formPivot p k (v t) ∂timeMeasure a b) +
      (∫ t, θ t • g t ∂timeMeasure a b) =
      θ b • pivot p k (stateInclusion p k (v b)) -
        θ a • pivot p k (stateInclusion p k (v a)) :=
  classical_weighted_integral (formPivot p k) hab v dv g derivative continuousDual graph θ hθ

theorem boundary_formula (p : Point) (k : Frequency) {a b : ℝ} (hab : a < b)
    {u : ℝ → W p k} {g : ℝ → StrongDual ℝ (W p k)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u g)
    (U : ℝ → X p k) (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) :
    (∫ t, deriv θ t • formPivot p k (u t) ∂timeMeasure a b) +
      (∫ t, θ t • g t ∂timeMeasure a b) =
      θ b • pivot p k (U b) - θ a • pivot p k (U a) := by
  let v := regularizedForm a b hab u
  let h := regularizedDual a b hab g
  obtain ⟨smoothV, smoothH, graph, cv, ch⟩ := graph_approximation p k hab hu hg weak
  have graphGeneric : ∀ n t, t ∈ Icc a b →
      FreeSurfaceHilbertTimeRegularization.formPivot (stateInclusion p k) (deriv (v n) t) = h n t := by
    simpa only [generic_formPivot] using graph
  have derivative : ∀ n t, t ∈ Icc a b → HasDerivAt (v n) (deriv (v n) t) t :=
    fun n _ _ => ((smoothV n).differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hv : ∀ n, MemLp (v n) 2 (timeMeasure a b) :=
    fun n => continuousOn_memL2 (smoothV n).continuous.continuousOn
  have hh : ∀ n, MemLp (h n) 2 (timeMeasure a b) :=
    fun n => continuousOn_memL2 (smoothH n).continuous.continuousOn
  obtain ⟨V, continuousV, uniform⟩ := FreeSurfaceHilbertWeakEnergy.uniform_limit_of_graph_approximation (stateInclusion p k) hab v
    (fun n => deriv (v n)) h u g derivative (fun n => (smoothH n).continuous.continuousOn)
    graphGeneric hv hh hu hg cv ch
  have aeV := FreeSurfaceHilbertWeakEnergy.uniform_limit_ae_of_L2 (stateInclusion p k) v u V hv hu cv uniform
  have same := FreeSurfaceHilbertWeakEnergy.continuous_representative_unique (stateInclusion p k) hab u V U continuousV continuousU aeV aeU
  have massLimit := weighted_integral_map_tendsto (timeMeasure a b) (formPivot p k)
    (deriv θ) (continuousOn_memL2 (hθ.continuous_deriv (by norm_num)).continuousOn) v u hv hu cv
  have dualLimit := weighted_integral_map_tendsto (timeMeasure a b)
    (ContinuousLinearMap.id ℝ (StrongDual ℝ (W p k))) θ
    (continuousOn_memL2 hθ.continuous.continuousOn) h g hh hg ch
  simp only [ContinuousLinearMap.id_apply] at dualLimit
  have atA := ((pivot p k).continuous.tendsto _).comp
    (uniform.tendsto_at (left_mem_Icc.mpr hab.le))
  have atB := ((pivot p k).continuous.tendsto _).comp
    (uniform.tendsto_at (right_mem_Icc.mpr hab.le))
  have endpoints : Tendsto
      (fun n => θ b • pivot p k (stateInclusion p k (v n b)) -
        θ a • pivot p k (stateInclusion p k (v n a))) atTop
      (𝓝 (θ b • pivot p k (V b) - θ a • pivot p k (V a))) :=
    (tendsto_const_nhds.smul atB).sub (tendsto_const_nhds.smul atA)
  have formulas :
      (fun n => (∫ t, deriv θ t • formPivot p k (v n t) ∂timeMeasure a b) +
        ∫ t, θ t • h n t ∂timeMeasure a b) =
      (fun n => θ b • pivot p k (stateInclusion p k (v n b)) -
        θ a • pivot p k (stateInclusion p k (v n a))) := by
    funext n
    exact classical_boundary_formula p k hab (v n) (deriv (v n)) (h n) (derivative n)
      (smoothH n).continuous.continuousOn (graph n) θ hθ
  have left := massLimit.add dualLimit
  rw [formulas] at left
  have result := tendsto_nhds_unique left endpoints
  simpa only [same (left_mem_Icc.mpr hab.le), same (right_mem_Icc.mpr hab.le)] using result

theorem boundary_formula_reversed (p : Point) (k : Frequency) {a b : ℝ} (hab : a < b)
    {u : ℝ → W p k} {g : ℝ → StrongDual ℝ (W p k)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u g)
    (U : ℝ → X p k) (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) :
    θ a • pivot p k (U a) - θ b • pivot p k (U b) =
      -((∫ t, deriv θ t • formPivot p k (u t) ∂timeMeasure a b) +
        (∫ t, θ t • g t ∂timeMeasure a b)) := by
  rw [boundary_formula p k hab hu hg weak U continuousU aeU θ hθ, neg_sub]

theorem left_endpoint_formula (p : Point) (k : Frequency) {a b : ℝ} (hab : a < b)
    {u : ℝ → W p k} {g : ℝ → StrongDual ℝ (W p k)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u g)
    (U : ℝ → X p k) (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) (atA : θ a = 1) (atB : θ b = 0) :
    (∫ t, deriv θ t • formPivot p k (u t) ∂timeMeasure a b) +
      (∫ t, θ t • g t ∂timeMeasure a b) = -pivot p k (U a) := by
  simpa only [atA, atB, zero_smul, one_smul, zero_sub] using
    boundary_formula p k hab hu hg weak U continuousU aeU θ hθ

theorem right_endpoint_formula (p : Point) (k : Frequency) {a b : ℝ} (hab : a < b)
    {u : ℝ → W p k} {g : ℝ → StrongDual ℝ (W p k)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u g)
    (U : ℝ → X p k) (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) (atA : θ a = 0) (atB : θ b = 1) :
    (∫ t, deriv θ t • formPivot p k (u t) ∂timeMeasure a b) +
      (∫ t, θ t • g t ∂timeMeasure a b) = pivot p k (U b) := by
  simpa only [atA, atB, zero_smul, one_smul, sub_zero] using
    boundary_formula p k hab hu hg weak U continuousU aeU θ hθ

theorem initial_trace_of_boundary_identity (p : Point) (k : Frequency) {a b : ℝ} (hab : a < b)
    {u : ℝ → W p k} {g : ℝ → StrongDual ℝ (W p k)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u g)
    (U : ℝ → X p k) (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) (atA : θ a = 1) (atB : θ b = 0)
    (initial : X p k)
    (initialBoundary : (∫ t, deriv θ t • formPivot p k (u t) ∂timeMeasure a b) +
      (∫ t, θ t • g t ∂timeMeasure a b) = -pivot p k initial) : U a = initial := by
  apply pivot_injective p k
  exact neg_inj.mp ((left_endpoint_formula p k hab hu hg weak U continuousU aeU θ hθ atA atB).symm.trans
    initialBoundary)

def leftTest (a b t : ℝ) : ℝ := (b - t) / (b - a)

theorem leftTest_contDiff (a b : ℝ) : ContDiff ℝ ∞ (leftTest a b) :=
  (contDiff_const.sub contDiff_id).div_const _

theorem leftTest_endpoints {a b : ℝ} (hab : a < b) :
    leftTest a b a = 1 ∧ leftTest a b b = 0 := by
  simp [leftTest, ne_of_gt (sub_pos.mpr hab)]

theorem initial_trace_of_leftTest_identity (p : Point) (k : Frequency) {a b : ℝ} (hab : a < b)
    {u : ℝ → W p k} {g : ℝ → StrongDual ℝ (W p k)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p k a b u g)
    (U : ℝ → X p k) (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p k (u t))
    (initial : X p k)
    (initialBoundary : (∫ t, deriv (leftTest a b) t • formPivot p k (u t) ∂timeMeasure a b) +
      (∫ t, leftTest a b t • g t ∂timeMeasure a b) = -pivot p k initial) : U a = initial :=
  initial_trace_of_boundary_identity p k hab hu hg weak U continuousU aeU (leftTest a b)
    ((leftTest_contDiff a b).of_le (by norm_num)) (leftTest_endpoints hab).1
    (leftTest_endpoints hab).2 initial initialBoundary

end
end Navier.Semantics.FreeSurfaceModeWeakTraceFormula
