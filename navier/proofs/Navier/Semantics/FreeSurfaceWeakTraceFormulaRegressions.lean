import Navier.Semantics.FreeSurfaceWeakTraceFormula
import Navier.Semantics.FreeSurfaceWeakEnergyRegressions
import Navier.Semantics.FreeSurfaceEvolutionResolventRegressions

/-! Boundary signs, actual weak histories and null endpoint changes. -/

namespace Navier.Semantics.FreeSurfaceWeakTraceFormulaRegressions

open Set Filter MeasureTheory FreeSurfaceHilbert FreeSurfaceStateSpace
open FreeSurfaceTimeRegularization FreeSurfaceWeakEnergy FreeSurfaceWeakTraceFormula
open FreeSurfaceWeakEnergyRegressions FreeSurfaceEvolutionResolventRegressions
open FreeSurfaceSourceReconstruction FreeSurfacePhysical
open scoped Topology ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private theorem continuous_memL2 {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {f : ℝ → E} (hf : Continuous f) : MemLp f 2 (timeMeasure a b) := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine (memLp_const C).mono' (hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact bound t ht

private theorem classical_weak (p : Point) {a b : ℝ} (hab : a < b)
    (v dv : ℝ → W p) (g : ℝ → StrongDual ℝ (W p))
    (derivative : ∀ t ∈ Icc a b, HasDerivAt v (dv t) t)
    (continuousDual : ContinuousOn g (Icc a b))
    (graph : ∀ t ∈ Icc a b, formPivot p (dv t) = g t) :
    HasWeakTimeDerivative p a b v g := by
  intro θ smooth _ support
  have atA : θ a = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl a) (support h).1)
  have atB : θ b = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl b) (support h).2)
  have formula := classical_boundary_formula p hab v dv g derivative continuousDual graph θ
    (smooth.of_le (by norm_num))
  rw [atA, atB, zero_smul, zero_smul, sub_self] at formula
  exact eq_neg_iff_add_eq_zero.mpr formula

private theorem affine_weak (p : Point) {a b : ℝ} (hab : a < b) (v0 v1 : W p) :
    HasWeakTimeDerivative p a b (fun t => v0 + t • v1) (fun _ => formPivot p v1) := by
  apply classical_weak p hab _ (fun _ => v1) _ ?_ continuousOn_const (fun _ _ => rfl)
  intro t _
  simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const v1).const_add v0

private theorem affine_continuous (p : Point) (v0 v1 : W p) :
    Continuous (fun t : ℝ => v0 + t • v1) := continuous_const.add (continuous_id.smul continuous_const)

theorem nonconstant_affine_history_boundary (p : Point) {a b : ℝ} (hab : a < b)
    (v0 v1 : W p) (nonzero : v1 ≠ 0) (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) :
    stateInclusion p (v0 + a • v1) ≠ stateInclusion p (v0 + b • v1) ∧
      (∫ t, deriv θ t • formPivot p (v0 + t • v1) ∂timeMeasure a b) +
        (∫ t, θ t • formPivot p v1 ∂timeMeasure a b) =
        θ b • pivot p (stateInclusion p (v0 + b • v1)) -
          θ a • pivot p (stateInclusion p (v0 + a • v1)) := by
  refine ⟨?_, ?_⟩
  · intro same
    have scalar := add_left_cancel ((stateInclusion_injective p) same)
    have zero : (a - b) • v1 = 0 := by rw [sub_smul, scalar, sub_self]
    rcases smul_eq_zero.mp zero with equal | equal
    · exact hab.ne (sub_eq_zero.mp equal)
    · exact nonzero equal
  · exact boundary_formula p hab (continuous_memL2 (affine_continuous p v0 v1))
      (memLp_const _) (affine_weak p hab v0 v1) _
      ((stateInclusion p).continuous.comp (affine_continuous p v0 v1)).continuousOn
      (ae_of_all _ fun _ => rfl) θ hθ

theorem affine_dual_increment_has_forward_and_reverse_sign (p : Point) {a b : ℝ}
    (hab : a < b) (v0 v1 : W p) :
    (∫ _, formPivot p v1 ∂timeMeasure a b) =
      pivot p (stateInclusion p (v0 + b • v1)) -
        pivot p (stateInclusion p (v0 + a • v1)) ∧
      pivot p (stateInclusion p (v0 + a • v1)) -
        pivot p (stateInclusion p (v0 + b • v1)) =
        -(∫ _, formPivot p v1 ∂timeMeasure a b) := by
  have forward := boundary_formula p hab (continuous_memL2 (affine_continuous p v0 v1))
    (memLp_const _) (affine_weak p hab v0 v1) _
    ((stateInclusion p).continuous.comp (affine_continuous p v0 v1)).continuousOn
    (ae_of_all _ fun _ => rfl) (fun _ => 1) contDiff_const
  simp only [deriv_const, zero_smul, integral_zero, one_smul, zero_add, Function.comp_apply] at forward
  exact ⟨forward, by rw [forward, neg_sub]⟩

theorem signed_equilibrium_is_an_original_weak_history (p : Point) {a b : ℝ} (hab : a < b) :
    normalForceDual p (kappa p.1 • signedHeight) ≠ 0 ∧
      coupledForm p (encodeForm p 0 signedHeight) =
        momentumInsert p (normalForceDual p (kappa p.1 • signedHeight)) ∧
      HasWeakTimeDerivative p a b (fun _ => encodeForm p 0 signedHeight) (fun _ => 0) :=
  ⟨(signed_joint_physical_load_is_nonzero p).1, physical_surface_equilibrium p signedHeight,
    constant_weak_time_derivative p hab _⟩

theorem signed_equilibrium_left_boundary (p : Point) {a b : ℝ} (hab : a < b) :
    physicalHeight p (encodeState p 0 signedHeight) = signedHeight ∧
      (∫ t, deriv (leftTest a b) t • formPivot p (encodeForm p 0 signedHeight)
        ∂timeMeasure a b) = -pivot p (encodeState p 0 signedHeight) := by
  refine ⟨encodeState_physicalHeight p 0 signedHeight, ?_⟩
  have rep : (fun _ => encodeState p 0 signedHeight) =ᵐ[timeMeasure a b]
      fun _ => stateInclusion p (encodeForm p 0 signedHeight) := by
    exact ae_of_all _ fun _ => by rw [stateInclusion_encodeForm, map_zero]
  have formula := left_endpoint_formula p hab (memLp_const _) (memLp_const _)
    (signed_equilibrium_is_an_original_weak_history p hab).2.2 _ continuousOn_const rep
    (leftTest a b) ((leftTest_contDiff a b).of_le (by norm_num))
    (leftTest_endpoints hab).1 (leftTest_endpoints hab).2
  simpa only [smul_zero, integral_zero, add_zero] using formula

theorem null_endpoint_edit_keeps_zero_boundary_trace (p : Point) {a b : ℝ}
    (hab : a < b) (rawInitial : W p) :
    endpointEdit p a rawInitial a = rawInitial ∧
      (∫ t, deriv (leftTest a b) t • formPivot p (endpointEdit p a rawInitial t)
        ∂timeMeasure a b) = 0 := by
  have edit := endpointEdit_ae_zero p a b rawInitial
  have hu : MemLp (endpointEdit p a rawInitial) 2 (timeMeasure a b) := MemLp.zero.ae_eq edit.symm
  have weak := HasWeakTimeDerivative.congr p (zero_weak_time_derivative p a b) edit.symm
    (Filter.EventuallyEq.rfl : (fun _ : ℝ => (0 : StrongDual ℝ (W p))) =ᵐ[timeMeasure a b] _)
  have rep : (fun _ : ℝ => (0 : X p)) =ᵐ[timeMeasure a b]
      fun t => stateInclusion p (endpointEdit p a rawInitial t) := by
    filter_upwards [edit] with t ht
    simp only [ht, Pi.zero_apply, map_zero]
  have formula := left_endpoint_formula p hab hu (memLp_const _) weak _ continuousOn_const rep
    (leftTest a b) ((leftTest_contDiff a b).of_le (by norm_num))
    (leftTest_endpoints hab).1 (leftTest_endpoints hab).2
  refine ⟨by simp [endpointEdit], ?_⟩
  simpa only [smul_zero, integral_zero, add_zero, map_zero, neg_zero] using formula

theorem compact_tests_do_not_supply_zero_initial_datum (p : Point) {a b : ℝ}
    (hab : a < b) (v : W p) (nonzero : v ≠ 0) :
    HasWeakTimeDerivative p a b (fun _ => v) (fun _ => 0) ∧
      (∫ t, deriv (leftTest a b) t • formPivot p v ∂timeMeasure a b) ≠
        -pivot p (0 : X p) := by
  have weak := constant_weak_time_derivative p hab v
  refine ⟨weak, ?_⟩
  intro initialBoundary
  have massBoundary : (∫ t, deriv (leftTest a b) t • formPivot p v ∂timeMeasure a b) +
      (∫ t, leftTest a b t • (0 : StrongDual ℝ (W p)) ∂timeMeasure a b) = -pivot p (0 : X p) := by
    simpa only [smul_zero, integral_zero, add_zero] using initialBoundary
  have same := initial_trace_of_leftTest_identity p hab (memLp_const v) (memLp_const _) weak
    (fun _ => stateInclusion p v) continuousOn_const (ae_of_all _ fun _ => rfl) 0 massBoundary
  apply nonzero
  apply stateInclusion_injective p
  simpa only [map_zero] using same

theorem arbitrary_X_initial_identity_selects_the_trace (p : Point) {a b : ℝ} (hab : a < b)
    {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u g)
    (U : ℝ → X p) (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t))
    (initial : X p)
    (initialBoundary : (∫ t, deriv (leftTest a b) t • formPivot p (u t) ∂timeMeasure a b) +
      (∫ t, leftTest a b t • g t ∂timeMeasure a b) = -pivot p initial) : U a = initial :=
  initial_trace_of_leftTest_identity p hab hu hg weak U continuousU aeU initial initialBoundary

section PublicStatementGuards

set_option linter.unusedVariables false

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    (v dv : ℝ → W p) (g : ℝ → StrongDual ℝ (W p))
    (derivative : ∀ t ∈ Icc a b, HasDerivAt v (dv t) t)
    (continuousDual : ContinuousOn g (Icc a b))
    (graph : ∀ t ∈ Icc a b, formPivot p (dv t) = g t)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ),
    (∫ t, deriv θ t • formPivot p (v t) ∂timeMeasure a b) +
      (∫ t, θ t • g t ∂timeMeasure a b) =
      θ b • pivot p (stateInclusion p (v b)) -
        θ a • pivot p (stateInclusion p (v a)) :=
  @Navier.Semantics.FreeSurfaceWeakTraceFormula.classical_boundary_formula

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u g)
    (U : ℝ → X p) (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t))
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ),
    (∫ t, deriv θ t • formPivot p (u t) ∂timeMeasure a b) +
      (∫ t, θ t • g t ∂timeMeasure a b) =
      θ b • pivot p (U b) - θ a • pivot p (U a) :=
  @Navier.Semantics.FreeSurfaceWeakTraceFormula.boundary_formula

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u g)
    (U : ℝ → X p) (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t))
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ),
    θ a • pivot p (U a) - θ b • pivot p (U b) =
      -((∫ t, deriv θ t • formPivot p (u t) ∂timeMeasure a b) +
        (∫ t, θ t • g t ∂timeMeasure a b)) :=
  @Navier.Semantics.FreeSurfaceWeakTraceFormula.boundary_formula_reversed

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u g)
    (U : ℝ → X p) (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t))
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) (atA : θ a = 1) (atB : θ b = 0),
    (∫ t, deriv θ t • formPivot p (u t) ∂timeMeasure a b) +
      (∫ t, θ t • g t ∂timeMeasure a b) = -pivot p (U a) :=
  @Navier.Semantics.FreeSurfaceWeakTraceFormula.left_endpoint_formula

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u g)
    (U : ℝ → X p) (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t))
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) (atA : θ a = 0) (atB : θ b = 1),
    (∫ t, deriv θ t • formPivot p (u t) ∂timeMeasure a b) +
      (∫ t, θ t • g t ∂timeMeasure a b) = pivot p (U b) :=
  @Navier.Semantics.FreeSurfaceWeakTraceFormula.right_endpoint_formula

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u g)
    (U : ℝ → X p) (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t))
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) (atA : θ a = 1) (atB : θ b = 0)
    (initial : X p)
    (initialBoundary : (∫ t, deriv θ t • formPivot p (u t) ∂timeMeasure a b) +
      (∫ t, θ t • g t ∂timeMeasure a b) = -pivot p initial),
    U a = initial :=
  @Navier.Semantics.FreeSurfaceWeakTraceFormula.initial_trace_of_boundary_identity

example : ∀ (a b t : ℝ),
    ℝ :=
  @Navier.Semantics.FreeSurfaceWeakTraceFormula.leftTest

example : ∀ (a b : ℝ),
    ContDiff ℝ ∞ (leftTest a b) :=
  @Navier.Semantics.FreeSurfaceWeakTraceFormula.leftTest_contDiff

example : ∀ {a b : ℝ} (hab : a < b),
    leftTest a b a = 1 ∧ leftTest a b b = 0 :=
  @Navier.Semantics.FreeSurfaceWeakTraceFormula.leftTest_endpoints

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u g)
    (U : ℝ → X p) (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t))
    (initial : X p)
    (initialBoundary : (∫ t, deriv (leftTest a b) t • formPivot p (u t) ∂timeMeasure a b) +
      (∫ t, leftTest a b t • g t ∂timeMeasure a b) = -pivot p initial),
    U a = initial :=
  @Navier.Semantics.FreeSurfaceWeakTraceFormula.initial_trace_of_leftTest_identity

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    (v0 v1 : W p) (nonzero : v1 ≠ 0) (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ),
    stateInclusion p (v0 + a • v1) ≠ stateInclusion p (v0 + b • v1) ∧
      (∫ t, deriv θ t • formPivot p (v0 + t • v1) ∂timeMeasure a b) +
        (∫ t, θ t • formPivot p v1 ∂timeMeasure a b) =
        θ b • pivot p (stateInclusion p (v0 + b • v1)) -
          θ a • pivot p (stateInclusion p (v0 + a • v1)) :=
  @Navier.Semantics.FreeSurfaceWeakTraceFormulaRegressions.nonconstant_affine_history_boundary

example : ∀ (p : Point) {a b : ℝ}
    (hab : a < b) (v0 v1 : W p),
    (∫ _, formPivot p v1 ∂timeMeasure a b) =
      pivot p (stateInclusion p (v0 + b • v1)) -
        pivot p (stateInclusion p (v0 + a • v1)) ∧
      pivot p (stateInclusion p (v0 + a • v1)) -
        pivot p (stateInclusion p (v0 + b • v1)) =
        -(∫ _, formPivot p v1 ∂timeMeasure a b) :=
  @Navier.Semantics.FreeSurfaceWeakTraceFormulaRegressions.affine_dual_increment_has_forward_and_reverse_sign

example : ∀ (p : Point) {a b : ℝ} (hab : a < b),
    normalForceDual p (kappa p.1 • signedHeight) ≠ 0 ∧
      coupledForm p (encodeForm p 0 signedHeight) =
        momentumInsert p (normalForceDual p (kappa p.1 • signedHeight)) ∧
      HasWeakTimeDerivative p a b (fun _ => encodeForm p 0 signedHeight) (fun _ => 0) :=
  @Navier.Semantics.FreeSurfaceWeakTraceFormulaRegressions.signed_equilibrium_is_an_original_weak_history

example : ∀ (p : Point) {a b : ℝ} (hab : a < b),
    physicalHeight p (encodeState p 0 signedHeight) = signedHeight ∧
      (∫ t, deriv (leftTest a b) t • formPivot p (encodeForm p 0 signedHeight)
        ∂timeMeasure a b) = -pivot p (encodeState p 0 signedHeight) :=
  @Navier.Semantics.FreeSurfaceWeakTraceFormulaRegressions.signed_equilibrium_left_boundary

example : ∀ (p : Point) {a b : ℝ}
    (hab : a < b) (rawInitial : W p),
    endpointEdit p a rawInitial a = rawInitial ∧
      (∫ t, deriv (leftTest a b) t • formPivot p (endpointEdit p a rawInitial t)
        ∂timeMeasure a b) = 0 :=
  @Navier.Semantics.FreeSurfaceWeakTraceFormulaRegressions.null_endpoint_edit_keeps_zero_boundary_trace

example : ∀ (p : Point) {a b : ℝ}
    (hab : a < b) (v : W p) (nonzero : v ≠ 0),
    HasWeakTimeDerivative p a b (fun _ => v) (fun _ => 0) ∧
      (∫ t, deriv (leftTest a b) t • formPivot p v ∂timeMeasure a b) ≠
        -pivot p (0 : X p) :=
  @Navier.Semantics.FreeSurfaceWeakTraceFormulaRegressions.compact_tests_do_not_supply_zero_initial_datum

example : ∀ (p : Point) {a b : ℝ} (hab : a < b)
    {u : ℝ → W p} {g : ℝ → StrongDual ℝ (W p)}
    (hu : MemLp u 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b))
    (weak : HasWeakTimeDerivative p a b u g)
    (U : ℝ → X p) (continuousU : ContinuousOn U (Icc a b))
    (aeU : U =ᵐ[timeMeasure a b] fun t => stateInclusion p (u t))
    (initial : X p)
    (initialBoundary : (∫ t, deriv (leftTest a b) t • formPivot p (u t) ∂timeMeasure a b) +
      (∫ t, leftTest a b t • g t ∂timeMeasure a b) = -pivot p initial),
    U a = initial :=
  @Navier.Semantics.FreeSurfaceWeakTraceFormulaRegressions.arbitrary_X_initial_identity_selects_the_trace

end PublicStatementGuards

/-- info: 'Navier.Semantics.FreeSurfaceWeakTraceFormula.classical_boundary_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakTraceFormula.classical_boundary_formula

/-- info: 'Navier.Semantics.FreeSurfaceWeakTraceFormula.boundary_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakTraceFormula.boundary_formula

/-- info: 'Navier.Semantics.FreeSurfaceWeakTraceFormula.boundary_formula_reversed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakTraceFormula.boundary_formula_reversed

/-- info: 'Navier.Semantics.FreeSurfaceWeakTraceFormula.left_endpoint_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakTraceFormula.left_endpoint_formula

/-- info: 'Navier.Semantics.FreeSurfaceWeakTraceFormula.right_endpoint_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakTraceFormula.right_endpoint_formula

/-- info: 'Navier.Semantics.FreeSurfaceWeakTraceFormula.initial_trace_of_boundary_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakTraceFormula.initial_trace_of_boundary_identity

/-- info: 'Navier.Semantics.FreeSurfaceWeakTraceFormula.leftTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakTraceFormula.leftTest

/-- info: 'Navier.Semantics.FreeSurfaceWeakTraceFormula.leftTest_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakTraceFormula.leftTest_contDiff

/-- info: 'Navier.Semantics.FreeSurfaceWeakTraceFormula.leftTest_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakTraceFormula.leftTest_endpoints

/-- info: 'Navier.Semantics.FreeSurfaceWeakTraceFormula.initial_trace_of_leftTest_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakTraceFormula.initial_trace_of_leftTest_identity

/-- info: 'Navier.Semantics.FreeSurfaceWeakTraceFormulaRegressions.nonconstant_affine_history_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakTraceFormulaRegressions.nonconstant_affine_history_boundary

/-- info: 'Navier.Semantics.FreeSurfaceWeakTraceFormulaRegressions.affine_dual_increment_has_forward_and_reverse_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakTraceFormulaRegressions.affine_dual_increment_has_forward_and_reverse_sign

/-- info: 'Navier.Semantics.FreeSurfaceWeakTraceFormulaRegressions.signed_equilibrium_is_an_original_weak_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakTraceFormulaRegressions.signed_equilibrium_is_an_original_weak_history

/-- info: 'Navier.Semantics.FreeSurfaceWeakTraceFormulaRegressions.signed_equilibrium_left_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakTraceFormulaRegressions.signed_equilibrium_left_boundary

/-- info: 'Navier.Semantics.FreeSurfaceWeakTraceFormulaRegressions.null_endpoint_edit_keeps_zero_boundary_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakTraceFormulaRegressions.null_endpoint_edit_keeps_zero_boundary_trace

/-- info: 'Navier.Semantics.FreeSurfaceWeakTraceFormulaRegressions.compact_tests_do_not_supply_zero_initial_datum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakTraceFormulaRegressions.compact_tests_do_not_supply_zero_initial_datum

/-- info: 'Navier.Semantics.FreeSurfaceWeakTraceFormulaRegressions.arbitrary_X_initial_identity_selects_the_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceWeakTraceFormulaRegressions.arbitrary_X_initial_identity_selects_the_trace

end
end Navier.Semantics.FreeSurfaceWeakTraceFormulaRegressions
