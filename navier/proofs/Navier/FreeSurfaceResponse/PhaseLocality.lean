import Navier.FreeSurfaceResponse.Rows

/-! Tests in one normalized phase depend on that phase's state coefficients.
The original force still contains both phases: the longitudinal trace rotates
them before pairing. This lemma does not discard force data. -/

namespace Navier.FreeSurfaceResponse.Reconstruction

open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceModeStateSpace FreeSurfaceModeTraction
open scoped RealInnerProductSpace BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def phaseKeep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : PiLp 2 (fun _ : Fin 2 => E)) (phase : Fin 2) : PiLp 2 (fun _ : Fin 2 => E) :=
  WithLp.toLp 2 (fun other => if other = phase then a other else 0)

theorem phaseKeep_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : PiLp 2 (fun _ : Fin 2 => E)) (phase : Fin 2)
    (support : ∀ other, other ≠ phase → a other = 0) : phaseKeep a phase = a := by
  apply PiLp.ext
  intro other
  by_cases h : other = phase
  · simp [phaseKeep, h]
  · simp [phaseKeep, h, support other h]

theorem phaseKeep_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : PiLp 2 (fun _ : Fin 2 => E)) (phase : Fin 2) :
    inner ℝ (phaseKeep a phase) b = inner ℝ a (phaseKeep b phase) := by
  fin_cases phase <;> simp [phaseKeep, PiLp.inner_apply, Fin.sum_univ_two]

theorem phaseKeep_inner_test {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : PiLp 2 (fun _ : Fin 2 => E)) (phase : Fin 2)
    (support : ∀ other, other ≠ phase → b other = 0) :
    inner ℝ (phaseKeep a phase) b = inner ℝ a b := by
  rw [phaseKeep_inner, phaseKeep_eq b phase support]

theorem inclusion_phaseKeep (p : Point) (k : Frequency) (v : V p k) (phase : Fin 2) :
    inclusion p k (phaseKeep v phase) = phaseKeep (inclusion p k v) phase := by
  apply PiLp.ext
  intro other
  change scalarInclusion p k (if other = phase then v other else 0) =
    if other = phase then scalarInclusion p k (v other) else 0
  split_ifs <;> simp

theorem normal_phaseKeep (p : Point) (k : Frequency) (v : V p k) (phase : Fin 2) :
    normalVelocityTrace p k (phaseKeep v phase) =
      phaseKeep (normalVelocityTrace p k v) phase := by
  apply PiLp.ext
  intro other
  change scalarTrace p k (scalarInclusion p k (if other = phase then v other else 0)) =
    if other = phase then scalarTrace p k (scalarInclusion p k (v other)) else 0
  split_ifs <;> simp

theorem fullResidual_phase_locality (p : Point) (k : Frequency)
    (velocityRate velocity test : V p k) (heightRate height testHeight : PhaseVector)
    (load : StrongDual ℝ (V p k)) (phase : Fin 2)
    (velocitySupport : ∀ other, other ≠ phase → test other = 0)
    (heightSupport : ∀ other, other ≠ phase → testHeight other = 0) :
    fullResidual p k
        (encodeState p k (inclusion p k (phaseKeep velocityRate phase)) (phaseKeep heightRate phase))
        (encodeForm p k (phaseKeep velocity phase) (phaseKeep height phase)) load
        (encodeForm p k test testHeight) =
      fullResidual p k (encodeState p k (inclusion p k velocityRate) heightRate)
        (encodeForm p k velocity height) load (encodeForm p k test testHeight) := by
  rw [residual_split, residual_split]
  simp only [momentumResidual, kinematicResidual, inclusion_phaseKeep,
    normal_phaseKeep, inner_sub_left]
  have massSupport : ∀ other, other ≠ phase → inclusion p k test other = 0 := by
    intro other h
    change scalarInclusion p k (test other) = 0
    rw [velocitySupport other h, map_zero]
  have normalSupport : ∀ other, other ≠ phase → normalVelocityTrace p k test other = 0 := by
    intro other h
    change scalarTrace p k (scalarInclusion p k (test other)) = 0
    rw [velocitySupport other h, map_zero, map_zero]
  rw [phaseKeep_inner_test _ _ phase massSupport,
    phaseKeep_inner_test _ _ phase velocitySupport,
    phaseKeep_inner_test _ _ phase normalSupport,
    phaseKeep_inner_test _ _ phase heightSupport,
    phaseKeep_inner_test _ _ phase heightSupport]

theorem basisForm_phase_support (p : Parameters) (k : Frequency) (row : Fin 17)
    (phase other : Fin 2) (different : other ≠ phase) :
    formVelocity p.semanticPoint k (basisForm p k row phase) other = 0 ∧
    formPhysicalHeight p.semanticPoint k (basisForm p k row phase) other = 0 := by
  unfold basisForm
  split_ifs
  all_goals simp [encodeForm_velocity, encodeForm_physicalHeight, phaseVelocity,
    phaseUnit, different]

def phaseCoefficients (coefficients : Coefficients) (phase : Fin 2) : Coefficients :=
  fun row other => if other = phase then coefficients row other else 0

theorem phaseKeep_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : PiLp 2 (fun _ : Fin 2 => E)) (phase : Fin 2) (c : ℝ) :
    phaseKeep (c • a) phase = c • phaseKeep a phase := by
  apply PiLp.ext
  intro other
  by_cases h : other = phase <;> simp [phaseKeep, h]

theorem phaseKeep_sum {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset I) (a : I → PiLp 2 (fun _ : Fin 2 => E)) (phase : Fin 2) :
    phaseKeep (∑ i ∈ s, a i) phase = ∑ i ∈ s, phaseKeep (a i) phase := by
  apply PiLp.ext
  intro other
  by_cases h : other = phase <;> simp [phaseKeep, h]

theorem basisForm_velocity_keep (p : Parameters) (k : Frequency) (row : Fin 17)
    (phase other : Fin 2) :
    phaseKeep (formVelocity p.semanticPoint k (basisForm p k row other)) phase =
      if other = phase then formVelocity p.semanticPoint k (basisForm p k row other) else 0 := by
  by_cases h : other = phase
  · subst other
    rw [if_pos rfl]
    exact phaseKeep_eq _ _ (fun _ different => (basisForm_phase_support p k row phase _ different).1)
  · rw [if_neg h]
    apply PiLp.ext
    intro j
    by_cases hj : j = phase
    · subst j
      have different : phase ≠ other := Ne.symm h
      simp [phaseKeep, (basisForm_phase_support p k row other phase different).1]
    · simp [phaseKeep, hj]

theorem basisForm_height_keep (p : Parameters) (k : Frequency) (row : Fin 17)
    (phase other : Fin 2) :
    phaseKeep (formPhysicalHeight p.semanticPoint k (basisForm p k row other)) phase =
      if other = phase then formPhysicalHeight p.semanticPoint k (basisForm p k row other) else 0 := by
  by_cases h : other = phase
  · subst other
    rw [if_pos rfl]
    exact phaseKeep_eq _ _ (fun _ different => (basisForm_phase_support p k row phase _ different).2)
  · rw [if_neg h]
    apply PiLp.ext
    intro j
    by_cases hj : j = phase
    · subst j
      have different : phase ≠ other := Ne.symm h
      simp [phaseKeep, (basisForm_phase_support p k row other phase different).2]
    · simp [phaseKeep, hj]

theorem value_phaseKeep (p : Parameters) (k : Frequency) (poloidalCount transverseCount : ℕ)
    (coefficients : Coefficients) (phase : Fin 2) :
    value p k poloidalCount transverseCount (phaseCoefficients coefficients phase) =
      encodeForm p.semanticPoint k
        (phaseKeep (formVelocity p.semanticPoint k (value p k poloidalCount transverseCount coefficients)) phase)
        (phaseKeep (formPhysicalHeight p.semanticPoint k (value p k poloidalCount transverseCount coefficients)) phase) := by
  have extPhysical (x y : W p.semanticPoint k)
      (vel : formVelocity p.semanticPoint k x = formVelocity p.semanticPoint k y)
      (height : formPhysicalHeight p.semanticPoint k x = formPhysicalHeight p.semanticPoint k y) : x = y := by
    rw [← encodeForm_decode p.semanticPoint k x, ← encodeForm_decode p.semanticPoint k y, vel, height]
  apply extPhysical
  · simp only [encodeForm_velocity, value, map_sum, map_smul, phaseKeep_sum, phaseKeep_smul,
      basisForm_velocity_keep, phaseCoefficients]
    apply Finset.sum_congr rfl
    intro row _
    apply Finset.sum_congr rfl
    intro other _
    by_cases h : other = phase <;> simp [h]
  · simp only [encodeForm_physicalHeight, value, map_sum, map_smul, phaseKeep_sum, phaseKeep_smul,
      basisForm_height_keep, phaseCoefficients]
    apply Finset.sum_congr rfl
    intro row _
    apply Finset.sum_congr rfl
    intro other _
    by_cases h : other = phase <;> simp [h]

theorem row_phase_locality (p : Parameters) (k : Frequency) (poloidalCount transverseCount : ℕ)
    (rate candidate : Coefficients) (load : StrongDual ℝ (V p.semanticPoint k))
    (row : Fin 17) (phase : Fin 2) :
    fullResidual p.semanticPoint k
        (stateInclusion p.semanticPoint k (value p k poloidalCount transverseCount (phaseCoefficients rate phase)))
        (value p k poloidalCount transverseCount (phaseCoefficients candidate phase)) load (basisForm p k row phase) =
      fullResidual p.semanticPoint k
        (stateInclusion p.semanticPoint k (value p k poloidalCount transverseCount rate))
        (value p k poloidalCount transverseCount candidate) load (basisForm p k row phase) := by
  have locality := fullResidual_phase_locality p.semanticPoint k
    (formVelocity p.semanticPoint k (value p k poloidalCount transverseCount rate))
    (formVelocity p.semanticPoint k (value p k poloidalCount transverseCount candidate))
    (formVelocity p.semanticPoint k (basisForm p k row phase))
    (formPhysicalHeight p.semanticPoint k (value p k poloidalCount transverseCount rate))
    (formPhysicalHeight p.semanticPoint k (value p k poloidalCount transverseCount candidate))
    (formPhysicalHeight p.semanticPoint k (basisForm p k row phase)) load phase
    (fun other different => (basisForm_phase_support p k row phase other different).1)
    (fun other different => (basisForm_phase_support p k row phase other different).2)
  simpa only [← stateInclusion_encodeForm, encodeForm_decode, ← value_phaseKeep] using locality

end
end Navier.FreeSurfaceResponse.Reconstruction
