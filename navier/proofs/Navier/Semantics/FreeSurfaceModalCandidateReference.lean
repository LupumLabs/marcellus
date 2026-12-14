import Navier.Semantics.FreeSurfaceModalCandidatePrefix

/-! Constructed normal-load references, with independently prescribed initial data. -/

namespace Navier.Semantics.FreeSurfaceModalCandidateReference

open Set MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
  FreeSurfaceSourceCell FreeSurfaceSourceDual FreeSurfaceModalCandidateLift
  FreeSurfaceModalCandidateResidual FreeSurfaceModalCandidateBounds FreeSurfaceModalCandidateComparison
  FreeSurfaceModalCandidatePrefix FreeSurfaceSourcePrefix
  FreeSurfaceModeTraction FreeSurfaceModeTractionContinuous
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative)
open Aeneas Aeneas.Std Result NavierFreeSurfaceSource Navier.FreeSurface
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

noncomputable section

def displacedLoad (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) (start : ℝ)
    (mismatch : PhaseVector) (t : ℝ) : StrongDual ℝ (V (actualPositivePoint r parameters) k) :=
  normalLoad _ k (forcing r start t + mismatch)

theorem displacedLoad_memLp (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) (start : ℝ)
    (mismatch : PhaseVector) : MemLp (displacedLoad r parameters k start mismatch) 2 (timeMeasure start (start + step)) := by
  apply (normalLoad _ k).comp_memLp'
  exact continuous_memLp _ ((affine_continuous start (decode r.force_start) (decode r.force_end)).add continuous_const) start (start + step)

theorem displacedLoad_defect (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) (start : ℝ)
    (mismatch : PhaseVector) (t : ℝ) :
    loadDefect r parameters k start (displacedLoad r parameters k start mismatch) t =
      normalLoad _ k mismatch := by
  simp only [loadDefect, displacedLoad, announced, map_add, add_sub_cancel_left]

/-- The comparison applies to an existing weak solution constructed from any
kinetic initial state and an independent constant normal-load discrepancy. -/
theorem cell_reference_exists (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) (start : ℝ)
    (initial : X (actualPositivePoint r parameters) k) (mismatch : PhaseVector) :
    ∃ (u : ℝ → W (actualPositivePoint r parameters) k) (U : ℝ → X (actualPositivePoint r parameters) k),
      MemLp u 2 (timeMeasure start (start + step)) ∧
      HasWeakTimeDerivative _ k start (start + step) u
        (FreeSurfaceModeWeakEnergy.evolutionRhs _ k (displacedLoad r parameters k start mismatch) u) ∧
      ContinuousOn U (Icc start (start + step)) ∧
      (U =ᵐ[timeMeasure start (start + step)] fun t => stateInclusion _ k (u t)) ∧ U start = initial ∧
      (∀ t ∈ Icc start (start + step), ‖U t - candidateState r parameters k start t‖ ≤
        Real.sqrt (‖initial - candidateState r parameters k start start‖ ^ 2 +
          step * residualCap r parameters k ^ 2 + loadCharge r parameters k start (displacedLoad r parameters k start mismatch)) +
            step * kinematicCap r parameters k) := by
  have normal : MemLp (fun t => forcing r start t + mismatch) 2 (timeMeasure start (start + step)) :=
    continuous_memLp _ ((affine_continuous start (decode r.force_start) (decode r.force_end)).add continuous_const) start (start + step)
  have zero : MemLp (fun _ : ℝ => (0 : PhaseVector)) 2 (timeMeasure start (start + step)) := by
    exact continuous_memLp _ continuous_const start (start + step)
  obtain ⟨u, U, hu, weak, continuousU, aeU, atInitial, _, _, _⟩ :=
    physical_traction_solution_exists_unique (actualPositivePoint r parameters) k start (start + step)
      (by norm_num [step]) (fun t => forcing r start t + mismatch) (fun _ => 0) (fun _ => 0)
      normal zero zero initial
  have load : physicalLoad (actualPositivePoint r parameters) k (fun t => forcing r start t + mismatch)
      (fun _ => 0) (fun _ => 0) = displacedLoad r parameters k start mismatch := by
    funext t
    simp only [physicalLoad, tractionLoad, displacedLoad, map_zero, add_zero]
  rw [load] at weak
  refine ⟨u, U, hu, weak, continuousU, aeU, atInitial, ?_⟩
  intro t ht
  simpa only [atInitial] using cell_conservative_comparison r parameters k start
    (displacedLoad r parameters k start mismatch) u U (displacedLoad_memLp _ _ _ _ _) hu weak continuousU aeU t ht

section Singleton

variable {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
  {packets : List (Slice Std.U8)} {receipt : free_surface.CellReceipt}
  {execution : Success.Executed owner budget packets [receipt] final remaining}

theorem singleton_transport (view : ExecutionView execution) (nonempty : 0 < [receipt].length)
    (k : Frequency) (x : X (view.positivePoint ⟨0, nonempty⟩) k) :
    transport view nonempty k ⟨0, nonempty⟩ x = x := by
  change stateTransport _ k x = x
  rfl

/-- A one-cell source execution admits the compatibility premise without a
supplied reference trajectory or an error-bound premise. -/
theorem singleton_reference_exists (view : ExecutionView execution) (nonempty : 0 < [receipt].length)
    (k : Frequency) (start : ℝ) (initial : X (view.positivePoint ⟨0, nonempty⟩) k) (mismatch : PhaseVector) :
    ∃ (external : (i : Fin [receipt].length) → ℝ → StrongDual ℝ (V (view.positivePoint i) k))
      (reference : (i : Fin [receipt].length) → ℝ → W (view.positivePoint i) k)
      (U : ℝ → X (view.positivePoint ⟨0, nonempty⟩) k),
      CompatiblePrefix view nonempty k start external reference U ∧ U start = initial ∧
      external ⟨0, nonempty⟩ = displacedLoad (view.receipt ⟨0, nonempty⟩).reconstruction
        (view.parameters ⟨0, nonempty⟩) k start mismatch := by
  let first : Fin [receipt].length := ⟨0, nonempty⟩
  obtain ⟨u, U, hu, weak, continuousU, aeU, atInitial, _⟩ :=
    cell_reference_exists (view.receipt first).reconstruction (view.parameters first) k start initial mismatch
  let external : (i : Fin [receipt].length) → ℝ → StrongDual ℝ (V (view.positivePoint i) k) := fun i => by
    have same : i = first := Fin.ext (by have h := i.isLt; change i.val < 1 at h; change i.val = 0; omega)
    subst i
    exact displacedLoad (view.receipt first).reconstruction (view.parameters first) k start mismatch
  let reference : (i : Fin [receipt].length) → ℝ → W (view.positivePoint i) k := fun i => by
    have same : i = first := Fin.ext (by have h := i.isLt; change i.val < 1 at h; change i.val = 0; omega)
    subst i
    exact u
  refine ⟨external, reference, U, ?_, atInitial, rfl⟩
  constructor
  · simpa only [List.length_cons, List.length_nil, Nat.zero_add, cellStart, Nat.cast_one, one_mul] using continuousU
  · intro i
    have same : i = first := Fin.ext (by have h := i.isLt; change i.val < 1 at h; change i.val = 0; omega)
    subst i
    simpa only [external, first, cellStart_zero] using
      displacedLoad_memLp (view.receipt first).reconstruction (view.parameters first) k start mismatch
  · intro i
    have same : i = first := Fin.ext (by have h := i.isLt; change i.val < 1 at h; change i.val = 0; omega)
    subst i
    simpa only [reference, first, cellStart_zero] using hu
  · intro i
    have same : i = first := Fin.ext (by have h := i.isLt; change i.val < 1 at h; change i.val = 0; omega)
    subst i
    simpa only [external, reference, first, cellStart_zero] using weak
  · intro i
    have same : i = first := Fin.ext (by have h := i.isLt; change i.val < 1 at h; change i.val = 0; omega)
    subst i
    simpa only [reference, first, cellStart_zero, singleton_transport] using aeU

end Singleton

end
end Navier.Semantics.FreeSurfaceModalCandidateReference
