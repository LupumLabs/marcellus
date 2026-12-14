import Navier.Semantics.FreeSurfaceModalCandidateComparison

/-! Mode-indexed candidates along the actual successful receipt prefix. -/

namespace Navier.Semantics.FreeSurfaceModalCandidatePrefix

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
  FreeSurfaceSourceCell FreeSurfaceSourceDual FreeSurfaceModalCandidateLift
  FreeSurfaceModalCandidateResidual FreeSurfaceModalCandidateBounds FreeSurfaceModalCandidateComparison
  FreeSurfaceSourcePrefix
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative)
open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

noncomputable section

def stateTransport {first second : Point} (same : first = second) (k : Frequency) :
    X first k ≃ₗᵢ[ℝ] X second k := by
  subst second
  exact LinearIsometryEquiv.refl ℝ (X first k)

theorem stateTransport_apply {first second : Point} (same : first = second) (k : Frequency)
    (family : (p : Point) → X p k) : stateTransport same k (family first) = family second := by
  subst second
  rfl

theorem stateTransport_trans {first second third : Point} (a : first = second) (b : second = third)
    (k : Frequency) (x : X first k) :
    stateTransport b k (stateTransport a k x) = stateTransport (a.trans b) k x := by
  subst second
  subst third
  rfl

theorem encodeState_difference_norm (p : Point) (k : Frequency) (u v : H p k) (eta : PhaseVector) :
    ‖encodeState p k u eta - encodeState p k v eta‖ = ‖u - v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [state_norm_sq]
  simp [map_sub, encodeState_velocity, encodeState_heightEnergy]

def boundaryState (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) (chart : free_surface.Chart) :
    X (actualPositivePoint r parameters) k :=
  encodeState _ k (inclusion _ k (chartLift _ k chart (endpointQ r.parameters r.force_start r.eta_start)))
    (decode r.eta_start)

theorem candidate_start (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) (start : ℝ) :
    candidateState r parameters k start start = boundaryState r parameters k r.chart := by
  rw [candidateState_encode, (q_endpoints r start).1]
  simp only [height, affine_start]
  rfl

theorem candidate_end (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) (start : ℝ) :
    candidateState r parameters k start (start + step) =
      encodeState _ k (inclusion _ k (chartLift _ k r.chart (endpointQ r.parameters r.force_end r.eta_end)))
        (decode r.eta_end) := by
  rw [candidateState_encode, (q_endpoints r start).2]
  simp only [height, affine_end]

local instance : DecidableEq free_surface.Chart := Classical.decEq _

def jumpCap (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) : ℝ :=
  if r.chart = r.old_chart then 0 else
    (shapeMassCap (actualPositivePoint r parameters) k r.chart +
      shapeMassCap (actualPositivePoint r parameters) k r.old_chart) *
        ‖endpointQ r.parameters r.force_start r.eta_start‖

theorem jumpCap_nonneg (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) : 0 ≤ jumpCap r parameters k := by
  dsimp [jumpCap]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (add_nonneg (shapeMassCap_nonneg _ _ _) (shapeMassCap_nonneg _ _ _)) (norm_nonneg _)

theorem jump_bound (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (k : Frequency) :
    ‖boundaryState r parameters k r.chart - boundaryState r parameters k r.old_chart‖ ≤ jumpCap r parameters k := by
  by_cases same : r.chart = r.old_chart
  · simp [jumpCap, same]
  · rw [jumpCap, if_neg same, boundaryState, boundaryState, encodeState_difference_norm]
    have each (chart : free_surface.Chart) :
        ‖inclusion _ k (chartLift (actualPositivePoint r parameters) k chart
          (endpointQ r.parameters r.force_start r.eta_start))‖ ≤
          shapeMassCap (actualPositivePoint r parameters) k chart *
            ‖endpointQ r.parameters r.force_start r.eta_start‖ := by
      rw [chartLift_mass_norm]
      exact mul_le_mul_of_nonneg_right (chartScalar_mass_bound _ _ _) (norm_nonneg _)
    exact (norm_sub_le _ _).trans ((add_le_add (each r.chart) (each r.old_chart)).trans_eq (by ring))

theorem endpoint_join_of_fields (first second : free_surface.CellReconstruction)
    (firstParameters : Success.ParametersAdmitted first.parameters)
    (secondParameters : Success.ParametersAdmitted second.parameters)
    (parameters : first.parameters = second.parameters) (eta : first.eta_end = second.eta_start)
    (force : first.force_end = second.force_start) (chart : first.chart = second.old_chart)
    (k : Frequency) (start : ℝ) :
    stateTransport (FreeSurfaceSourceJoin.positive_point_eq first second firstParameters secondParameters parameters) k
      (candidateState first firstParameters k start (start + step)) =
        boundaryState second secondParameters k second.old_chart := by
  let family : (p : Point) → X p k := fun p => encodeState p k
    (inclusion p k (chartLift p k first.chart (endpointQ first.parameters first.force_end first.eta_end)))
      (decode first.eta_end)
  rw [candidate_end]
  change stateTransport _ k (family (actualPositivePoint first firstParameters)) = _
  rw [stateTransport_apply]
  dsimp only [family, boundaryState]
  rw [parameters, eta, force, chart]

section Execution

variable {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
  {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
  {execution : Success.Executed owner budget packets receipts final remaining}

def transport (view : ExecutionView execution) (nonempty : 0 < receipts.length) (k : Frequency)
    (i : Fin receipts.length) : X (view.positivePoint i) k ≃ₗᵢ[ℝ] X (view.positivePoint ⟨0, nonempty⟩) k :=
  stateTransport (view.positivePoint_eq i ⟨0, nonempty⟩) k

def prefixCandidate (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (k : Frequency) (start : ℝ) (i : Fin receipts.length) (t : ℝ) : X (view.positivePoint ⟨0, nonempty⟩) k :=
  transport view nonempty k i (candidateState (view.receipt i).reconstruction (view.parameters i) k (cellStart start i.val) t)

def prefixBefore (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (k : Frequency) (i : Fin receipts.length) : X (view.positivePoint ⟨0, nonempty⟩) k :=
  transport view nonempty k i (boundaryState (view.receipt i).reconstruction (view.parameters i) k
    (view.receipt i).reconstruction.old_chart)

theorem adjacent_join (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (k : Frequency) (start : ℝ) (index : ℕ) (inside : index + 1 < receipts.length) :
    prefixCandidate view nonempty k start ⟨index, by omega⟩ (cellStart start (index + 1)) =
      prefixBefore view nonempty k ⟨index + 1, inside⟩ := by
  let first : Fin receipts.length := ⟨index, by omega⟩
  let second : Fin receipts.length := ⟨index + 1, inside⟩
  obtain ⟨parameters, eta, force, chart, _, _⟩ := FreeSurfaceSourceJoin.consecutive_raw_fields
    (view.owners first.castSucc) (view.owners first.succ) (view.owners second.succ)
    (view.packet first) (view.packet second) (view.credits first.castSucc) (view.credits second.castSucc)
    (view.credits first.succ) (view.credits second.succ) (view.receipt first) (view.receipt second)
    (view.invariant first.castSucc).2.2.2.1 (view.actual first) (view.actual second)
    (view.admitted second) (view.meaning first) (view.meaning second)
  let same := FreeSurfaceSourceJoin.positive_point_eq (view.receipt first).reconstruction
    (view.receipt second).reconstruction (view.parameters first) (view.parameters second) parameters.symm
  have joined := endpoint_join_of_fields _ _ (view.parameters first) (view.parameters second)
    parameters.symm eta.symm force.symm chart.symm k (cellStart start index)
  rw [cellStart_succ]
  change transport view nonempty k first _ = transport view nonempty k second _
  calc
    _ = transport view nonempty k second (stateTransport same k
        (candidateState (view.receipt first).reconstruction (view.parameters first) k
          (cellStart start index) (cellStart start index + step))) :=
      (stateTransport_trans same (view.positivePoint_eq second ⟨0, nonempty⟩) k _).symm
    _ = _ := congrArg (transport view nonempty k second) joined

structure CompatiblePrefix (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (k : Frequency) (start : ℝ)
    (external : (i : Fin receipts.length) → ℝ → StrongDual ℝ (V (view.positivePoint i) k))
    (reference : (i : Fin receipts.length) → ℝ → W (view.positivePoint i) k)
    (U : ℝ → X (view.positivePoint ⟨0, nonempty⟩) k) : Prop where
  continuous : ContinuousOn U (Icc start (cellStart start receipts.length))
  load_memLp : ∀ i, MemLp (external i) 2 (timeMeasure (cellStart start i.val) (cellStart start i.val + step))
  reference_memLp : ∀ i, MemLp (reference i) 2 (timeMeasure (cellStart start i.val) (cellStart start i.val + step))
  weak : ∀ i, HasWeakTimeDerivative (view.positivePoint i) k (cellStart start i.val)
    (cellStart start i.val + step) (reference i)
      (FreeSurfaceModeWeakEnergy.evolutionRhs _ k (external i) (reference i))
  represents : ∀ i, U =ᵐ[timeMeasure (cellStart start i.val) (cellStart start i.val + step)]
    fun t => transport view nonempty k i (stateInclusion _ k (reference i t))

theorem cell_subset (start : ℝ) (i : Fin receipts.length) :
    Icc (cellStart start i.val) (cellStart start i.val + step) ⊆
      Icc start (cellStart start receipts.length) := by
  intro t inside
  have lower : start ≤ cellStart start i.val := by
    simpa only [cellStart_zero] using cellStart_mono start (Nat.zero_le i.val)
  have upper : cellStart start i.val + step ≤ cellStart start receipts.length := by
    rw [← cellStart_succ]
    exact cellStart_mono start i.isLt
  exact ⟨lower.trans inside.1, inside.2.trans upper⟩

def energyCost (view : ExecutionView execution) (k : Frequency) (start : ℝ)
    (external : (i : Fin receipts.length) → ℝ → StrongDual ℝ (V (view.positivePoint i) k))
    (i : Fin receipts.length) : ℝ :=
  step * residualCap (view.receipt i).reconstruction (view.parameters i) k ^ 2 +
    loadCharge (view.receipt i).reconstruction (view.parameters i) k (cellStart start i.val) (external i)

def kinematicCost (view : ExecutionView execution) (k : Frequency) (i : Fin receipts.length) : ℝ :=
  step * kinematicCap (view.receipt i).reconstruction (view.parameters i) k

def jumpCost (view : ExecutionView execution) (k : Frequency) (i : Fin receipts.length) : ℝ :=
  jumpCap (view.receipt i).reconstruction (view.parameters i) k

theorem energyCost_nonneg (view : ExecutionView execution) (k : Frequency) (start : ℝ)
    (external : (i : Fin receipts.length) → ℝ → StrongDual ℝ (V (view.positivePoint i) k))
    (i : Fin receipts.length) : 0 ≤ energyCost view k start external i := by
  exact add_nonneg (mul_nonneg (by norm_num [step]) (sq_nonneg _)) (loadCharge_nonneg _ _ _ _ _)

theorem kinematicCost_nonneg (view : ExecutionView execution) (k : Frequency) (i : Fin receipts.length) :
    0 ≤ kinematicCost view k i := by
  exact mul_nonneg (by norm_num [step]) (mul_nonneg (heightScale_pos _ k).le
    (add_nonneg (norm_nonneg _) (mul_nonneg (abs_nonneg _) (qCap_nonneg _))))

theorem cell_post (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (k : Frequency) (start : ℝ)
    (external : (i : Fin receipts.length) → ℝ → StrongDual ℝ (V (view.positivePoint i) k))
    (reference : (i : Fin receipts.length) → ℝ → W (view.positivePoint i) k)
    (U : ℝ → X (view.positivePoint ⟨0, nonempty⟩) k)
    (evidence : CompatiblePrefix view nonempty k start external reference U)
    (i : Fin receipts.length) (t : ℝ) (inside : t ∈ Icc (cellStart start i.val) (cellStart start i.val + step)) :
    ‖U t - prefixCandidate view nonempty k start i t‖ ≤
      Real.sqrt (‖U (cellStart start i.val) - prefixCandidate view nonempty k start i (cellStart start i.val)‖ ^ 2 +
        energyCost view k start external i) + kinematicCost view k i := by
  let T := transport view nonempty k i
  have continuous := T.symm.continuous.comp_continuousOn (evidence.continuous.mono (cell_subset start i))
  have ae : (fun t => T.symm (U t)) =ᵐ[timeMeasure (cellStart start i.val) (cellStart start i.val + step)]
      fun t => stateInclusion (view.positivePoint i) k (reference i t) := by
    filter_upwards [evidence.represents i] with x hx
    rw [hx]
    exact T.symm_apply_apply _
  have result := cell_conservative_comparison (view.receipt i).reconstruction (view.parameters i) k
    (cellStart start i.val) (external i) (reference i) (fun t => T.symm (U t))
    (evidence.load_memLp i) (evidence.reference_memLp i) (evidence.weak i) continuous ae t inside
  have changeNorm (x : ℝ) (source : X (view.positivePoint i) k) :
      ‖T.symm (U x) - source‖ = ‖U x - T source‖ := by
    calc
      _ = ‖T (T.symm (U x) - source)‖ := (T.norm_map _).symm
      _ = _ := by rw [map_sub, T.apply_symm_apply]
  rw [changeNorm, changeNorm] at result
  simpa only [energyCost, kinematicCost, prefixCandidate, T, add_assoc] using result

theorem prefix_jump_bound (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (k : Frequency) (start : ℝ) (i : Fin receipts.length) :
    ‖prefixCandidate view nonempty k start i (cellStart start i.val) - prefixBefore view nonempty k i‖ ≤
      jumpCost view k i := by
  change ‖transport view nonempty k i _ - transport view nonempty k i _‖ ≤ _
  rw [← map_sub, (transport view nonempty k i).norm_map, candidate_start]
  exact jump_bound _ _ _

theorem same_reference_jump {E : Type*} [SeminormedAddCommGroup E] (u before after : E) :
    ‖u - after‖ ≤ ‖u - before‖ + ‖after - before‖ := by
  calc
    _ = ‖(u - before) + (before - after)‖ := by congr 1; abel
    _ ≤ ‖u - before‖ + ‖before - after‖ := norm_add_le _ _
    _ = _ := by rw [norm_sub_rev before after]

theorem cell_pre (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (k : Frequency) (start : ℝ)
    (external : (i : Fin receipts.length) → ℝ → StrongDual ℝ (V (view.positivePoint i) k))
    (reference : (i : Fin receipts.length) → ℝ → W (view.positivePoint i) k)
    (U : ℝ → X (view.positivePoint ⟨0, nonempty⟩) k)
    (evidence : CompatiblePrefix view nonempty k start external reference U)
    (i : Fin receipts.length) (t : ℝ) (inside : t ∈ Icc (cellStart start i.val) (cellStart start i.val + step)) :
    ‖U t - prefixCandidate view nonempty k start i t‖ ≤
      Real.sqrt (‖U (cellStart start i.val) - prefixBefore view nonempty k i‖ ^ 2 +
        energyCost view k start external i) + (kinematicCost view k i + jumpCost view k i) := by
  have jump := prefix_jump_bound view nonempty k start i
  have initial := (same_reference_jump (U (cellStart start i.val))
    (prefixBefore view nonempty k i) (prefixCandidate view nonempty k start i (cellStart start i.val))).trans
      (add_le_add le_rfl jump)
  have nonnegative := jumpCap_nonneg (view.receipt i).reconstruction (view.parameters i) k
  change 0 ≤ jumpCost view k i at nonnegative
  have square := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) nonnegative)).2 initial
  have radius := (Real.sqrt_le_sqrt (add_le_add square le_rfl)).trans
    (FreeSurfaceSourceStateCertificate.radius_add_bound nonnegative (energyCost_nonneg view k start external i))
  have result := (cell_post view nonempty k start external reference U evidence i t inside).trans
    (add_le_add radius le_rfl)
  linarith only [result]

def accumulated {n : ℕ} (cost : Fin n → ℝ) (count : ℕ) : ℝ :=
  ∑ index ∈ Finset.range count, if inside : index < n then cost ⟨index, inside⟩ else 0

theorem accumulated_zero {n : ℕ} (cost : Fin n → ℝ) : accumulated cost 0 = 0 := by
  simp [accumulated]

theorem accumulated_succ {n : ℕ} (cost : Fin n → ℝ) (index : ℕ) (inside : index < n) :
    accumulated cost (index + 1) = accumulated cost index + cost ⟨index, inside⟩ := by
  simp [accumulated, Finset.sum_range_succ, inside]

theorem accumulated_nonneg {n : ℕ} (cost : Fin n → ℝ) (nonnegative : ∀ i, 0 ≤ cost i) (count : ℕ) :
    0 ≤ accumulated cost count := by
  apply Finset.sum_nonneg
  intro index _
  split_ifs with inside
  · exact nonnegative ⟨index, inside⟩
  · exact le_rfl

def linearCost (view : ExecutionView execution) (k : Frequency) (i : Fin receipts.length) : ℝ :=
  kinematicCost view k i + if i.val = 0 then 0 else jumpCost view k i

theorem linearCost_nonneg (view : ExecutionView execution) (k : Frequency) (i : Fin receipts.length) :
    0 ≤ linearCost view k i := by
  exact add_nonneg (kinematicCost_nonneg view k i) (by
    split_ifs
    · exact le_rfl
    · exact jumpCap_nonneg _ _ _)

theorem radius_step (initial firstResidual secondResidual additive : ℝ)
    (firstNonnegative : 0 ≤ firstResidual) (secondNonnegative : 0 ≤ secondResidual)
    (additiveNonnegative : 0 ≤ additive) :
    Real.sqrt ((Real.sqrt (initial ^ 2 + firstResidual) + additive) ^ 2 + secondResidual) ≤
      Real.sqrt (initial ^ 2 + firstResidual + secondResidual) + additive := by
  calc
    _ ≤ Real.sqrt ((Real.sqrt (initial ^ 2 + firstResidual)) ^ 2 + secondResidual) + additive :=
      FreeSurfaceSourceStateCertificate.radius_add_bound additiveNonnegative secondNonnegative
    _ = _ := by rw [Real.sq_sqrt (add_nonneg (sq_nonneg initial) firstNonnegative)]

theorem prefix_post_bound (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (k : Frequency) (start : ℝ)
    (external : (i : Fin receipts.length) → ℝ → StrongDual ℝ (V (view.positivePoint i) k))
    (reference : (i : Fin receipts.length) → ℝ → W (view.positivePoint i) k)
    (U : ℝ → X (view.positivePoint ⟨0, nonempty⟩) k)
    (evidence : CompatiblePrefix view nonempty k start external reference U) :
    ∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
      ‖U t - prefixCandidate view nonempty k start i t‖ ≤
        Real.sqrt (‖U start - prefixCandidate view nonempty k start ⟨0, nonempty⟩ start‖ ^ 2 +
          accumulated (energyCost view k start external) (i.val + 1)) +
            accumulated (linearCost view k) (i.val + 1) := by
  have inductionBound : ∀ index, ∀ inside : index < receipts.length,
      ∀ t ∈ Icc (cellStart start index) (cellStart start index + step),
      ‖U t - prefixCandidate view nonempty k start ⟨index, inside⟩ t‖ ≤
        Real.sqrt (‖U start - prefixCandidate view nonempty k start ⟨0, nonempty⟩ start‖ ^ 2 +
          accumulated (energyCost view k start external) (index + 1)) +
            accumulated (linearCost view k) (index + 1) := by
    intro index
    induction index with
    | zero =>
      intro inside t ht
      have single := cell_post view nonempty k start external reference U evidence ⟨0, inside⟩ t ht
      simpa only [accumulated_succ _ 0 inside, accumulated_zero, cellStart_zero, zero_add,
        linearCost, Fin.val_zero, if_pos rfl, add_zero, ↓reduceIte] using single
    | succ index ih =>
      intro inside t ht
      have previous := ih (by omega) (cellStart start index + step) ⟨by norm_num [step], le_rfl⟩
      have joined := adjacent_join view nonempty k start index inside
      rw [cellStart_succ] at joined
      have current := cell_pre view nonempty k start external reference U evidence ⟨index + 1, inside⟩ t ht
      rw [← joined, cellStart_succ] at current
      have additiveNonnegative := accumulated_nonneg (linearCost view k) (linearCost_nonneg view k) (index + 1)
      have square := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (Real.sqrt_nonneg _) additiveNonnegative)).2 previous
      have radius := (Real.sqrt_le_sqrt (add_le_add square
          (le_refl (energyCost view k start external ⟨index + 1, inside⟩)))).trans
        (radius_step _ _ _ _ (accumulated_nonneg _ (energyCost_nonneg view k start external) _)
          (energyCost_nonneg view k start external ⟨index + 1, inside⟩) additiveNonnegative)
      have combined := current.trans (add_le_add radius le_rfl)
      rw [accumulated_succ _ (index + 1) inside, accumulated_succ _ (index + 1) inside]
      simpa only [linearCost, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, add_assoc] using combined
  intro i t ht
  exact inductionBound i.val i.isLt t ht

theorem prefix_pre_bound (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (k : Frequency) (start : ℝ)
    (external : (i : Fin receipts.length) → ℝ → StrongDual ℝ (V (view.positivePoint i) k))
    (reference : (i : Fin receipts.length) → ℝ → W (view.positivePoint i) k)
    (U : ℝ → X (view.positivePoint ⟨0, nonempty⟩) k)
    (evidence : CompatiblePrefix view nonempty k start external reference U) :
    ∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
      ‖U t - prefixCandidate view nonempty k start i t‖ ≤
        Real.sqrt (‖U start - prefixBefore view nonempty k ⟨0, nonempty⟩‖ ^ 2 +
          accumulated (energyCost view k start external) (i.val + 1)) +
            accumulated (linearCost view k) (i.val + 1) + jumpCost view k ⟨0, nonempty⟩ := by
  intro i t ht
  have jump := prefix_jump_bound view nonempty k start ⟨0, nonempty⟩
  rw [cellStart_zero] at jump
  have initial := (same_reference_jump (U start)
    (prefixBefore view nonempty k ⟨0, nonempty⟩) (prefixCandidate view nonempty k start ⟨0, nonempty⟩ start)).trans
      (add_le_add le_rfl jump)
  have nonnegative := jumpCap_nonneg (view.receipt ⟨0, nonempty⟩).reconstruction (view.parameters ⟨0, nonempty⟩) k
  change 0 ≤ jumpCost view k ⟨0, nonempty⟩ at nonnegative
  have square := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) nonnegative)).2 initial
  have radius := (Real.sqrt_le_sqrt (add_le_add square
      (le_refl (accumulated (energyCost view k start external) (i.val + 1))))).trans
    (FreeSurfaceSourceStateCertificate.radius_add_bound nonnegative
      (accumulated_nonneg _ (energyCost_nonneg view k start external) (i.val + 1)))
  have combined := (prefix_post_bound view nonempty k start external reference U evidence i t ht).trans
    (add_le_add radius le_rfl)
  linarith only [combined]

end Execution
end
end Navier.Semantics.FreeSurfaceModalCandidatePrefix
