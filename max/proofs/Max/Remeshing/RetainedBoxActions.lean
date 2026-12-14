import Max.Remeshing.RetainedBoxPhysical
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The retained-cell native actions with an exact caller-side field projection. -/

namespace Max.RetainedBoxActions

open Aeneas Aeneas.Std Result MaxBoxTransferSource
open MaxBoxTransferSource.transfer Max.BoxTransferConstructor Max.BoxTransferEntities
open Max.MixedPairing Max.MixedPairingAction Max.MixedPairingFixtureBox Max.WindingBoxWork
open Max.RetainedBoxPhysical Max.ProjectedResidual Max.RegisteredBoxTransfer Matrix
open MeasureTheory Max.MaskedPairing
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

/-- The native current map uses the retained face fluxes in constructor order. -/
def nativeCurrentMap {n : Nat} (faceCount : n = 6) : Matrix (Fin n) (Fin 1) ℝ :=
  fun k i => currentEmbedding (Fin.cast faceCount k) i

/-- The raw field map uses retained edge circulations in constructor order. -/
def nativeRawFieldMap {n : Nat} (edgeCount : n = 12) : Matrix (Fin n) (Fin 2) ℝ :=
  fun k i => fieldEmbedding (Fin.cast edgeCount k) i

/-- The native voltage input uses only the retained circulations of the physical
complement. The transpose of this same map tests the returned weak load. -/
def nativeFieldMap {n : Nat} (edgeCount : n = 12) : Matrix (Fin n) (Fin 2) ℝ :=
  nativeRawFieldMap edgeCount * (1 - projector)

/-- The returned face and edge slots identify the physical entities used to
define the retained flux and circulation maps. -/
theorem retained_entity_order (self : BoxTransfer)
    (built : BoxTransfer.new unitAllocation (conductorAxes unitAxis unitAxis unitAxis)
      (fieldAxes unitAxis unitAxis unitAxis) = ok (.Ok self))
    (faceCount : self.faces.length = 6) (edgeCount : self.edges.length = 12) :
    (∀ k : Fin self.faces.length,
      entityIndex (atBox (alloc.vec.Vec.deref self.faces) k.val) = faceEntity (Fin.cast faceCount k)) ∧
    (∀ k : Fin self.edges.length,
      entityIndex (atBox (alloc.vec.Vec.deref self.edges) k.val) = edgeEntity (Fin.cast edgeCount k)) := by
  have construction := construction_of_new unitAllocation unitAxis unitAxis unitAxis self built
    (by rw [U64.max_eq]; decide)
  constructor
  · intro k
    exact Option.some.inj ((entityIndex_atBox _ _ true (Construction.facesOrdered construction) k.val k.isLt).trans
      (face_entity_order (Fin.cast faceCount k)))
  · intro k
    exact Option.some.inj ((entityIndex_atBox _ _ false (Construction.edgesOrdered construction) k.val k.isLt).trans
      (edge_entity_order (Fin.cast edgeCount k)))

/-- These maps are the physical moments at the actual retained registration
slots, including the projected field used by the native calls. -/
theorem retained_native_moments (self : BoxTransfer)
    (built : BoxTransfer.new unitAllocation (conductorAxes unitAxis unitAxis unitAxis)
      (fieldAxes unitAxis unitAxis unitAxis) = ok (.Ok self))
    (faceCount : self.faces.length = 6) (edgeCount : self.edges.length = 12)
    (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    (∀ k : Fin self.faces.length, (nativeCurrentMap faceCount *ᵥ i) k =
      faceFlux 1 (currentReconstruction i) (entityIndex (atBox (alloc.vec.Vec.deref self.faces) k.val))) ∧
    (∀ k : Fin self.edges.length, (nativeFieldMap edgeCount *ᵥ e) k =
      edgeCirculation (fieldReconstruction ((1 - projector) *ᵥ e))
        (entityIndex (atBox (alloc.vec.Vec.deref self.edges) k.val))) := by
  obtain ⟨faces, edges⟩ := retained_entity_order self built faceCount edgeCount
  constructor
  · intro k
    rw [faces]
    exact current_embedding_flux i (Fin.cast faceCount k)
  · intro k
    rw [edges, nativeFieldMap, ← mulVec_mulVec]
    exact field_embedding_circulation ((1 - projector) *ᵥ e) (Fin.cast edgeCount k)

private theorem raw_pullback {n m : Nat} (faceCount : n = 6) (edgeCount : m = 12)
    (matrix : Matrix (Fin n) (Fin m) ℝ)
    (entries : ∀ i j, matrix i j = (unitNumerator i.val j.val : ℝ) / 8) :
    (nativeCurrentMap faceCount)ᵀ * matrix * nativeRawFieldMap edgeCount = raw := by
  subst n
  subst m
  have rows : (nativeCurrentMap rfl)ᵀ * matrix =
      !![1 / 4, 1 / 4, 1 / 4, 1 / 4, 0, 0, 0, 0, 0, 0, 0, 0] := by
    ext i j
    fin_cases i
    fin_cases j <;> norm_num [Matrix.mul_apply, nativeCurrentMap, currentEmbedding,
      entries, unitNumerator, Fin.sum_univ_succ]
  rw [rows, raw_eq]
  ext i j
  fin_cases i
  fin_cases j <;> norm_num [Matrix.mul_apply, nativeRawFieldMap, fieldEmbedding, Fin.sum_univ_succ]

private theorem native_stored_rows (self : BoxTransfer)
    (faceCount : self.faces.length = 6) (edgeCount : self.edges.length = 12)
    (entries : ∀ i j, realBaseline self i j = (unitNumerator i.val j.val : ℝ) / 8) :
    admittedStored self (nativeCurrentMap faceCount) (nativeRawFieldMap edgeCount) = raw ∧
      admittedStored self (nativeCurrentMap faceCount) (nativeFieldMap edgeCount) = ideal := by
  have rawStored := raw_pullback faceCount edgeCount (realBaseline self) entries
  refine ⟨rawStored, ?_⟩
  simp only [admittedStored, nativeFieldMap, ← Matrix.mul_assoc, rawStored, ideal]

private theorem volume_certificate :
    UniformBound (ideal - reference) currentMetric volumeMetric (3 / 16) :=
  (projected_raw_bound_iff reference mask currentMetric volumeMetric projector (3 / 16)
    (by norm_num) current_metric_nonnegative volume_metric_nonnegative projector_idempotent
    projector_volume_adjoint reference_compatible).mpr volume_mask_bound

private theorem graph_certificate :
    UniformBound (ideal - reference) currentMetric fieldMetric (3 / 64) :=
  (projected_raw_bound_iff reference mask currentMetric fieldMetric projector (3 / 64)
    (by norm_num) current_metric_nonnegative field_metric_nonnegative projector_idempotent
    projector_graph_adjoint reference_compatible).mpr graph_mask_bound

/-- The retained current sends a copy of the signed count to each x face. -/
def currentInput (count : I32) : Slice I32 :=
  (Array.make 6#usize [count, count, 0#i32, 0#i32, 0#i32, 0#i32]).to_slice

/-- The exact projection leaves only the two x edges at y=1. Copying their
count realizes the projected input for the full signed word range. -/
def fieldInput (count : I32) : Slice I32 :=
  (Array.make 12#usize [0#i32, 0#i32, count, count, 0#i32, 0#i32,
    0#i32, 0#i32, 0#i32, 0#i32, 0#i32, 0#i32]).to_slice

private def currentCoordinates (c : I32) : Fin 1 → ℝ := ![(c.val : ℝ)]
private def fieldCoordinates (a : ℝ) (b : I32) : Fin 2 → ℝ := ![a, (b.val : ℝ)]

private theorem current_input {n : Nat} (faceCount : n = 6) (c : I32) :
    (fun k => (coordinates (currentInput c) faceCount.symm k : ℝ)) =
      nativeCurrentMap faceCount *ᵥ currentCoordinates c := by
  subst n
  funext k
  fin_cases k <;> norm_num [coordinates, currentInput, currentCoordinates, Array.make,
    nativeCurrentMap, currentEmbedding, mulVec, dotProduct]

private theorem field_input {n : Nat} (edgeCount : n = 12) (a : ℝ) (b : I32) :
    (fun k => (coordinates (fieldInput b) edgeCount.symm k : ℝ)) =
      nativeFieldMap edgeCount *ᵥ fieldCoordinates a b := by
  subst n
  rw [nativeFieldMap, ← mulVec_mulVec, (projector_coordinates _).2]
  funext k
  fin_cases k <;> norm_num [coordinates, fieldInput, fieldCoordinates, Array.make,
    nativeRawFieldMap, fieldEmbedding, mulVec, dotProduct, Fin.sum_univ_two]

private def realDecode (self : BoxTransfer) (output : alloc.vec.Vec I128) {n : Nat}
    (shape : output.length = n) (k : Fin n) : ℝ :=
  (decode self output shape k : ℝ)

private theorem ideal_voltage (e : Fin 2 → ℝ) : ideal *ᵥ e = ![e 1 / 2] := by
  rw [ideal_eq]
  funext k
  fin_cases k
  simp [mulVec, dotProduct, Fin.sum_univ_two, div_eq_mul_inv, mul_comm]

private theorem ideal_load (i : Fin 1 → ℝ) : idealᵀ *ᵥ i = ![0, i 0 / 2] := by
  rw [ideal_eq]
  funext k
  fin_cases k <;> simp [mulVec, dotProduct, div_eq_mul_inv, mul_comm]

private theorem ideal_work (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) : mixed ideal i e = i 0 * e 1 / 2 := by
  simp [mixed, ideal_voltage, dotProduct, mul_div_assoc]

private theorem full_work (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) : mixed reference i e = i 0 * e 1 := by
  simp [reference, mixed, mulVec, dotProduct, Fin.sum_univ_two]

/-- The omitted cell and the exact caller-side projection determine the actual
pulled-back native row. Both actions use that row with the two full physical norms. -/
theorem omitted_cell_native_actions (c b : I32) (a : ℝ) :
    ∃ (self : BoxTransfer) (faceCount : self.faces.length = 6) (edgeCount : self.edges.length = 12)
      (voltage load : alloc.vec.Vec I128)
      (voltageShape : voltage.length = self.faces.length) (loadShape : load.length = self.edges.length),
      BoxTransfer.new unitAllocation (conductorAxes unitAxis unitAxis unitAxis)
        (fieldAxes unitAxis unitAxis unitAxis) = ok (.Ok self) ∧
      self.denominator.val = 8 ∧
      admittedStored self (nativeCurrentMap faceCount) (nativeRawFieldMap edgeCount) = reference + mask ∧
      admittedStored self (nativeCurrentMap faceCount) (nativeFieldMap edgeCount) = ideal ∧
      BoxTransfer.voltage true self (fieldInput b) = ok (.Ok voltage) ∧
      BoxTransfer.weak_load true self (currentInput c) = ok (.Ok load) ∧
      let i := currentCoordinates c
      let e := fieldCoordinates a b
      let v := realDecode self voltage voltageShape
      let j := realDecode self load loadShape
      let voltageWork := (nativeCurrentMap faceCount *ᵥ i) ⬝ᵥ v
      let loadWork := j ⬝ᵥ (nativeFieldMap edgeCount *ᵥ e)
      let target := ∫ p in domain, ⟪currentReconstruction i p, fieldReconstruction e p⟫_ℝ
      let currentEnergy := volumeEnergy (volume.restrict domain) (currentReconstruction i)
      let fieldVolume := volumeEnergy (volume.restrict domain) (fieldReconstruction e)
      let fieldGraph := graphEnergy (volume.restrict domain) 1 (fieldReconstruction e) (curlReconstruction e)
      (nativeCurrentMap faceCount)ᵀ *ᵥ v = ![(b.val : ℝ) / 2] ∧
      (nativeFieldMap edgeCount)ᵀ *ᵥ j = ![0, (c.val : ℝ) / 2] ∧
      voltageWork = loadWork ∧ voltageWork = (c.val : ℝ) * (b.val : ℝ) / 2 ∧
      target = (c.val : ℝ) * (b.val : ℝ) ∧
      ((voltageWork - target)^2 ≤ (3 / 64) * currentEnergy * fieldGraph ∧
        (loadWork - target)^2 ≤ (3 / 64) * currentEnergy * fieldGraph) ∧
      ((voltageWork - target)^2 ≤ (3 / 16) * currentEnergy * fieldVolume ∧
        (loadWork - target)^2 ≤ (3 / 16) * currentEnergy * fieldVolume) := by
  obtain ⟨self, built, faceCount, edgeCount, denominator, entries⟩ := unitBox
  obtain ⟨rawStored, stored⟩ := native_stored_rows self faceCount edgeCount entries
  obtain ⟨_, _, voltage, load, voltageShape, loadShape, voltageRun, loadRun, _,
    voltageReadout, loadReadout, sameWork, exactWork, check⟩ :=
    admitted_actions_of_new unitAllocation unitAxis unitAxis unitAxis self built
      (fieldInput b) (currentInput c) edgeCount.symm faceCount.symm
      (nativeCurrentMap faceCount) (nativeFieldMap edgeCount) (currentCoordinates c) (fieldCoordinates a b)
      (current_input faceCount c) (field_input edgeCount a b) reference
  rw [stored, ideal_voltage] at voltageReadout
  rw [stored, ideal_load] at loadReadout
  rw [stored, ideal_work] at exactWork
  rw [stored] at check
  refine ⟨self, faceCount, edgeCount, voltage, load, voltageShape, loadShape, built, denominator,
    rawStored, stored, voltageRun, loadRun, voltageReadout, loadReadout, sameWork, exactWork, ?_, ?_, ?_⟩
  · rw [← reference_action, full_work]
    rfl
  · rw [← reference_action, ← current_metric_physical, ← field_metric_physical]
    exact check currentMetric fieldMetric (3 / 64) graph_certificate
  · rw [← reference_action, ← current_metric_physical, ← volume_metric_physical]
    exact check currentMetric volumeMetric (3 / 16) volume_certificate

/-- The native regression uses current count `-2` and complementary field
count `3`. Both actions attain the physical volume and graph error bounds. -/
theorem omitted_cell_native_signed_probe :
    ∃ (self : BoxTransfer) (faceCount : self.faces.length = 6) (edgeCount : self.edges.length = 12)
      (voltage load : alloc.vec.Vec I128)
      (voltageShape : voltage.length = self.faces.length) (loadShape : load.length = self.edges.length),
      BoxTransfer.new unitAllocation (conductorAxes unitAxis unitAxis unitAxis)
        (fieldAxes unitAxis unitAxis unitAxis) = ok (.Ok self) ∧
      self.denominator.val = 8 ∧
      BoxTransfer.voltage true self (fieldInput 3#i32) = ok (.Ok voltage) ∧
      BoxTransfer.weak_load true self (currentInput (-2)#i32) = ok (.Ok load) ∧
      let i : Fin 1 → ℝ := ![-2]
      let e : Fin 2 → ℝ := ![0, 3]
      let v := realDecode self voltage voltageShape
      let j := realDecode self load loadShape
      let voltageWork := (nativeCurrentMap faceCount *ᵥ i) ⬝ᵥ v
      let loadWork := j ⬝ᵥ (nativeFieldMap edgeCount *ᵥ e)
      let target := ∫ p in domain, ⟪currentReconstruction i p, fieldReconstruction e p⟫_ℝ
      let currentEnergy := volumeEnergy (volume.restrict domain) (currentReconstruction i)
      let fieldVolume := volumeEnergy (volume.restrict domain) (fieldReconstruction e)
      let fieldGraph := graphEnergy (volume.restrict domain) 1 (fieldReconstruction e) (curlReconstruction e)
      (nativeCurrentMap faceCount)ᵀ *ᵥ v = ![3 / 2] ∧
      (nativeFieldMap edgeCount)ᵀ *ᵥ j = ![0, -1] ∧
      voltageWork = -3 ∧ loadWork = -3 ∧ target = -6 ∧
      (voltageWork - target)^2 = (3 / 64) * currentEnergy * fieldGraph ∧
      (loadWork - target)^2 = (3 / 16) * currentEnergy * fieldVolume := by
  obtain ⟨self, faceCount, edgeCount, voltage, load, voltageShape, loadShape, built, denominator,
    _, _, voltageRun, loadRun, voltageReadout, loadReadout, sameWork, work, target, _, _⟩ :=
    omitted_cell_native_actions (-2)#i32 3#i32 0
  have iEq : currentCoordinates (-2)#i32 = ![-2] := by norm_num [currentCoordinates]
  have eEq : fieldCoordinates 0 3#i32 = ![0, 3] := by norm_num [fieldCoordinates]
  rw [iEq, eEq] at sameWork target
  rw [iEq] at work
  norm_num at voltageReadout loadReadout work target
  have loadWork := sameWork.symm.trans work
  refine ⟨self, faceCount, edgeCount, voltage, load, voltageShape, loadShape, built, denominator,
    voltageRun, loadRun, voltageReadout, loadReadout, work, loadWork, target, ?_, ?_⟩
  · rw [work, target, ← current_metric_physical, ← field_metric_physical, current_metric_eq, field_metric_eq]
    norm_num
  · rw [loadWork, target, ← current_metric_physical, ← volume_metric_physical, current_metric_eq, volume_metric_eq]
    norm_num

end

end Max.RetainedBoxActions

/-- info: 'Max.RetainedBoxActions.omitted_cell_native_actions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RetainedBoxActions.omitted_cell_native_actions

/-- info: 'Max.RetainedBoxActions.omitted_cell_native_signed_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RetainedBoxActions.omitted_cell_native_signed_probe
