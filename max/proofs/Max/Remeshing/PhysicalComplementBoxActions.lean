import Max.Remeshing.PhysicalComplement
import Max.Remeshing.RetainedBoxActions

/-! The two full-domain mass perturbations share a diagonal defect and have
opposite cross terms. On the retained slab, each field map encodes voltage
inputs and its transpose pulls back the decoded weak load. -/

namespace Max.PhysicalComplementBoxActions

open Aeneas Aeneas.Std Result MaxBoxTransferSource
open MaxBoxTransferSource.transfer Max.BoxTransferConstructor
open Max.MixedPairing Max.MixedPairingAction Max.MixedPairingFixtureBox Max.WindingBoxWork
open Max.RetainedBoxPhysical Max.ProjectedResidual Max.PhysicalComplement Matrix
open MeasureTheory Max.MaskedPairing
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

/-- The two fixtures have the same mass defect size and opposite signs. -/
def perturbationSign : Bool → ℝ
  | true => 1
  | false => -1

def quadratureMass (positive : Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![4 / 3, -(4 / 3) * perturbationSign positive;
     -(4 / 3) * perturbationSign positive, 2]

def quadratureProjector (positive : Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, -perturbationSign positive; 0, 0]

theorem quadrature_mass_positive (positive : Bool) :
    (quadratureMass positive)ᵀ = quadratureMass positive ∧
      ∀ e : Fin 2 → ℝ, e ≠ 0 → 0 < energy (quadratureMass positive) e := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro e nonzero
    have squares : energy (quadratureMass positive) e =
        (4 / 3) * (e 0 - perturbationSign positive * e 1) ^ 2 + (2 / 3) * (e 1) ^ 2 := by
      cases positive <;>
        norm_num [quadratureMass, perturbationSign, mixed, dotProduct, mulVec, Fin.sum_univ_two] <;> ring
    rw [squares]
    by_cases second : e 1 = 0
    · have first : e 0 ≠ 0 := by
        intro first
        apply nonzero
        funext k
        fin_cases k <;> simp [first, second]
      simp only [second, mul_zero, sub_zero, zero_pow (by decide : (2 : Nat) ≠ 0), add_zero]
      positivity
    · positivity

private theorem same_gradient (positive : Bool) :
    projector * quadratureProjector positive = quadratureProjector positive ∧
      quadratureProjector positive * projector = projector := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [projector, quadratureProjector, Matrix.mul_apply, Fin.sum_univ_two]

private theorem quadrature_adjoint (positive : Bool) :
    (quadratureProjector positive)ᵀ * quadratureMass positive =
      quadratureMass positive * quadratureProjector positive := by
  ext i j
  cases positive <;> fin_cases i <;> fin_cases j <;>
    norm_num [quadratureProjector, quadratureMass, perturbationSign, Matrix.mul_apply, Fin.sum_univ_two]

private theorem gradient_coercivity (positive : Bool) :
    EnergyLe ((1 : ℝ) • (projectorᵀ * volumeMetric * projector))
      (projectorᵀ * quadratureMass positive * projector) := by
  have equality : projectorᵀ * quadratureMass positive * projector =
      projectorᵀ * volumeMetric * projector := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [quadratureMass, projector, volumeMetric, Matrix.mul_apply, Fin.sum_univ_two]
  rw [one_smul, equality]
  intro e
  exact le_rfl

private theorem cross_bound (positive : Bool) :
    UniformBound (projectorᵀ * (quadratureMass positive - volumeMetric) * (1 - projector))
      (projectorᵀ * volumeMetric * projector)
      ((1 - projector)ᵀ * fieldMetric * (1 - projector)) (1 / 2) := by
  have cross : projectorᵀ * (quadratureMass positive - volumeMetric) * (1 - projector) =
      !![0, -(4 / 3) * perturbationSign positive; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [quadratureMass, projector, volumeMetric, Matrix.mul_apply, Fin.sum_univ_two]
  have gradientMetric : projectorᵀ * volumeMetric * projector =
      !![4 / 3, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [projector, volumeMetric, Matrix.mul_apply, Fin.sum_univ_two]
  have complementMetric : (1 - projector)ᵀ * fieldMetric * (1 - projector) =
      !![0, 0; 0, 8 / 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [projector, fieldMetric, Matrix.mul_apply, Fin.sum_univ_two]
  rw [cross, gradientMetric, complementMetric]
  intro g w
  cases positive <;> norm_num [perturbationSign, mixed, dotProduct, mulVec, Fin.sum_univ_two] <;>
    ring_nf <;> exact le_rfl

private theorem gradient_mask_bound :
    ComponentBound mask currentMetric volumeMetric projector (3 / 32) := by
  apply (component_bound_iff _ _ _ _ _).mpr
  intro i e
  rw [(projector_coordinates e).1, mask, current_metric_eq, volume_metric_eq]
  norm_num [mixed, dotProduct, mulVec, Fin.sum_univ_two]
  ring_nf
  exact le_rfl

/-- The graph-relative squared cross bound is one half and the gradient
coercivity is one. The omitted-cell gradient sensitivity contributes 3/32. -/
theorem projection_debit (positive : Bool) :
    let projectionTerm := (reference + mask) *
      ((1 - quadratureProjector positive) - (1 - projector))
    ComponentBound projectionTerm currentMetric fieldMetric (1 - projector) (3 / 64) ∧
      projectionTerm * projector = 0 := by
  obtain ⟨physicalFixes, appliedFixes⟩ := same_gradient positive
  have checked := storage_projection_error_bound reference mask currentMetric fieldMetric volumeMetric
    (quadratureMass positive) projector (quadratureProjector positive) 1 (1 / 2) (3 / 32)
    physicalFixes appliedFixes projector_volume_adjoint (quadrature_adjoint positive)
    current_metric_nonnegative volume_metric_nonnegative field_metric_nonnegative
    (by norm_num) (by norm_num) (by norm_num) (gradient_coercivity positive)
    (cross_bound positive) reference_compatible gradient_mask_bound
  norm_num at checked ⊢
  exact checked

def projectedRow (positive : Bool) : Matrix (Fin 1) (Fin 2) ℝ :=
  raw * (1 - quadratureProjector positive)

theorem projected_graph_bound (positive : Bool) :
    UniformBound (projectedRow positive - reference) currentMetric fieldMetric (3 / 16) := by
  have storageIdentity : projectedRow positive - (reference + mask) * (1 - projector) =
      (reference + mask) * ((1 - quadratureProjector positive) - (1 - projector)) := by
    simp only [projectedRow, raw, Matrix.mul_sub]
  obtain ⟨debit, zeroGradient⟩ := projection_debit positive
  let cap := Real.sqrt (3 / 64)
  have capNonnegative : 0 ≤ cap := Real.sqrt_nonneg _
  have capSquared : cap ^ 2 = 3 / 64 := Real.sq_sqrt (by norm_num)
  have maskBound : ComponentBound mask currentMetric fieldMetric (1 - projector) (cap ^ 2) := by
    rw [capSquared]
    exact graph_mask_bound
  have storageBound : ComponentBound (projectedRow positive - (reference + mask) * (1 - projector))
      currentMetric fieldMetric (1 - projector) (cap ^ 2) := by
    rw [capSquared, storageIdentity]
    exact debit
  have leakageBound : ComponentBound (projectedRow positive - (reference + mask) * (1 - projector))
      currentMetric fieldMetric projector (0 ^ 2) := by
    unfold ComponentBound
    rw [storageIdentity, zeroGradient]
    intro i e
    simp [mixed]
  have checked := stored_projected_raw_bound (projectedRow positive) reference mask currentMetric
    fieldMetric projector cap cap 0 current_metric_nonnegative field_metric_nonnegative
    projector_idempotent projector_graph_adjoint reference_compatible capNonnegative capNonnegative
    (by norm_num) maskBound storageBound leakageBound
  have budget : (cap + cap) ^ 2 + (0 : ℝ) ^ 2 = 3 / 16 := by nlinarith only [capSquared]
  simpa only [budget] using checked

open Max.RetainedBoxActions (nativeCurrentMap nativeRawFieldMap currentInput)

/-- The same embedding is applied before voltage and transposed after weak load. -/
def appliedFieldMap {n : Nat} (edgeCount : n = 12) (positive : Bool) :
    Matrix (Fin n) (Fin 2) ℝ :=
  nativeRawFieldMap edgeCount * (1 - quadratureProjector positive)

/-- Retained edge circulations of the two perturbed complements of the probe. -/
def fieldInput : Bool → Slice I32
  | true => (Array.make 12#usize [(-3)#i32, 0#i32, 0#i32, 3#i32, 0#i32, 0#i32,
      0#i32, 0#i32, 0#i32, 0#i32, 3#i32, 3#i32]).to_slice
  | false => (Array.make 12#usize [3#i32, 0#i32, 6#i32, 3#i32, 0#i32, 0#i32,
      0#i32, 0#i32, 0#i32, 0#i32, (-3)#i32, (-3)#i32]).to_slice

private theorem current_encoding {n : Nat} (faceCount : n = 6) :
    (fun k => (coordinates (currentInput (-2)#i32) faceCount.symm k : ℝ)) =
      nativeCurrentMap faceCount *ᵥ ![-2] := by
  subst n
  funext k
  fin_cases k <;> norm_num [coordinates, currentInput, Array.make,
    nativeCurrentMap, currentEmbedding, mulVec, dotProduct]

private theorem field_encoding {n : Nat} (edgeCount : n = 12) (positive : Bool)
    (shape : (fieldInput positive).length = n) :
    (fun k => (coordinates (fieldInput positive) shape k : ℝ)) =
      appliedFieldMap edgeCount positive *ᵥ ![0, 3] := by
  subst n
  rw [appliedFieldMap, ← mulVec_mulVec]
  cases positive <;> funext k <;> fin_cases k <;>
    norm_num [coordinates, fieldInput, Array.make, nativeRawFieldMap, fieldEmbedding,
      quadratureProjector, perturbationSign, mulVec, dotProduct, Fin.sum_univ_two]

private theorem projected_row_eq (positive : Bool) :
    projectedRow positive = !![0, (1 - perturbationSign positive) / 2] := by
  rw [projectedRow, raw_eq]
  ext i j
  fin_cases i
  fin_cases j <;> norm_num [quadratureProjector, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The two signs use exact native arithmetic. The positive sign reaches the
combined graph bound, and the negative sign cancels the omitted-cell error. -/
theorem paired_native_actions (positive : Bool) :
    ∃ (self : BoxTransfer) (faceCount : self.faces.length = 6) (edgeCount : self.edges.length = 12)
      (voltage load : alloc.vec.Vec I128)
      (voltageShape : voltage.length = self.faces.length) (loadShape : load.length = self.edges.length),
      BoxTransfer.new unitAllocation (conductorAxes unitAxis unitAxis unitAxis)
        (fieldAxes unitAxis unitAxis unitAxis) = ok (.Ok self) ∧
      self.denominator.val = 8 ∧
      admittedStored self (nativeCurrentMap faceCount) (appliedFieldMap edgeCount positive) =
        projectedRow positive ∧
      BoxTransfer.voltage true self (fieldInput positive) = ok (.Ok voltage) ∧
      BoxTransfer.weak_load true self (currentInput (-2)#i32) = ok (.Ok load) ∧
      let i : Fin 1 → ℝ := ![-2]
      let e : Fin 2 → ℝ := ![0, 3]
      let v : Fin self.faces.length → ℝ := fun k => decode self voltage voltageShape k
      let j : Fin self.edges.length → ℝ := fun k => decode self load loadShape k
      let voltageWork := (nativeCurrentMap faceCount *ᵥ i) ⬝ᵥ v
      let loadWork := j ⬝ᵥ (appliedFieldMap edgeCount positive *ᵥ e)
      let target := ∫ p in domain, ⟪currentReconstruction i p, fieldReconstruction e p⟫_ℝ
      let currentEnergy := volumeEnergy (volume.restrict domain) (currentReconstruction i)
      let fieldGraph := graphEnergy (volume.restrict domain) 1 (fieldReconstruction e) (curlReconstruction e)
      voltageWork = (if positive then 0 else -6) ∧ loadWork = (if positive then 0 else -6) ∧
      target = -6 ∧
      (voltageWork - target)^2 = (if positive then 3 / 16 else 0) * currentEnergy * fieldGraph ∧
      ((voltageWork - target)^2 ≤ (3 / 16) * currentEnergy * fieldGraph ∧
        (loadWork - target)^2 ≤ (3 / 16) * currentEnergy * fieldGraph) := by
  obtain ⟨self, faceCount, edgeCount, _, _, _, _, built, denominator, rawStored, _⟩ :=
    Max.RetainedBoxActions.omitted_cell_native_actions (-2)#i32 3#i32 0
  have rawRow : (nativeCurrentMap faceCount)ᵀ * realBaseline self * nativeRawFieldMap edgeCount =
      raw := rawStored
  have storedRow : admittedStored self (nativeCurrentMap faceCount) (appliedFieldMap edgeCount positive) =
      projectedRow positive := by
    simp only [admittedStored, appliedFieldMap, ← Matrix.mul_assoc, rawRow, projectedRow]
  have fieldShape : (fieldInput positive).length = self.edges.length := by
    cases positive <;> exact edgeCount.symm
  obtain ⟨_, _, voltage, load, voltageShape, loadShape, voltageRun, loadRun, _, _, _, sameWork,
    voltageWork, checked⟩ :=
    admitted_actions_of_new unitAllocation unitAxis unitAxis unitAxis self built
      (fieldInput positive) (currentInput (-2)#i32) fieldShape faceCount.symm
      (nativeCurrentMap faceCount) (appliedFieldMap edgeCount positive) ![-2] ![0, 3]
      (current_encoding faceCount) (field_encoding edgeCount positive fieldShape) reference
  have algebraicWork : mixed (projectedRow positive) (![-2] : Fin 1 → ℝ) (![0, 3] : Fin 2 → ℝ) =
      if positive then 0 else -6 := by
    cases positive <;>
      norm_num [projected_row_eq, perturbationSign, mixed, dotProduct, mulVec, Fin.sum_univ_two]
  have target : (∫ p in domain, ⟪currentReconstruction ![-2] p, fieldReconstruction ![0, 3] p⟫_ℝ) =
      -6 := by
    rw [← reference_action]
    norm_num [reference, mixed, dotProduct, mulVec, Fin.sum_univ_two]
  rw [storedRow, algebraicWork] at voltageWork
  have loadWork := sameWork.symm.trans voltageWork
  have graphBound := checked currentMetric fieldMetric (3 / 16) (by
    rw [storedRow]
    exact projected_graph_bound positive)
  rw [reference_action, current_metric_physical, field_metric_physical] at graphBound
  refine ⟨self, faceCount, edgeCount, voltage, load, voltageShape, loadShape, built, denominator,
    storedRow, voltageRun, loadRun, voltageWork, loadWork, target, ?_, graphBound⟩
  change (nativeCurrentMap faceCount *ᵥ ![-2]) ⬝ᵥ
    (fun k => (decode self voltage voltageShape k : ℝ)) =
      (if positive then 0 else -6) at voltageWork
  rw [voltageWork, target, ← current_metric_physical, ← field_metric_physical,
    current_metric_eq, field_metric_eq]
  cases positive <;> norm_num

end

end Max.PhysicalComplementBoxActions

/-- info: 'Max.PhysicalComplementBoxActions.projection_debit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PhysicalComplementBoxActions.projection_debit

/-- info: 'Max.PhysicalComplementBoxActions.paired_native_actions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PhysicalComplementBoxActions.paired_native_actions
