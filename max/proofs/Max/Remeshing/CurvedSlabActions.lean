import Max.Remeshing.RetainedBoxActions
import Max.Remeshing.CurvedSlabMetrics

/-! The retained native chart registration integrates a physical curved
intersection. The other intersection contributes a signed omission. -/

namespace Max.CurvedSlabActions

open Aeneas Aeneas.Std Result MaxBoxTransferSource
open MaxBoxTransferSource.transfer Max.BoxTransferConstructor Max.BoxTransferEntities
open Max.MixedPairing Max.MixedPairingAction Max.MixedPairingFixtureBox Max.WindingBoxWork
open Max.RegisteredBoxTransfer Matrix MeasureTheory
open Max.RetainedBoxPhysical (Point currentEmbedding fieldEmbedding reference raw mask)
open Max.RetainedBoxActions (nativeCurrentMap nativeRawFieldMap currentInput)
open Max.CurvedSlabGeometry (chart physicalDomain physicalRetained physicalOmitted current field curl)
open Max.CurvedSlabMetrics (currentMetric volumeMetric fieldMetric)
open Max.MaskedPairing
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

/-- The conductor has one parent. The field parent identifies each pair. -/
inductive FieldParent where
  | lower
  | upper
  deriving DecidableEq

def desiredOwners : List FieldParent := [.lower, .upper]
def storedOwners : List FieldParent := [.lower]

def ownerMultiplicity (owners : List FieldParent) (parent : FieldParent) : ℤ :=
  owners.count parent

def ownerDefect (owners : List FieldParent) (parent : FieldParent) : ℤ :=
  ownerMultiplicity owners parent - ownerMultiplicity desiredOwners parent

theorem desired_owner_once (parent : FieldParent) : ownerMultiplicity desiredOwners parent = 1 := by
  cases parent <;> decide

theorem stored_multiplicities :
    ownerMultiplicity storedOwners .lower = 1 ∧ ownerMultiplicity storedOwners .upper = 0 := by
  decide

theorem stored_defects :
    ownerDefect storedOwners .lower = 0 ∧ ownerDefect storedOwners .upper = -1 := by
  decide


def fieldCell : FieldParent → Set Point
  | .lower => physicalRetained
  | .upper => physicalOmitted

/-- The registered conductor parent meets each field parent in this set. -/
def parentIntersection (parent : FieldParent) : Set Point :=
  physicalDomain ∩ fieldCell parent

theorem lower_intersection : parentIntersection .lower = physicalRetained := by
  apply Set.inter_eq_right.mpr
  change physicalRetained ⊆ physicalDomain
  rw [CurvedSlabGeometry.cell_partition.1]
  exact Set.subset_union_left

theorem upper_intersection : parentIntersection .upper = physicalOmitted := by
  apply Set.inter_eq_right.mpr
  change physicalOmitted ⊆ physicalDomain
  rw [CurvedSlabGeometry.cell_partition.1]
  exact Set.subset_union_right

theorem parent_partition : physicalDomain = parentIntersection .lower ∪ parentIntersection .upper ∧
    Disjoint (parentIntersection .lower) (parentIntersection .upper) := by
  rw [lower_intersection, upper_intersection]
  exact CurvedSlabGeometry.cell_partition

theorem parentIntersection_measurable (parent : FieldParent) :
    MeasurableSet (parentIntersection parent) := by
  cases parent
  · rw [lower_intersection]
    exact CurvedSlabGeometry.physicalRetained_measurable
  · rw [upper_intersection]
    exact CurvedSlabGeometry.physicalOmitted_measurable

/-- The signed count on the actual disjoint parent intersections. -/
def pointDefect (owners : List FieldParent) (p : Point) : ℤ :=
  (parentIntersection .lower).indicator (fun _ => ownerDefect owners .lower) p +
    (parentIntersection .upper).indicator (fun _ => ownerDefect owners .upper) p

theorem stored_defect_indicator (p : Point) :
    pointDefect storedOwners p = (parentIntersection .upper).indicator (fun _ => (-1 : ℤ)) p := by
  simp [pointDefect, stored_defects.1, stored_defects.2]

theorem stored_defect_supported {p : Point} (outside : p ∉ physicalOmitted) :
    pointDefect storedOwners p = 0 := by
  rw [stored_defect_indicator, upper_intersection, Set.indicator_of_notMem outside]

def physicalPairing (s : Set Point) (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) : ℝ :=
  ∫ p in s, ⟪current i p, field e p⟫_ℝ

private theorem pairing_chart (s : Set Point) (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    physicalPairing (chart '' s) i e =
      ∫ p in s, ⟪RetainedBoxPhysical.currentReconstruction i p, RetainedBoxPhysical.fieldReconstruction e p⟫_ℝ := by
  rw [physicalPairing, CurvedSlabGeometry.integral_chart]
  simp_rw [CurvedSlabGeometry.pairing_chart]

theorem full_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    physicalPairing physicalDomain i e = mixed reference i e := by
  rw [physicalDomain, pairing_chart, ← RetainedBoxPhysical.reference_action]

theorem lower_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    physicalPairing (parentIntersection .lower) i e = mixed raw i e := by
  rw [lower_intersection, physicalRetained, pairing_chart, ← RetainedBoxPhysical.raw_action]

theorem upper_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    physicalPairing (parentIntersection .upper) i e = -mixed mask i e := by
  rw [upper_intersection, physicalOmitted, pairing_chart, RetainedBoxPhysical.mask_action]
  rw [masked, ← integral_neg]
  apply setIntegral_congr_fun
  · exact measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)
  · intro p inside
    simp [RetainedBoxPhysical.multiplicity, inside]

def ownedAction (owners : List FieldParent) (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) : ℝ :=
  (ownerMultiplicity owners .lower : ℝ) * physicalPairing (parentIntersection .lower) i e +
    (ownerMultiplicity owners .upper : ℝ) * physicalPairing (parentIntersection .upper) i e

def ledgerAction (owners : List FieldParent) (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) : ℝ :=
  (ownerDefect owners .lower : ℝ) * physicalPairing (parentIntersection .lower) i e +
    (ownerDefect owners .upper : ℝ) * physicalPairing (parentIntersection .upper) i e

theorem desired_ownership_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    ownedAction desiredOwners i e = physicalPairing physicalDomain i e := by
  simp only [ownedAction, desired_owner_once, Int.cast_one, one_mul,
    lower_action, upper_action, full_action, ← sub_eq_add_neg, ← mixed_sub, raw]
  simp

theorem stored_ownership_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    ownedAction storedOwners i e = physicalPairing (parentIntersection .lower) i e := by
  simp [ownedAction, stored_multiplicities.1, stored_multiplicities.2]

theorem ledger_eq_ownership_difference (owners : List FieldParent) (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    ledgerAction owners i e = ownedAction owners i e - ownedAction desiredOwners i e := by
  simp only [ledgerAction, ownedAction, ownerDefect, Int.cast_sub]
  ring

theorem signed_ledger_action (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    ledgerAction storedOwners i e = mixed mask i e := by
  simp [ledgerAction, stored_defects.1, stored_defects.2, upper_action]

/-- The exact ledger of the native selection is the integral of its signed
pointwise multiplicity against the physical fields. -/
theorem signed_ledger_integral (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    ledgerAction storedOwners i e = ∫ p, (pointDefect storedOwners p : ℝ) * ⟪current i p, field e p⟫_ℝ := by
  have density : (fun p => (pointDefect storedOwners p : ℝ) * ⟪current i p, field e p⟫_ℝ) =
      (parentIntersection .upper).indicator (fun p => -⟪current i p, field e p⟫_ℝ) := by
    funext p
    by_cases inside : p ∈ parentIntersection .upper <;> simp [stored_defect_indicator, inside]
  rw [density, integral_indicator (parentIntersection_measurable .upper), integral_neg]
  simp [ledgerAction, stored_defects.1, stored_defects.2, physicalPairing]

/-- The raw coefficient row is taken from the identical successful constructor
and the raw cochain maps of the retained chart cell. -/
theorem raw_native_row (self : BoxTransfer)
    (built : BoxTransfer.new unitAllocation (conductorAxes unitAxis unitAxis unitAxis)
      (fieldAxes unitAxis unitAxis unitAxis) = ok (.Ok self))
    (faceCount : self.faces.length = 6) (edgeCount : self.edges.length = 12) :
    admittedStored self (nativeCurrentMap faceCount) (nativeRawFieldMap edgeCount) = raw := by
  obtain ⟨native, _, _, _, _, _, _, nativeBuilt, _, nativeRow, _⟩ :=
    Max.RetainedBoxActions.omitted_cell_native_actions (-2)#i32 3#i32 0
  have same : self = native :=
    core.result.Result.Ok.inj (Result.ok.inj (built.symm.trans nativeBuilt))
  subst native
  exact nativeRow

/-- The slots used by both native actions are the fluxes and circulations on
the transported retained faces and edges in the constructor's order. -/
theorem retained_native_moments (self : BoxTransfer)
    (built : BoxTransfer.new unitAllocation (conductorAxes unitAxis unitAxis unitAxis)
      (fieldAxes unitAxis unitAxis unitAxis) = ok (.Ok self))
    (faceCount : self.faces.length = 6) (edgeCount : self.edges.length = 12)
    (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    (∀ k : Fin self.faces.length, (nativeCurrentMap faceCount *ᵥ i) k =
      CurvedSlabGeometry.faceFlux 1 (current i)
        (entityIndex (atBox (alloc.vec.Vec.deref self.faces) k.val))) ∧
    (∀ k : Fin self.edges.length, (nativeRawFieldMap edgeCount *ᵥ e) k =
      CurvedSlabGeometry.edgeCirculation (field e)
        (entityIndex (atBox (alloc.vec.Vec.deref self.edges) k.val))) := by
  obtain ⟨faces, edges⟩ := Max.RetainedBoxActions.retained_entity_order self built faceCount edgeCount
  constructor
  · intro k
    rw [faces]
    exact CurvedSlabGeometry.current_embedding_flux i (Fin.cast faceCount k)
  · intro k
    rw [edges]
    exact CurvedSlabGeometry.field_embedding_circulation e (Fin.cast edgeCount k)

theorem native_ownership (self : BoxTransfer)
    (built : BoxTransfer.new unitAllocation (conductorAxes unitAxis unitAxis unitAxis)
      (fieldAxes unitAxis unitAxis unitAxis) = ok (.Ok self))
    (faceCount : self.faces.length = 6) (edgeCount : self.edges.length = 12)
    (i : Fin 1 → ℝ) (e : Fin 2 → ℝ) :
    let stored := admittedStored self (nativeCurrentMap faceCount) (nativeRawFieldMap edgeCount)
    mixed stored i e = physicalPairing (parentIntersection .lower) i e ∧
      mixed (stored - reference) i e = ledgerAction storedOwners i e := by
  dsimp only
  have retained : mixed (admittedStored self (nativeCurrentMap faceCount) (nativeRawFieldMap edgeCount))
      i e = physicalPairing (parentIntersection .lower) i e := by
    rw [raw_native_row self built faceCount edgeCount, lower_action]
  refine ⟨retained, ?_⟩
  rw [mixed_sub, retained, ← full_action, ← stored_ownership_action, ← desired_ownership_action,
    ledger_eq_ownership_difference]

/-- The successful retained registration, physical ownership and both norm
certificates refer to the same decoded matrix and the same omitted patch. -/
theorem retained_native_certificate (self : BoxTransfer)
    (built : BoxTransfer.new unitAllocation (conductorAxes unitAxis unitAxis unitAxis)
      (fieldAxes unitAxis unitAxis unitAxis) = ok (.Ok self))
    (faceCount : self.faces.length = 6) (edgeCount : self.edges.length = 12) :
    let stored := admittedStored self (nativeCurrentMap faceCount) (nativeRawFieldMap edgeCount)
    (∀ (i : Fin 1 → ℝ) (e : Fin 2 → ℝ),
      (∀ k, (nativeCurrentMap faceCount *ᵥ i) k = CurvedSlabGeometry.faceFlux 1 (current i)
        (entityIndex (atBox (alloc.vec.Vec.deref self.faces) k.val))) ∧
      (∀ k, (nativeRawFieldMap edgeCount *ᵥ e) k = CurvedSlabGeometry.edgeCirculation (field e)
        (entityIndex (atBox (alloc.vec.Vec.deref self.edges) k.val)))) ∧
    (∀ i e, mixed stored i e = physicalPairing (parentIntersection .lower) i e ∧
      mixed (stored - reference) i e =
        ∫ p, (pointDefect storedOwners p : ℝ) * ⟪current i p, field e p⟫_ℝ) ∧
    (∀ p, p ∉ physicalOmitted → pointDefect storedOwners p = 0) ∧
    (∀ i, energy currentMetric i = volumeEnergy (volume.restrict physicalDomain) (current i) ∧
      energy CurvedSlabMetrics.restrictedCurrentMetric i =
        volumeEnergy (volume.restrict physicalOmitted) (current i)) ∧
    (∀ e, energy fieldMetric e = graphEnergy (volume.restrict physicalDomain) 1 (field e) (curl e) ∧
      energy volumeMetric e = volumeEnergy (volume.restrict physicalDomain) (field e) ∧
      energy CurvedSlabMetrics.restrictedFieldMetric e =
        volumeEnergy (volume.restrict physicalOmitted) (field e)) ∧
    UniformBound (stored - reference) currentMetric fieldMetric (1071 / 11024) ∧
    UniformBound (stored - reference) currentMetric volumeMetric (333 / 1288) := by
  dsimp only
  have residual : admittedStored self (nativeCurrentMap faceCount) (nativeRawFieldMap edgeCount) -
      reference = mask := by
    rw [raw_native_row self built faceCount edgeCount, raw]
    abel
  refine ⟨retained_native_moments self built faceCount edgeCount, ?_,
    fun _ outside => stored_defect_supported outside, ?_, ?_,
    residual.symm ▸ CurvedSlabMetrics.graph_mask_bound,
    residual.symm ▸ CurvedSlabMetrics.volume_mask_bound⟩
  · intro i e
    obtain ⟨retained, ledger⟩ := native_ownership self built faceCount edgeCount i e
    exact ⟨retained, ledger.trans (signed_ledger_integral i e)⟩
  · intro i
    exact ⟨CurvedSlabMetrics.current_metric_physical i,
      CurvedSlabMetrics.restricted_current_metric_physical i⟩
  · intro e
    exact ⟨CurvedSlabMetrics.field_metric_physical e, CurvedSlabMetrics.volume_metric_physical e,
      CurvedSlabMetrics.restricted_field_metric_physical e⟩

/-- Correctly encoded native inputs run both actions on the same physical
curved pair. The signed residual is determined by its parent ownership. -/
theorem retained_native_actions (self : BoxTransfer)
    (built : BoxTransfer.new unitAllocation (conductorAxes unitAxis unitAxis unitAxis)
      (fieldAxes unitAxis unitAxis unitAxis) = ok (.Ok self))
    (faceCount : self.faces.length = 6) (edgeCount : self.edges.length = 12)
    (fieldSlice currentSlice : Slice I32)
    (fieldShape : fieldSlice.length = self.edges.length) (currentShape : currentSlice.length = self.faces.length)
    (i : Fin 1 → ℝ) (e : Fin 2 → ℝ)
    (currentEncoded : (fun k => (coordinates currentSlice currentShape k : ℝ)) = nativeCurrentMap faceCount *ᵥ i)
    (fieldEncoded : (fun k => (coordinates fieldSlice fieldShape k : ℝ)) = nativeRawFieldMap edgeCount *ᵥ e) :
    (∀ k, (coordinates currentSlice currentShape k : ℝ) =
      CurvedSlabGeometry.faceFlux 1 (current i)
        (entityIndex (atBox (alloc.vec.Vec.deref self.faces) k.val))) ∧
    (∀ k, (coordinates fieldSlice fieldShape k : ℝ) =
      CurvedSlabGeometry.edgeCirculation (field e)
        (entityIndex (atBox (alloc.vec.Vec.deref self.edges) k.val))) ∧
    ∃ (voltage load : alloc.vec.Vec I128)
      (voltageShape : voltage.length = self.faces.length) (loadShape : load.length = self.edges.length),
      BoxTransfer.voltage true self fieldSlice = ok (.Ok voltage) ∧
      BoxTransfer.weak_load true self currentSlice = ok (.Ok load) ∧
      let v : Fin self.faces.length → ℝ := fun k => decode self voltage voltageShape k
      let j : Fin self.edges.length → ℝ := fun k => decode self load loadShape k
      let voltageWork := (nativeCurrentMap faceCount *ᵥ i) ⬝ᵥ v
      let loadWork := j ⬝ᵥ (nativeRawFieldMap edgeCount *ᵥ e)
      let target := physicalPairing physicalDomain i e
      let currentEnergy := volumeEnergy (volume.restrict physicalDomain) (current i)
      let fieldVolume := volumeEnergy (volume.restrict physicalDomain) (field e)
      let fieldGraph := graphEnergy (volume.restrict physicalDomain) 1 (field e) (curl e)
      voltageWork = loadWork ∧
      voltageWork = physicalPairing (parentIntersection .lower) i e ∧
      voltageWork - target = ledgerAction storedOwners i e ∧
      ((voltageWork - target)^2 ≤ (1071 / 11024) * currentEnergy * fieldGraph ∧
        (loadWork - target)^2 ≤ (1071 / 11024) * currentEnergy * fieldGraph) ∧
      ((voltageWork - target)^2 ≤ (333 / 1288) * currentEnergy * fieldVolume ∧
        (loadWork - target)^2 ≤ (333 / 1288) * currentEnergy * fieldVolume) := by
  obtain ⟨moments, pairing, _, currentGrams, fieldGrams, graphCertificate, volumeCertificate⟩ :=
    retained_native_certificate self built faceCount edgeCount
  obtain ⟨physicalFaces, physicalEdges⟩ := moments i e
  obtain ⟨retained, ledger⟩ := pairing i e
  rw [← signed_ledger_integral] at ledger
  refine ⟨fun k => (congrFun currentEncoded k).trans (physicalFaces k),
    fun k => (congrFun fieldEncoded k).trans (physicalEdges k), ?_⟩
  obtain ⟨_, _, voltage, load, voltageShape, loadShape, voltageRun, loadRun, _, _, _, sameWork,
    voltageExecution, checked⟩ :=
    admitted_actions_of_new unitAllocation unitAxis unitAxis unitAxis self built fieldSlice currentSlice
      fieldShape currentShape (nativeCurrentMap faceCount) (nativeRawFieldMap edgeCount) i e
      currentEncoded fieldEncoded reference
  have voltageAction : (nativeCurrentMap faceCount *ᵥ i) ⬝ᵥ
      (fun k => (decode self voltage voltageShape k : ℝ)) =
      mixed (admittedStored self (nativeCurrentMap faceCount) (nativeRawFieldMap edgeCount)) i e :=
    voltageExecution
  have signedWork : (nativeCurrentMap faceCount *ᵥ i) ⬝ᵥ
      (fun k => (decode self voltage voltageShape k : ℝ)) - physicalPairing physicalDomain i e =
      ledgerAction storedOwners i e := by
    rw [voltageAction, full_action, ← mixed_sub]
    exact ledger
  have graphBound := checked currentMetric fieldMetric (1071 / 11024) graphCertificate
  have volumeBound := checked currentMetric volumeMetric (333 / 1288) volumeCertificate
  rw [← full_action, (currentGrams i).1, (fieldGrams e).1] at graphBound
  rw [← full_action, (currentGrams i).1, (fieldGrams e).2.1] at volumeBound
  exact ⟨voltage, load, voltageShape, loadShape, voltageRun, loadRun, sameWork,
    voltageAction.trans retained, signedWork, graphBound, volumeBound⟩

/-- Raw chart circulations of the graph extremizer (135, 103). -/
def sharpFieldInput : Slice I32 :=
  (Array.make 12#usize [(-135)#i32, 0#i32, (-32)#i32, 103#i32, 0#i32, 0#i32,
    0#i32, 0#i32, 0#i32, 0#i32, 135#i32, 135#i32]).to_slice

private theorem sharp_current_encoding {n : Nat} (faceCount : n = 6) :
    (fun k => (coordinates (currentInput (-2)#i32) faceCount.symm k : ℝ)) =
      nativeCurrentMap faceCount *ᵥ ![-2] := by
  subst n
  funext k
  fin_cases k <;> norm_num [coordinates, currentInput, Array.make,
    nativeCurrentMap, currentEmbedding, mulVec, dotProduct]

private theorem sharp_field_encoding {n : Nat} (edgeCount : n = 12) :
    (fun k => (coordinates sharpFieldInput edgeCount.symm k : ℝ)) =
      nativeRawFieldMap edgeCount *ᵥ ![135, 103] := by
  subst n
  funext k
  fin_cases k <;> norm_num [coordinates, sharpFieldInput, Array.make, nativeRawFieldMap,
    fieldEmbedding, mulVec, dotProduct, Fin.sum_univ_two]

/-- A signed native probe attains the physical graph bound on the curved pair. -/
theorem sharp_native_probe :
    ∃ (self : BoxTransfer) (faceCount : self.faces.length = 6) (edgeCount : self.edges.length = 12)
      (voltage load : alloc.vec.Vec I128)
      (voltageShape : voltage.length = self.faces.length) (loadShape : load.length = self.edges.length),
      BoxTransfer.new unitAllocation (conductorAxes unitAxis unitAxis unitAxis)
        (fieldAxes unitAxis unitAxis unitAxis) = ok (.Ok self) ∧ self.denominator.val = 8 ∧
      BoxTransfer.voltage true self sharpFieldInput = ok (.Ok voltage) ∧
      BoxTransfer.weak_load true self (currentInput (-2)#i32) = ok (.Ok load) ∧
      let i : Fin 1 → ℝ := ![-2]
      let e : Fin 2 → ℝ := ![135, 103]
      let v : Fin self.faces.length → ℝ := fun k => decode self voltage voltageShape k
      let j : Fin self.edges.length → ℝ := fun k => decode self load loadShape k
      let voltageWork := (nativeCurrentMap faceCount *ᵥ i) ⬝ᵥ v
      let loadWork := j ⬝ᵥ (nativeRawFieldMap edgeCount *ᵥ e)
      let target := physicalPairing physicalDomain i e
      voltageWork = 32 ∧ loadWork = 32 ∧ target = -206 ∧ ledgerAction storedOwners i e = 238 ∧
      (voltageWork - target)^2 =
        (1071 / 11024) * volumeEnergy (volume.restrict physicalDomain) (current i) *
          graphEnergy (volume.restrict physicalDomain) 1 (field e) (curl e) := by
  obtain ⟨self, built, faceCount, edgeCount, denominator, _⟩ := unitBox
  obtain ⟨_, _, voltage, load, voltageShape, loadShape, voltageRun, loadRun, sameWork,
    voltageWork, _, _, _⟩ :=
    retained_native_actions self built faceCount edgeCount sharpFieldInput (currentInput (-2)#i32)
      edgeCount.symm faceCount.symm ![-2] ![135, 103] (sharp_current_encoding faceCount)
      (sharp_field_encoding edgeCount)
  have retained : physicalPairing (parentIntersection .lower) ![-2] ![135, 103] = 32 := by
    rw [lower_action, RetainedBoxPhysical.raw_eq]
    norm_num [mixed, dotProduct, mulVec, Fin.sum_univ_two]
  have full : physicalPairing physicalDomain ![-2] ![135, 103] = -206 := by
    rw [full_action]
    norm_num [reference, mixed, dotProduct, mulVec, Fin.sum_univ_two]
  have ledger : ledgerAction storedOwners ![-2] ![135, 103] = 238 := by
    norm_num [signed_ledger_action, CurvedSlabMetrics.mask_coordinates]
  have voltageValue := voltageWork.trans retained
  refine ⟨self, faceCount, edgeCount, voltage, load, voltageShape, loadShape, built, denominator,
    voltageRun, loadRun, voltageValue, sameWork.symm.trans voltageValue, full, ledger, ?_⟩
  rw [voltageValue, full, ← CurvedSlabMetrics.current_metric_physical,
    ← CurvedSlabMetrics.field_metric_physical]
  norm_num [CurvedSlabMetrics.current_metric_eq, CurvedSlabMetrics.field_metric_eq]

end

end Max.CurvedSlabActions

/-- info: 'Max.CurvedSlabActions.retained_native_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSlabActions.retained_native_certificate

/-- info: 'Max.CurvedSlabActions.retained_native_actions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSlabActions.retained_native_actions

/-- info: 'Max.CurvedSlabActions.sharp_native_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurvedSlabActions.sharp_native_probe
