import Max.Frontiers.MixedPairingFixtureBox
import Max.Frontiers.MixedPairingFixtureGram
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Both native actions on the same unit box, with sharp certified error. -/

namespace Max.MixedPairingActionFixture

open Aeneas Aeneas.Std Result MaxBoxTransferSource
open MaxBoxTransferSource.transfer Max.BoxTransferConstructor
open Max.MixedPairing Max.MixedPairingAction Max.MixedPairingFixtureBox Max.WindingBoxWork Matrix
open scoped BigOperators

set_option autoImplicit false

def probeField : Slice I32 :=
  (Array.make 12#usize [0#i32, 0#i32, 2#i32, 0#i32, 0#i32, 0#i32,
    0#i32, 0#i32, 0#i32, 0#i32, 0#i32, 0#i32]).to_slice

def probeCurrent : Slice I32 :=
  (Array.make 6#usize [0#i32, (-3)#i32, 0#i32, 0#i32, 0#i32, 0#i32]).to_slice

/-- The reference gives axis-aligned pairs a weight of one eighth, except
for the designated face and edge pair, which has twice that weight. -/
noncomputable def reference {faces edges : Nat} : Matrix (Fin faces) (Fin edges) ℝ :=
  fun row col =>
    if row.val = 1 ∧ col.val = 2 then 1 / 4
    else if row.val / 2 = col.val / 4 then 1 / 8 else 0

private def realCoordinates (input : Slice I32) {n : Nat}
    (shape : input.length = n) (k : Fin n) : ℝ :=
  (coordinates input shape k : ℝ)

private def realDecode (self : BoxTransfer) (output : alloc.vec.Vec I128) {n : Nat}
    (shape : output.length = n) (k : Fin n) : ℝ :=
  (decode self output shape k : ℝ)

private theorem field_coordinates {edges : Nat} (count : edges = 12) :
    realCoordinates probeField count.symm = Pi.single (Fin.cast count.symm (2 : Fin 12)) 2 := by
  subst edges
  funext k
  fin_cases k <;> norm_num [realCoordinates, coordinates, probeField, Pi.single_apply,
    Fin.ext_iff, Array.make]

private theorem current_coordinates {faces : Nat} (count : faces = 6) :
    realCoordinates probeCurrent count.symm = Pi.single (Fin.cast count.symm (1 : Fin 6)) (-3) := by
  subst faces
  funext k
  fin_cases k <;> norm_num [realCoordinates, coordinates, probeCurrent, Pi.single_apply,
    Fin.ext_iff, Array.make]

private theorem shaped_certificate {faces edges : Nat} (faceCount : faces = 6)
    (edgeCount : edges = 12) :
    ∃ (pieces : Fin 1 → Piece (Fin faces) (Fin edges) ℝ)
      (actual : Fin 1 → Matrix (Fin faces) (Fin edges) ℝ),
      Certificate pieces 1 1 (1 / 8) (1 / 8) ∧
      (∀ p, Enclosed (pieces p) (actual p)) ∧
      ∀ row col, (∑ p, actual p) row col = if row.val = 1 ∧ col.val = 2 then -(1 / 8) else 0 := by
  subst faces
  subst edges
  refine ⟨MixedPairingFixtureGram.pieces, MixedPairingFixtureGram.actual,
    MixedPairingFixtureGram.certificate, MixedPairingFixtureGram.enclosed, ?_⟩
  intro row col
  rw [MixedPairingFixtureGram.actual_sum]
  simp [MixedPairingFixtureGram.residual, Fin.ext_iff]

/-- The same returned transfer produces both signed contractions. The
selected current and field attain the certified squared error bound. -/
theorem unit_cube_actions :
    ∃ (self : BoxTransfer) (faceCount : self.faces.length = 6) (edgeCount : self.edges.length = 12)
      (voltage load : alloc.vec.Vec I128)
      (voltageShape : voltage.length = self.faces.length) (loadShape : load.length = self.edges.length),
      BoxTransfer.new unitAllocation (conductorAxes unitAxis unitAxis unitAxis)
        (fieldAxes unitAxis unitAxis unitAxis) = ok (.Ok self) ∧
      self.denominator.val = 8 ∧
      (∀ row col, realBaseline self row col = (unitNumerator row.val col.val : ℝ) / 8) ∧
      BoxTransfer.voltage true self probeField = ok (.Ok voltage) ∧
      BoxTransfer.weak_load true self probeCurrent = ok (.Ok load) ∧
      let e := realCoordinates probeField edgeCount.symm
      let i := realCoordinates probeCurrent faceCount.symm
      let v := realDecode self voltage voltageShape
      let j := realDecode self load loadShape
      v = (fun row => if row.val < 2 then 1 / 4 else 0) ∧
      j = (fun col => if col.val < 4 then -(3 / 8) else 0) ∧
      i ⬝ᵥ v = j ⬝ᵥ e ∧
      i ⬝ᵥ v = -(3 / 4) ∧
      mixed reference i e = -(3 / 2) ∧
      energy 1 i = 9 ∧ energy 1 e = 4 ∧
      (i ⬝ᵥ v - mixed reference i e)^2 ≤ (1 / 64) * energy 1 i * energy 1 e ∧
      (i ⬝ᵥ v - mixed reference i e)^2 = 9 / 16 ∧
      (i ⬝ᵥ v - mixed reference i e)^2 = (1 / 64) * energy 1 i * energy 1 e := by
  obtain ⟨self, built, faceCount, edgeCount, denominator, stored⟩ := unitBox
  obtain ⟨pieces, actual, cert, enclosed, residual⟩ := shaped_certificate faceCount edgeCount
  have complete : (∑ p, actual p) = realBaseline self - reference := by
    ext row col
    rw [residual, Matrix.sub_apply, stored]
    by_cases selected : row.val = 1 ∧ col.val = 2
    · obtain ⟨rowOne, colTwo⟩ := selected
      norm_num [reference, unitNumerator, rowOne, colTwo]
    · by_cases sameAxis : row.val / 2 = col.val / 4 <;>
        norm_num [reference, unitNumerator, selected, sameAxis]
  obtain ⟨voltage, load, voltageShape, loadShape, voltageRun, loadRun, _,
    voltageFormula, loadFormula, equalWork, bound⟩ :=
    actions_of_certificate unitAllocation unitAxis unitAxis unitAxis self built
      probeField probeCurrent edgeCount.symm faceCount.symm reference 1 1 1 1
      pieces actual (1 / 8) (1 / 8) cert enclosed (fun _ => le_rfl) (fun _ => le_rfl) complete
  let e := realCoordinates probeField edgeCount.symm
  let i := realCoordinates probeCurrent faceCount.symm
  let v := realDecode self voltage voltageShape
  let j := realDecode self load loadShape
  change v = realBaseline self *ᵥ e at voltageFormula
  change j = (realBaseline self)ᵀ *ᵥ i at loadFormula
  change (i ⬝ᵥ v - mixed reference i e)^2 ≤
    (1 / 8) * (1 / 8) * energy 1 i * energy 1 e at bound
  have eSingle : e = Pi.single (Fin.cast edgeCount.symm (2 : Fin 12)) 2 :=
    field_coordinates edgeCount
  have iSingle : i = Pi.single (Fin.cast faceCount.symm (1 : Fin 6)) (-3) :=
    current_coordinates faceCount
  have voltageValues : v = (fun row => if row.val < 2 then 1 / 4 else 0) := by
    rw [voltageFormula, eSingle]
    funext row
    change (realBaseline self row ⬝ᵥ Pi.single _ _) = _
    rw [dotProduct_single, stored]
    have sameAxis : row.val / 2 = 2 / 4 ↔ row.val < 2 := by omega
    by_cases first : row.val < 2 <;> norm_num [unitNumerator, sameAxis, first]
  have loadValues : j = (fun col => if col.val < 4 then -(3 / 8) else 0) := by
    rw [loadFormula, iSingle]
    funext col
    change ((realBaseline self)ᵀ col ⬝ᵥ Pi.single _ _) = _
    rw [dotProduct_single, transpose_apply, stored]
    have sameAxis : 1 / 2 = col.val / 4 ↔ col.val < 4 := by omega
    by_cases first : col.val < 4 <;> norm_num [unitNumerator, sameAxis, first]
  have signedWork : i ⬝ᵥ v = -(3 / 4) := by
    rw [iSingle, single_dotProduct, voltageValues]
    norm_num
  have referenceWork : mixed reference i e = -(3 / 2) := by
    rw [mixed, iSingle, single_dotProduct, eSingle]
    change (-3) * (reference (Fin.cast faceCount.symm (1 : Fin 6)) ⬝ᵥ Pi.single _ _) = _
    rw [dotProduct_single]
    norm_num [reference]
  have currentEnergy : energy 1 i = 9 := by
    rw [iSingle]
    norm_num [mixed, Matrix.one_mulVec, single_dotProduct]
  have fieldEnergy : energy 1 e = 4 := by
    rw [eSingle]
    norm_num [mixed, Matrix.one_mulVec, single_dotProduct]
  have errorSq : (i ⬝ᵥ v - mixed reference i e)^2 = 9 / 16 := by
    norm_num [signedWork, referenceWork]
  refine ⟨self, faceCount, edgeCount, voltage, load, voltageShape, loadShape, built, denominator,
    stored, voltageRun, loadRun, voltageValues, loadValues, equalWork, signedWork, referenceWork,
    currentEnergy, fieldEnergy, ?_, errorSq, ?_⟩
  · simpa only [show (1 / 8 : ℝ) * (1 / 8) = 1 / 64 by norm_num] using bound
  · change (i ⬝ᵥ v - mixed reference i e)^2 = (1 / 64) * energy 1 i * energy 1 e
    norm_num [errorSq, currentEnergy, fieldEnergy]

end Max.MixedPairingActionFixture

/-- info: 'Max.MixedPairingActionFixture.unit_cube_actions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MixedPairingActionFixture.unit_cube_actions
