import Max.Arithmetic.BoxTransferActions
import Max.Geometry.WindingPortWork

/-! Rational winding replacement from the captured box-transfer actions. -/

namespace Max.WindingBoxWork

open Aeneas Aeneas.Std Result MaxBoxTransferSource
open MaxBoxTransferSource.transfer Max.RegisteredBoxTransfer Max.WindingPortWork
open Matrix

set_option autoImplicit false

private def weightNumerator (self : BoxTransfer) (row column : Nat) : Nat :=
  numerator self.measures (atBox (alloc.vec.Vec.deref self.faces) row)
    (atBox (alloc.vec.Vec.deref self.edges) column)

/-- The registered baseline in face and field order, using the stored denominator. -/
def baseline (self : BoxTransfer) : Matrix (Fin self.faces.length) (Fin self.edges.length) ℚ :=
  of fun row column => (weightNumerator self row.val column.val : ℚ) / self.denominator.val

/-- Interpret each signed input in its count unit. -/
def coordinates (input : Slice I32) {n : Nat} (shape : input.length = n) : Fin n → ℚ :=
  fun k => (input.val[k.val]'(shape.symm ▸ k.isLt)).val

/-- Divide each signed output numerator by the registered common denominator. -/
def decode (self : BoxTransfer) (output : alloc.vec.Vec I128) {n : Nat}
    (shape : output.length = n) : Fin n → ℚ :=
  fun k => ((output.val[k.val]'(shape.symm ▸ k.isLt)).val : ℚ) / self.denominator.val

private theorem decode_contraction (self : BoxTransfer) (input : Slice I32)
    (output : alloc.vec.Vec I128) {rows columns : Nat}
    (inputShape : input.length = columns) (outputShape : output.length = rows)
    (coefficient : Nat → Nat → Nat)
    (report : ∀ row : Nat, ∀ bound : row < output.val.length,
      output.val[row].val = ∑ column : Fin input.length,
        (coefficient row column.val : Int) * input.val[column.val].val) :
    decode self output outputShape =
      (of fun (row : Fin rows) (column : Fin columns) =>
        (coefficient row.val column.val : ℚ) / self.denominator.val) *ᵥ coordinates input inputShape := by
  subst columns
  funext row
  simp only [decode, report, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_div,
    mulVec, dotProduct, of_apply, coordinates, div_mul_eq_mul_div]

theorem voltage_decoded (self : BoxTransfer) (field : Slice I32)
    (registered : Registered self.measures (alloc.vec.Vec.deref self.faces) (alloc.vec.Vec.deref self.edges))
    (shape : field.length = self.edges.length) (capacity : field.length ≤ 2 ^ 18) :
    ∃ (out : alloc.vec.Vec I128) (size : out.length = self.faces.length),
      BoxTransfer.voltage true self field = ok (.Ok out) ∧
      decode self out size = baseline self *ᵥ coordinates field shape := by
  obtain ⟨out, ran, size, report⟩ := Max.BoxTransferActions.voltage_execution self field registered shape capacity
  exact ⟨out, size, ran, decode_contraction self field out shape size (weightNumerator self) report⟩

theorem weak_load_decoded (self : BoxTransfer) (current : Slice I32)
    (registered : Registered self.measures (alloc.vec.Vec.deref self.faces) (alloc.vec.Vec.deref self.edges))
    (shape : current.length = self.faces.length) (capacity : current.length ≤ 2 ^ 18) :
    ∃ (out : alloc.vec.Vec I128) (size : out.length = self.edges.length),
      BoxTransfer.weak_load true self current = ok (.Ok out) ∧
      decode self out size = (baseline self)ᵀ *ᵥ coordinates current shape := by
  obtain ⟨out, ran, size, report⟩ := Max.BoxTransferActions.weak_load_execution self current registered shape capacity
  exact ⟨out, size, ran, decode_contraction self current out shape size
    (fun column row => weightNumerator self row column) report⟩

/-- Successful reservations produce the baseline voltage and the two
transpose contractions on one registered box transfer. Period replacement
and drive work are evaluated in rationals from those outputs. -/
theorem replaced_work_execution (self : BoxTransfer) (field current winding : Slice I32)
    (registered : Registered self.measures (alloc.vec.Vec.deref self.faces) (alloc.vec.Vec.deref self.edges))
    (positiveDenominator : 0 < self.denominator.val)
    (fieldShape : field.length = self.edges.length)
    (currentShape : current.length = self.faces.length) (windingShape : winding.length = self.faces.length)
    (fieldCapacity : self.edges.length ≤ 2 ^ 18) (faceCapacity : self.faces.length ≤ 2 ^ 18)
    (lift : Fin self.faces.length → ℚ) (normalized : coordinates winding windingShape ⬝ᵥ lift = 1)
    (drive : ℚ) :
    ∃ (voltage currentLoad windingLoad : alloc.vec.Vec I128)
      (voltageSize : voltage.length = self.faces.length)
      (currentLoadSize : currentLoad.length = self.edges.length)
      (windingLoadSize : windingLoad.length = self.edges.length),
      BoxTransfer.voltage true self field = ok (.Ok voltage) ∧
      BoxTransfer.weak_load true self current = ok (.Ok currentLoad) ∧
      BoxTransfer.weak_load true self winding = ok (.Ok windingLoad) ∧
      let e := coordinates field fieldShape
      let i := coordinates current currentShape
      let z := coordinates winding windingShape
      let c := lift ⬝ᵥ i
      let v₀ := decode self voltage voltageSize
      let v := v₀ + (drive - z ⬝ᵥ v₀) • lift
      let j := decode self currentLoad currentLoadSize - c • decode self windingLoad windingLoadSize
      0 < (self.denominator.val : ℚ) ∧
        z ⬝ᵥ v = drive ∧
        j = (baseline self)ᵀ *ᵥ (i - c • z) ∧
        i ⬝ᵥ v = j ⬝ᵥ e + c * drive := by
  obtain ⟨v, vSize, vRun, vDecoded⟩ := voltage_decoded self field registered fieldShape
    (fieldShape ▸ fieldCapacity)
  obtain ⟨ji, jiSize, jiRun, jiDecoded⟩ := weak_load_decoded self current registered currentShape
    (currentShape ▸ faceCapacity)
  obtain ⟨jz, jzSize, jzRun, jzDecoded⟩ := weak_load_decoded self winding registered windingShape
    (windingShape ▸ faceCapacity)
  refine ⟨v, ji, jz, vSize, jiSize, jzSize, vRun, jiRun, jzRun, ?_⟩
  dsimp only
  rw [vDecoded, jiDecoded, jzDecoded, ← replaced_voltage_eq]
  refine ⟨by exact_mod_cast positiveDenominator,
    replaced_voltage_period _ _ _ normalized _ _, ?_, ?_⟩
  · rw [mulVec_sub, mulVec_smul]
  · rw [replaced_work, fieldCurrent, mulVec_sub, mulVec_smul]

end Max.WindingBoxWork

/-- info: 'Max.WindingBoxWork.voltage_decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingBoxWork.voltage_decoded

/-- info: 'Max.WindingBoxWork.weak_load_decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingBoxWork.weak_load_decoded

/-- info: 'Max.WindingBoxWork.replaced_work_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingBoxWork.replaced_work_execution
