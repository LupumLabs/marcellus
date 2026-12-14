import Mathlib.Data.Real.Basic
import Max.Arithmetic.BoxTransferConstructorSuccess
import Max.Frontiers.MixedPairing
import Max.Geometry.WindingBoxWork

/-! From a physical error certificate to the signed work of both native box actions. -/

namespace Max.MixedPairingAction

open Aeneas Aeneas.Std Result MaxBoxTransferSource
open MaxBoxTransferSource.transfer Max.BoxTransferConstructor Max.BoxTransferWidth
open Max.MixedPairing Max.WindingBoxWork Matrix
open scoped BigOperators

set_option autoImplicit false

/-- The real matrix of exact coefficients decoded from the native box transfer. -/
noncomputable def realBaseline (self : BoxTransfer) :
    Matrix (Fin self.faces.length) (Fin self.edges.length) ℝ :=
  (baseline self).map (Rat.castHom ℝ)

private def realVector {ι : Type*} (values : ι → ℚ) : ι → ℝ :=
  fun i => values i

private theorem real_mulVec {m n : Type*} [Fintype n] (matrix : Matrix m n ℚ) (v : n → ℚ) :
    realVector (matrix *ᵥ v) = matrix.map (Rat.castHom ℝ) *ᵥ realVector v := by
  funext i
  simp [realVector, Matrix.mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul]

private theorem real_transpose_mulVec {m n : Type*} [Fintype m]
    (matrix : Matrix m n ℚ) (v : m → ℚ) :
    realVector (matrixᵀ *ᵥ v) = (matrix.map (Rat.castHom ℝ))ᵀ *ᵥ realVector v := by
  rw [real_mulVec]
  rfl

private theorem decoded_actions_of_new (allocation : ConstructorAllocations) (x y z : AxisInput)
    (self : BoxTransfer)
    (constructed : BoxTransfer.new allocation (conductorAxes x y z) (fieldAxes x y z) = ok (.Ok self))
    (field current : Slice I32)
    (fieldShape : field.length = self.edges.length) (currentShape : current.length = self.faces.length) :
    ∃ (voltage load : alloc.vec.Vec I128)
      (voltageShape : voltage.length = self.faces.length) (loadShape : load.length = self.edges.length),
      BoxTransfer.voltage true self field = ok (.Ok voltage) ∧
      BoxTransfer.weak_load true self current = ok (.Ok load) ∧
      0 < self.denominator.val ∧
      realVector (decode self voltage voltageShape) = realBaseline self *ᵥ realVector (coordinates field fieldShape) ∧
      realVector (decode self load loadShape) = (realBaseline self)ᵀ *ᵥ realVector (coordinates current currentShape) := by
  obtain ⟨registered, faceCapacity, edgeCapacity⟩ := new_success allocation x y z self constructed
  obtain ⟨voltage, voltageShape, voltageRun, voltageDecoded⟩ :=
    voltage_decoded self field registered fieldShape (fieldShape ▸ edgeCapacity)
  obtain ⟨load, loadShape, loadRun, loadDecoded⟩ :=
    weak_load_decoded self current registered currentShape (currentShape ▸ faceCapacity)
  have voltageReal := congrArg realVector voltageDecoded
  rw [real_mulVec] at voltageReal
  have loadReal := congrArg realVector loadDecoded
  rw [real_transpose_mulVec] at loadReal
  exact ⟨voltage, load, voltageShape, loadShape, voltageRun, loadRun,
    new_denominator_positive allocation x y z self constructed, voltageReal, loadReal⟩

/-- A native action report in count units after exact denominator decoding.
The real reference and the two physical Grams use the same ordered coordinates. -/
def ActionExecution (self : BoxTransfer) (field current : Slice I32)
    (fieldShape : field.length = self.edges.length) (currentShape : current.length = self.faces.length)
    (reference : Matrix (Fin self.faces.length) (Fin self.edges.length) ℝ)
    (currentMetric : Matrix (Fin self.faces.length) (Fin self.faces.length) ℝ)
    (fieldMetric : Matrix (Fin self.edges.length) (Fin self.edges.length) ℝ) (boundSq : ℝ) : Prop :=
  ∃ (voltage load : alloc.vec.Vec I128)
    (voltageShape : voltage.length = self.faces.length) (loadShape : load.length = self.edges.length),
    BoxTransfer.voltage true self field = ok (.Ok voltage) ∧
    BoxTransfer.weak_load true self current = ok (.Ok load) ∧
    0 < self.denominator.val ∧
    let e := realVector (coordinates field fieldShape)
    let i := realVector (coordinates current currentShape)
    let v := realVector (decode self voltage voltageShape)
    let j := realVector (decode self load loadShape)
    v = realBaseline self *ᵥ e ∧
    j = (realBaseline self)ᵀ *ᵥ i ∧
    i ⬝ᵥ v = j ⬝ᵥ e ∧
    (i ⬝ᵥ v - mixed reference i e)^2 ≤ boundSq * energy currentMetric i * energy fieldMetric e

/-- Successful native construction supplies the prerequisites for both actions.
The action reservation bits are true and the error premise concerns exactly
the real stored matrix minus the physical reference. -/
theorem actions_of_new (allocation : ConstructorAllocations) (x y z : AxisInput) (self : BoxTransfer)
    (constructed : BoxTransfer.new allocation (conductorAxes x y z) (fieldAxes x y z) = ok (.Ok self))
    (field current : Slice I32)
    (fieldShape : field.length = self.edges.length) (currentShape : current.length = self.faces.length)
    (reference : Matrix (Fin self.faces.length) (Fin self.edges.length) ℝ)
    (currentMetric : Matrix (Fin self.faces.length) (Fin self.faces.length) ℝ)
    (fieldMetric : Matrix (Fin self.edges.length) (Fin self.edges.length) ℝ)
    (boundSq : ℝ)
    (errorBound : UniformBound (realBaseline self - reference) currentMetric fieldMetric boundSq) :
    ActionExecution self field current fieldShape currentShape reference currentMetric fieldMetric boundSq := by
  obtain ⟨voltage, load, voltageShape, loadShape, voltageRun, loadRun, denominator, voltageReal, loadReal⟩ :=
    decoded_actions_of_new allocation x y z self constructed field current fieldShape currentShape
  refine ⟨voltage, load, voltageShape, loadShape, voltageRun, loadRun, denominator, voltageReal, loadReal, ?_, ?_⟩
  · rw [voltageReal, loadReal]
    exact mixed_transpose (realBaseline self) _ _
  · have scalarBound := errorBound
      (realVector (coordinates current currentShape)) (realVector (coordinates field fieldShape))
    rw [mixed_sub] at scalarBound
    rw [voltageReal]
    exact scalarBound

section Admitted

variable {I X : Type*} [Fintype I] [Fintype X]

/-- The decoded native coefficients pulled back to the admitted coordinate spaces. -/
noncomputable def admittedStored (self : BoxTransfer)
    (currentEmbedding : Matrix (Fin self.faces.length) I ℝ)
    (fieldEmbedding : Matrix (Fin self.edges.length) X ℝ) : Matrix I X ℝ :=
  currentEmbeddingᵀ * realBaseline self * fieldEmbedding

/-- A single pair of decoded outputs realizes both admitted actions and carries
every certified squared bound for the admitted stored-minus-reference matrix. -/
def AdmittedActionExecution (self : BoxTransfer) (field current : Slice I32)
    (fieldShape : field.length = self.edges.length) (currentShape : current.length = self.faces.length)
    (currentEmbedding : Matrix (Fin self.faces.length) I ℝ)
    (fieldEmbedding : Matrix (Fin self.edges.length) X ℝ)
    (i : I → ℝ) (e : X → ℝ) (reference : Matrix I X ℝ) : Prop :=
  realVector (coordinates current currentShape) = currentEmbedding *ᵥ i ∧
  realVector (coordinates field fieldShape) = fieldEmbedding *ᵥ e ∧
  ∃ (voltage load : alloc.vec.Vec I128)
    (voltageShape : voltage.length = self.faces.length) (loadShape : load.length = self.edges.length),
    BoxTransfer.voltage true self field = ok (.Ok voltage) ∧
    BoxTransfer.weak_load true self current = ok (.Ok load) ∧
    0 < self.denominator.val ∧
    let v := realVector (decode self voltage voltageShape)
    let j := realVector (decode self load loadShape)
    let stored := admittedStored self currentEmbedding fieldEmbedding
    currentEmbeddingᵀ *ᵥ v = stored *ᵥ e ∧
    fieldEmbeddingᵀ *ᵥ j = storedᵀ *ᵥ i ∧
    (currentEmbedding *ᵥ i) ⬝ᵥ v = j ⬝ᵥ (fieldEmbedding *ᵥ e) ∧
    (currentEmbedding *ᵥ i) ⬝ᵥ v = mixed stored i e ∧
    ∀ (currentMetric : Matrix I I ℝ) (fieldMetric : Matrix X X ℝ) (boundSq : ℝ),
      UniformBound (stored - reference) currentMetric fieldMetric boundSq →
      ((currentEmbedding *ᵥ i) ⬝ᵥ v - mixed reference i e)^2 ≤
        boundSq * energy currentMetric i * energy fieldMetric e ∧
      (j ⬝ᵥ (fieldEmbedding *ᵥ e) - mixed reference i e)^2 ≤
        boundSq * energy currentMetric i * energy fieldMetric e

/-- The two input lifts specify the physical count coordinates. Their
transposes test the decoded voltage and weak load in the admitted spaces. -/
theorem admitted_actions_of_new (allocation : ConstructorAllocations) (x y z : AxisInput)
    (self : BoxTransfer)
    (constructed : BoxTransfer.new allocation (conductorAxes x y z) (fieldAxes x y z) = ok (.Ok self))
    (field current : Slice I32)
    (fieldShape : field.length = self.edges.length) (currentShape : current.length = self.faces.length)
    (currentEmbedding : Matrix (Fin self.faces.length) I ℝ)
    (fieldEmbedding : Matrix (Fin self.edges.length) X ℝ)
    (i : I → ℝ) (e : X → ℝ)
    (currentEncoded : (fun k => (coordinates current currentShape k : ℝ)) = currentEmbedding *ᵥ i)
    (fieldEncoded : (fun k => (coordinates field fieldShape k : ℝ)) = fieldEmbedding *ᵥ e)
    (reference : Matrix I X ℝ) :
    AdmittedActionExecution self field current fieldShape currentShape currentEmbedding fieldEmbedding i e reference := by
  obtain ⟨voltage, load, voltageShape, loadShape, voltageRun, loadRun, denominator, voltageDecoded, loadDecoded⟩ :=
    decoded_actions_of_new allocation x y z self constructed field current fieldShape currentShape
  have encodedCurrent : realVector (coordinates current currentShape) = currentEmbedding *ᵥ i := currentEncoded
  have encodedField : realVector (coordinates field fieldShape) = fieldEmbedding *ᵥ e := fieldEncoded
  rw [encodedField] at voltageDecoded
  rw [encodedCurrent] at loadDecoded
  let v := realVector (decode self voltage voltageShape)
  let j := realVector (decode self load loadShape)
  have admittedVoltage : currentEmbeddingᵀ *ᵥ v = admittedStored self currentEmbedding fieldEmbedding *ᵥ e := by
    rw [show v = _ from voltageDecoded]
    simp only [admittedStored, mulVec_mulVec, Matrix.mul_assoc]
  have admittedLoad : fieldEmbeddingᵀ *ᵥ j = (admittedStored self currentEmbedding fieldEmbedding)ᵀ *ᵥ i := by
    rw [show j = _ from loadDecoded]
    simp only [admittedStored, Matrix.transpose_mul, Matrix.transpose_transpose, mulVec_mulVec, Matrix.mul_assoc]
  have nativeWork : (currentEmbedding *ᵥ i) ⬝ᵥ v = j ⬝ᵥ (fieldEmbedding *ᵥ e) := by
    rw [show v = _ from voltageDecoded, show j = _ from loadDecoded]
    exact mixed_transpose (realBaseline self) _ _
  have signedWork : (currentEmbedding *ᵥ i) ⬝ᵥ v = mixed (admittedStored self currentEmbedding fieldEmbedding) i e := by
    rw [mixed, ← admittedVoltage]
    simpa only [mixed, Matrix.transpose_transpose] using (mixed_transpose currentEmbeddingᵀ i v).symm
  refine ⟨encodedCurrent, encodedField, voltage, load, voltageShape, loadShape,
    voltageRun, loadRun, denominator, admittedVoltage, admittedLoad, nativeWork, signedWork, ?_⟩
  intro currentMetric fieldMetric boundSq bound
  have error := bound i e
  rw [mixed_sub, ← signedWork] at error
  exact ⟨error, by rw [← nativeWork]; exact error⟩

end Admitted

/-- A piece certificate transfers to both captured actions when the signed sum
covers precisely their stored-minus-reference matrix. -/
theorem actions_of_certificate {P : Type*} [Fintype P]
    (allocation : ConstructorAllocations) (x y z : AxisInput) (self : BoxTransfer)
    (constructed : BoxTransfer.new allocation (conductorAxes x y z) (fieldAxes x y z) = ok (.Ok self))
    (field current : Slice I32)
    (fieldShape : field.length = self.edges.length) (currentShape : current.length = self.faces.length)
    (reference : Matrix (Fin self.faces.length) (Fin self.edges.length) ℝ)
    (currentMetric lowerCurrent : Matrix (Fin self.faces.length) (Fin self.faces.length) ℝ)
    (fieldMetric lowerField : Matrix (Fin self.edges.length) (Fin self.edges.length) ℝ)
    (pieces : P → Piece (Fin self.faces.length) (Fin self.edges.length) ℝ)
    (actual : P → Matrix (Fin self.faces.length) (Fin self.edges.length) ℝ)
    (a b : ℝ) (cert : Certificate pieces lowerCurrent lowerField a b)
    (enclosed : ∀ p, Enclosed (pieces p) (actual p))
    (currentPhysical : EnergyLe lowerCurrent currentMetric)
    (fieldPhysical : EnergyLe lowerField fieldMetric)
    (complete : (∑ p, actual p) = realBaseline self - reference) :
    ActionExecution self field current fieldShape currentShape reference currentMetric fieldMetric (a * b) := by
  apply actions_of_new allocation x y z self constructed field current fieldShape currentShape
    reference currentMetric fieldMetric (a * b)
  rw [← complete]
  exact uniform_squared pieces actual lowerCurrent lowerField currentMetric fieldMetric a b cert
    enclosed currentPhysical fieldPhysical

end Max.MixedPairingAction

/-- info: 'Max.MixedPairingAction.actions_of_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MixedPairingAction.actions_of_new

/-- info: 'Max.MixedPairingAction.actions_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MixedPairingAction.actions_of_certificate

/-- info: 'Max.MixedPairingAction.admitted_actions_of_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MixedPairingAction.admitted_actions_of_new
