import Max.Whitney.ExteriorTargetRecord
import Max.Whitney.ExteriorCancellationIdentity

/-! Supported cancellation for the original sparse defect and target at their physical IDs. -/

namespace Max.ExteriorCancellationSound

open ExteriorTargetRecord
open Aeneas Aeneas.Std Result
open MaxExteriorCancellationSource.exterior_cancellation
open ExteriorCancellationAdmission ExteriorCancellationIdentity

set_option autoImplicit false

private theorem scaled_sum {K I : Type*} [Field K] [CharZero K] [Fintype I]
    (weight entry : I → ℤ) (target : ℤ) {factorScale modelScale : ℕ}
    (factorPositive : 0 < factorScale) (modelPositive : 0 < modelScale)
    (identity : ∑ i, weight i * entry i = (factorScale : ℤ) * target) :
    ∑ i, (weight i : K) / factorScale * ((entry i : K) / modelScale) =
      (target : K) / modelScale := by
  have factorNe : (factorScale : K) ≠ 0 := by exact_mod_cast factorPositive.ne'
  have modelNe : (modelScale : K) ≠ 0 := by exact_mod_cast modelPositive.ne'
  have castIdentity : ∑ i, (weight i : K) * (entry i : K) = (factorScale : K) * (target : K) := by
    exact_mod_cast identity
  simp only [div_mul_div_comm, ← Finset.sum_div, castIdentity]
  field_simp

private def selectedRecord {K I Row Column : Type*} (d : Matrix Row Column K)
    (t : Matrix Unit Column K) (w : Matrix Unit I K) (rows : I ↪ Row) :
    Record K I Column Unit :=
  ⟨fun i j => d (rows i) j, t, w⟩

private theorem selectedBinding {K I Row Column : Type*} [Field K] [Fintype Column]
    [DecidableEq Column] (d : Matrix Row Column K) (t : Matrix Unit Column K)
    (w : Matrix Unit I K) (rows : I ↪ Row) (kept : Finset Row) (owned : ∀ i, rows i ∈ kept) :
    Binding (selectedRecord d t w rows) rows (Function.Embedding.refl Column) kept
      d.mulVecLin t.mulVecLin where
  retained := owned
  defect := ⟨by
    intro j
    funext i
    change d.mulVec (Pi.single j 1) (rows i) = d (rows i) j
    rw [Matrix.mulVec_single_one]
    rfl, fun j h => (h ⟨j, rfl⟩).elim⟩
  target := ⟨by
    intro j
    change t.mulVec (Pi.single j 1) = t.col j
    exact Matrix.mulVec_single_one t j, fun j h => (h ⟨j, rfl⟩).elim⟩

private theorem full_matrix {K Row Column : Type*} [Field K] [Fintype Column] [Fintype Row]
    [DecidableEq Column] [DecidableEq Row] (d : Matrix Row Column K)
    (t : Matrix Unit Column K) (w : (Row → K) →ₗ[K] (Unit → K))
    (identity : w.comp d.mulVecLin = t.mulVecLin) : LinearMap.toMatrix' w * d = t := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  exact identity

noncomputable section

variable (K : Type*) [Field K] [CharZero K]

abbrev PhysicalRow (m : ExteriorCancellationModel) := Fin m.defect.length
abbrev PhysicalColumn (m : ExteriorCancellationModel) := Fin m.state_columns.val
abbrev FactorIndex (w : ExteriorCancellationWitness) := Fin w.factor.length

/-- The physical maps read all the original model words at their original directory IDs. -/
def defectMatrix (m : ExteriorCancellationModel) : Matrix (PhysicalRow m) (PhysicalColumn m) K :=
  fun i j => (originalWord m i.val j.val : K) / m.denominator.val

def targetMatrix (m : ExteriorCancellationModel) : Matrix Unit (PhysicalColumn m) K :=
  fun _ j => ((coefficientWord m.target.val j.val).val : K) / m.denominator.val

/-- The proposed weights depend only on the factor words and their own denominator. -/
def factorMatrix (w : ExteriorCancellationWitness) : Matrix Unit (FactorIndex w) K :=
  fun _ i => ((w.factor.val[i.val]'i.isLt).numerator.val : K) / w.denominator.val

def rowIds {m : ExteriorCancellationModel} {w : ExteriorCancellationWitness}
    (accepted : FactorAdmitted m w) : FactorIndex w ↪ PhysicalRow m where
  toFun i := ⟨factorRow w.factor i, accepted.row_bound i⟩
  inj' := fun _ _ h =>
    accepted.ordered.injective (congrArg (fun j : PhysicalRow m => j.val) h)

def retainedRows (m : ExteriorCancellationModel) : Finset (PhysicalRow m) := by
  classical
  exact Finset.univ.filter fun i =>
    OwnerRetained m.retained_vertices (m.defect.val[i.val]'i.isLt).owner

def record {m : ExteriorCancellationModel} {w : ExteriorCancellationWitness}
    (accepted : FactorAdmitted m w) : Record K (FactorIndex w) (PhysicalColumn m) Unit :=
  selectedRecord (defectMatrix K m) (targetMatrix K m) (factorMatrix K w) (rowIds accepted)

def originalFactor {m : ExteriorCancellationModel} {w : ExteriorCancellationWitness}
    (accepted : FactorAdmitted m w) : (PhysicalRow m → K) →ₗ[K] (Unit → K) :=
  (record K accepted).factorAt (rowIds accepted)

/-- All row and column indices are the physical indices of the admitted original tables. -/
structure Certified [LinearOrder K] (m : ExteriorCancellationModel) (w : ExteriorCancellationWitness)
    (accepted : FactorAdmitted m w) : Prop where
  binding : Binding (record K accepted) (rowIds accepted) (Function.Embedding.refl _)
    (retainedRows m) (defectMatrix K m).mulVecLin (targetMatrix K m).mulVecLin
  supported : (originalFactor K accepted).comp (projection (retainedRows m)) = originalFactor K accepted
  identity : LinearMap.toMatrix' (originalFactor K accepted) * defectMatrix K m = targetMatrix K m
  zeroTail : ∀ (B : LinearMap.BilinForm K (PhysicalRow m → K)) (C : LinearMap.BilinForm K (Unit → K)),
    PassiveFeedback.IsMetric B → PassiveFeedback.IsMetric C →
    LocalResidualTarget.HasTail B C (defectMatrix K m).mulVecLin (targetMatrix K m).mulVecLin
      (projection (retainedRows m)) (originalFactor K accepted) 0
  corrected : ∀ (load : PhysicalRow m → K) (solution estimate : PhysicalColumn m → K)
    (direct : Unit → K), (defectMatrix K m).mulVec solution = load →
      LocalResidualTarget.corrected (defectMatrix K m).mulVecLin (targetMatrix K m).mulVecLin
        (originalFactor K accepted) load estimate direct = direct + (targetMatrix K m).mulVec solution

private theorem certify [LinearOrder K] {m : ExteriorCancellationModel} {w : ExteriorCancellationWitness}
    (admitted : ModelAdmitted m) (accepted : FactorAdmitted m w)
    (verified : ∀ j, ColumnIdentity m w j) : Certified K m w accepted := by
  classical
  have owned (i : FactorIndex w) : rowIds accepted i ∈ retainedRows m := by
    simpa [retainedRows, rowIds] using accepted.retained i
  have binding := selectedBinding (defectMatrix K m) (targetMatrix K m) (factorMatrix K w)
    (rowIds accepted) (retainedRows m) owned
  have checked : (record K accepted).check = true := by
    apply (Record.check_eq_true _).mpr
    ext u j
    let weight (i : FactorIndex w) := (w.factor.val[i.val]'i.isLt).numerator.val
    let entry (i : FactorIndex w) := originalWord m (factorRow w.factor i) j.val
    apply scaled_sum weight entry (coefficientWord m.target.val j.val).val
      accepted.denominator_positive admitted.denominator_positive
    have point (i : FactorIndex w) :
        weight i * entry i = productWord m w.factor j.val i.val := by
      simp [weight, entry, productWord, factorRow]
    simp only [point, Fin.sum_univ_eq_sum_range]
    exact verified j.val
  exact ⟨binding, binding.support, full_matrix _ _ _ (binding.cancels checked),
    fun _ _ hB hC => binding.hasTail checked hB hC,
    fun _ _ estimate direct compatible => binding.corrected_eq checked compatible estimate direct⟩

omit [CharZero K] in
/-- A single witness has the same physical IDs and predictions in every admitted layout
whose observed original residual entries agree. -/
theorem common_prediction {a b : ExteriorCancellationModel} {w : ExteriorCancellationWitness}
    (left : FactorAdmitted a w) (right : FactorAdmitted b w) (x : PhysicalRow a → K)
    (y : PhysicalRow b → K) (observed : ∀ i, x (rowIds left i) = y (rowIds right i)) :
    (∀ i, (rowIds left i).val = (rowIds right i).val) ∧
      originalFactor K left x = originalFactor K right y :=
  ⟨fun _ => rfl, congrArg (factorMatrix K w).mulVecLin (funext observed)⟩

/-- The two successful public Rust returns establish original-ID support, structural-zero
coverage, exact cancellation, and correction for every compatible original load. -/
theorem public_sound {columns : Usize} {denominator : U32} {vertices : Slice Bool}
    {defect : Slice ExteriorDefectRow} {entries target : Slice ExteriorStencilTerm}
    {m : ExteriorCancellationModel} {w : ExteriorCancellationWitness}
    (created : ExteriorCancellationModel.new columns denominator vertices defect entries target =
      ok (.Ok m)) (verified : m.verify_cancellation w = ok (.Ok ())) :
    m = ⟨columns, denominator, vertices, defect, entries, target⟩ ∧ ModelAdmitted m ∧
      ∃ support : FactorAdmitted m w, Certified ℚ m w support ∧ Certified ℝ m w support := by
  obtain ⟨same, admitted⟩ := new_sound created
  have support := check_factor_sound admitted (verify_checks_factor verified)
  have identity := verify_columns admitted support verified
  exact ⟨same, admitted, support, certify ℚ admitted support identity,
    certify ℝ admitted support identity⟩

end

end Max.ExteriorCancellationSound

/-- info: 'Max.ExteriorCancellationSound.public_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorCancellationSound.public_sound

/-- info: 'Max.ExteriorCancellationSound.common_prediction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorCancellationSound.common_prediction
