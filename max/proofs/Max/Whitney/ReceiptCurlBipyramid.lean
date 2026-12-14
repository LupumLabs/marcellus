import Max.Fracture.FrozenWorkBipyramid
import Max.Whitney.CurlBudgetBipyramid
import Max.Whitney.ReceiptCurlComposition
import Max.Whitney.ReceiptCurlBipyramidData

/-! All five signed work equations of the frozen A-source in the D test frame,
with squared curl measured on the real D target field. -/

namespace Max.ReceiptCurlBipyramid

open Matrix FrozenWorkPhysical ReceiptCurlComposition

set_option autoImplicit false
set_option maxRecDepth 4096

abbrev Field := Edge → ℝ

/-- The first trial column is the constant edge vector divided by fifteen.
Each remaining column is the corresponding inward D edge. -/
def trialMatrix : Matrix Edge Edge ℚ := of fun i j =>
  if j = 0 then 1 / 15 else if i = j then 1 else 0

/-- The inverse takes fifteen times the first edge and the four differences from it. -/
def inverseMatrix : Matrix Edge Edge ℚ := of fun i j =>
  if i = 0 then (if j = 0 then 15 else 0)
  else if j = 0 then -1 else if i = j then 1 else 0

private theorem inverse_products : trialMatrix * inverseMatrix = 1 ∧
    inverseMatrix * trialMatrix = 1 := by
  constructor <;> ext i j <;> decide +revert +kernel

private noncomputable def realMatrix {I J : Type*} (M : Matrix I J ℚ) : Matrix I J ℝ :=
  M.map (Rat.castHom ℝ)

private theorem realMatrix_mul {I J K : Type*} [Fintype J] (M : Matrix I J ℚ) (N : Matrix J K ℚ) :
    realMatrix (M * N) = realMatrix M * realMatrix N := Matrix.map_mul

private theorem realMatrix_one : realMatrix (1 : Matrix Edge Edge ℚ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

/-- Trial coordinates expressed in the original ordered inward D edges. -/
noncomputable def fieldOfTrial : Field →ₗ[ℝ] Field := (realMatrix trialMatrix).mulVecLin

/-- Recover the trial coordinates of an arbitrary real D field. -/
noncomputable def trialOfField : Field →ₗ[ℝ] Field := (realMatrix inverseMatrix).mulVecLin

/-- The change of trial basis covers all real native fields in both directions. -/
theorem trial_inverse (v : Field) :
    fieldOfTrial (trialOfField v) = v ∧ trialOfField (fieldOfTrial v) = v := by
  simp only [fieldOfTrial, trialOfField, mulVecLin_apply, mulVec_mulVec, ← realMatrix_mul,
    inverse_products.1, inverse_products.2, realMatrix_one, one_mulVec, and_self]

/-- Arbitrary signed real combinations of the original five D tests, with entries
given by Cartesian Whitney volume integrals on the common refinement. -/
def PhysicalWork (v : Field) : Prop := ∀ e : Field,
  e ⬝ᵥ ((basisIntegral splitD splitD : Matrix Edge Edge ℝ) *ᵥ v) =
    e ⬝ᵥ ((basisIntegral splitD splitA : Matrix Edge Edge ℝ) *ᵥ
      fun j => (FrozenWorkBipyramid.initial.native j : ℝ))

private theorem matrix_integral (g : FrozenWorkBipyramid.GramData) (s : Split)
    (assembly : FrozenWorkReceipt.Assembles (FrozenWorkBipyramid.matrix g) (pairing splitD s)) :
    realMatrix (FrozenWorkBipyramid.matrix g) = (basisIntegral splitD s : Matrix Edge Edge ℝ) := by
  ext i j
  change (FrozenWorkBipyramid.matrix g i j : ℝ) = _
  rw [assembly i j, ← basis_pairing, gram_eq_basisIntegral]

private noncomputable def targetWork : Matrix Edge Edge ℝ :=
  realMatrix (FrozenWorkBipyramid.matrix FrozenWorkBipyramidData.gramDD * trialMatrix)

private theorem original_iff_physical (v : Field) :
    OriginalWork (FrozenWorkBipyramid.matrix FrozenWorkBipyramidData.gramDA)
      FrozenWorkBipyramid.initial.native targetWork v ↔ PhysicalWork (fieldOfTrial v) := by
  rw [original_iff_signed]
  have da := matrix_integral _ _ FrozenWorkBipyramid.assemblies.1
  have dd := matrix_integral _ _ FrozenWorkBipyramid.assemblies.2.2.2.2
  simp only [PhysicalWork, targetWork, realMatrix_mul, ← mulVec_mulVec,
    fieldOfTrial, mulVecLin_apply, dd, ← da]
  simp only [realMatrix, mulVec, dotProduct, Matrix.map_apply, Rat.cast_sum, Rat.cast_mul,
    Rat.coe_castHom]

open Aeneas Aeneas.Std Result MaxCurlBudgetSource
open ReceiptCurlBipyramidData CurlBudgetReplay CurlBudgetScans

private def scaleWord (i : Edge) : U32 := rowScales.val[i.val]?.getD 0#u32
private def scale (i : Edge) : ℕ := (scaleWord i).val

private theorem work_entries (i k : Edge) :
    (workMatrix columns work i k : ℝ) = scale i * targetWork i k := by
  have qc : ∀ i k : Edge, (workMatrix columns work i k : ℚ) =
      scale i * (FrozenWorkBipyramid.matrix FrozenWorkBipyramidData.gramDD * trialMatrix) i k := by
    decide +kernel
  change _ = (scale i : ℝ) * ((FrozenWorkBipyramid.matrix FrozenWorkBipyramidData.gramDD *
    trialMatrix) i k : ℚ)
  exact_mod_cast qc i k

private abbrev oldC := curlMatrix CurlBudgetBipyramidData.columns CurlBudgetBipyramidData.metric
private abbrev newC := curlMatrix columns metric

/-- Every actual packed curl row evaluates on the physical field in the original inward edges. -/
theorem curl_action (v : Field) :
    CurlBudgetCertificate.realRows newC v = CurlBudgetCertificate.realRows oldC (fieldOfTrial v) := by
  let C (f : Fin 11 → Edge → ℤ) : Matrix (Fin 11) Edge ℝ := of fun i k => (f i k : ℝ)
  have action (f : Fin 11 → Edge → ℤ) (x : Field) :
      CurlBudgetCertificate.realRows f x = C f *ᵥ x :=
    funext (CurlBudgetCertificate.realRows_apply f x)
  have qc : ∀ (i : Fin 11) (k : Edge), (newC i k : ℚ) =
      ∑ j : Edge, (oldC i j : ℚ) * trialMatrix j k := by decide +kernel
  have af : C newC = C oldC * realMatrix trialMatrix := by
    ext i k
    unfold C realMatrix
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, Rat.coe_castHom]
    exact_mod_cast qc i k
  calc
    _ = C newC *ᵥ v := action newC v
    _ = C oldC *ᵥ (fieldOfTrial v) := by rw [af, ← mulVec_mulVec]; rfl
    _ = _ := (action oldC (fieldOfTrial v)).symm

private noncomputable def trialEnergy : LinearMap.BilinForm ℝ Field :=
  (WorkCurlBudget.RawAxialBipyramid.curlGram ℝ).compl₁₂ fieldOfTrial fieldOfTrial

/-- The squared energy on trial coordinates is the existing physical D curl Gram
on the corresponding native field, including its curl-free component. -/
theorem gram_binding : CurlBudgetCertificate.GramBinding trialEnergy newC
    (metricWeights metric) metric.denominator.val := by
  intro v
  change WorkCurlBudget.RawAxialBipyramid.curlGram ℝ (fieldOfTrial v) (fieldOfTrial v) = _
  rw [CurlBudgetBipyramid.gram_binding (fieldOfTrial v)]
  exact congrArg (fun f : Fin 11 → ℝ =>
    (∑ i : Fin 11, (metricWeights metric i : ℝ) * f i ^ 2) / metric.denominator.val)
    (curl_action v).symm

theorem registered : Registered columns work metric := by
  constructor <;> decide +kernel

private theorem scan_accepts {run : Result (Option Usize)} {limit : Nat} {pass : Nat → Prop}
    (scan : ∃ out, run = ok out ∧ FirstMismatch limit pass out)
    (checks : ∀ i : Fin limit, pass i.val) : run = ok none := by
  obtain ⟨out, ran, facts⟩ := scan
  cases out with
  | none => exact ran
  | some i => exact False.elim (facts.2.1 (checks ⟨i.val, facts.1⟩))

private theorem primal_work_rows :
    work_curl.kernel.first_primal_mismatch columns work.coefficients work.rhs primal.edge_numerators
      (UScalar.cast .U64 primal.denominator) = ok none := by
  apply scan_accepts (first_primal_mismatch_spec _ _ _ _ _ (by decide) (by decide) (by decide))
  decide +kernel

private theorem image_rows (x : Slice I64) (p : Slice I32)
    (layout : metric.coefficients.length = p.length * columns.val) (shape : x.length = columns.val)
    (checks : ∀ i : Fin p.length, rowPairing columns metric.coefficients x i = entry32 p i) :
    curl_budget.kernel.first_image_mismatch columns metric.coefficients x p = ok none :=
  scan_accepts (first_image_mismatch_spec _ _ _ _ registered.width layout shape) checks

private theorem primal_image :
    curl_budget.kernel.first_image_mismatch columns metric.coefficients primal.edge_numerators
      primal.curl_numerators = ok none := by
  apply image_rows <;> decide +kernel

private theorem adjoint_image :
    curl_budget.kernel.first_image_mismatch columns metric.coefficients adjoint.lift
      adjoint.curl_image = ok none := by
  apply image_rows <;> decide +kernel

private theorem adjoint_columns :
    curl_budget.kernel.first_unbalanced_column columns work.coefficients metric.coefficients
      metric.weights adjoint.curl_image adjoint.work_multipliers = ok none := by
  apply scan_accepts (first_unbalanced_column_spec _ _ _ _ _ _ (by decide) (by decide)
    (by decide) (by decide) (by decide))
  decide +kernel

private theorem image_score (p : Slice I32) (expected : I128)
    (shape : metric.weights.length = p.length) (value : energy metric.weights p = expected.val) :
    curl_budget.kernel.metric_dot p 0#usize 1#usize metric.weights p = ok expected := by
  obtain ⟨out, ran, val, _⟩ := energy_spec metric.weights p registered.curlBound shape
  exact (IScalar.eq_of_val_eq (val.trans value) : out = expected) ▸ ran

private theorem primal_score :
    curl_budget.kernel.metric_dot primal.curl_numerators 0#usize 1#usize metric.weights
      primal.curl_numerators = ok 1297377310545224364#i128 := by
  apply image_score <;> decide +kernel

private theorem adjoint_score :
    curl_budget.kernel.metric_dot adjoint.curl_image 0#usize 1#usize metric.weights
      adjoint.curl_image = ok 2841031937830555260#i128 := by
  apply image_score <;> decide +kernel

private theorem adjoint_pairing :
    work_curl.kernel.dot work.rhs 0#usize 1#usize adjoint.work_multipliers = ok 34700277681#i128 := by
  obtain ⟨out, ran, val⟩ := WorkCurlArithmetic.dot_spec work.rhs 0#usize 1#usize
    adjoint.work_multipliers (by decide) (by
      intro i hi
      change i < 5 at hi
      change 0 + i * 1 < 5
      simpa using hi)
  have h : out = 34700277681#i128 := IScalar.eq_of_val_eq (val.trans (by decide +kernel))
  exact h ▸ ran

/-- Both extracted cyclic work integer verifiers accept the supplied words and thresholds. -/
theorem budget_replays :
    curl_budget.kernel.primal_failure columns work metric primal upperBudget = ok none ∧
    curl_budget.kernel.adjoint_failure columns work metric adjoint lowerBudget = ok none := by
  constructor
  · simp only [curl_budget.kernel.primal_failure, lift, bind_tc_ok, primal_work_rows,
      primal_image, primal_score]
    rfl
  · simp only [curl_budget.kernel.adjoint_failure, adjoint_image, adjoint_columns, adjoint_score,
      bind_tc_ok, show (2841031937830555260#i128 : I128) ≠ 0#i128 by decide, if_false, adjoint_pairing]
    rfl

private def momentWord (i : Edge) : I64 := FrozenWorkBipyramidData.frozen.1.val[i.val]?.getD 0#i64
private def rhsWord (i : Edge) : I32 := work.rhs.val[i.val]?.getD 0#i32

/-- The extracted clearing kernel returns each word in the cyclic work right-hand side
from its original signed curl moment and declared row scale. -/
theorem cleared_rhs (i : Edge) :
    MaxReceiptCurlRhsSource.curl_budget.receipt.kernel.clear_rhs
      (momentWord i) FrozenWorkBipyramidData.frozen.2 (scaleWord i) = ok (.Cleared (rhsWord i)) := by
  apply (ReceiptCurlRhsReplay.clear_rhs_eq_cleared_iff _ _ _ (by decide) _).mpr
  decide +revert +kernel

private theorem scale_positive : ∀ i : Edge, 0 < scale i := by decide +kernel

private theorem rows : RowBinding FrozenWorkBipyramid.finalState.receipt targetWork
    (workMatrix columns work) (workRhs work) scale :=
  rowBinding_of_clear_rhs FrozenWorkBipyramid.finalState.receipt momentWord
    FrozenWorkBipyramidData.frozen.2 scaleWord rhsWord (by decide) scale_positive
    (fun _ => rfl) work_entries cleared_rhs

/-- The raw verifier's feasible targets are exactly the fields with all original signed works. -/
theorem feasible_iff (v : Field) :
    CurlBudgetCertificate.Feasible (workMatrix columns work) (workRhs work) v ↔
      PhysicalWork (fieldOfTrial v) :=
  (feasible_iff_original rows v).trans (original_iff_physical v)

private noncomputable def trialPrimal : Field :=
  CurlBudgetCertificate.represented (edgeVector columns primal.edge_numerators) primal.denominator.val

/-- The physical native-edge coefficients represented by the accepted trial numerators. -/
noncomputable def physicalPrimal : Field := fieldOfTrial trialPrimal

private theorem upper_cert : CurlBudgetCertificate.Primal (workMatrix columns work) (workRhs work)
    newC (metricWeights metric) metric.denominator.val 212 1
    (edgeVector columns primal.edge_numerators) primal.denominator.val
    (imageVector metric primal.curl_numerators) :=
  primal_certificate columns work metric primal upperBudget registered
    (by decide) (by decide) (by decide) (by decide) budget_replays.1

private theorem lower_cert : CurlBudgetCertificate.Adjoint (workMatrix columns work) (workRhs work)
    newC (metricWeights metric) metric.denominator.val 211 1
    (edgeVector columns adjoint.lift) (imageVector metric adjoint.curl_image)
    (workVector work adjoint.work_multipliers) :=
  adjoint_certificate columns work metric adjoint lowerBudget registered
    (by decide) (by decide) (by decide) (by decide) budget_replays.2

/-- The accepted primal field preserves the A-source work for all real signed D tests at 212. -/
theorem physical_primal : PhysicalWork physicalPrimal ∧
    WorkCurlBudget.energy (WorkCurlBudget.RawAxialBipyramid.curlGram ℝ) physicalPrimal ≤ 212 := by
  obtain ⟨workEq, bound⟩ := primal_original rows gram_binding upper_cert
  refine ⟨(original_iff_physical trialPrimal).mp workEq, ?_⟩
  simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, trialEnergy, LinearMap.compl₁₂_apply,
    WorkCurlBudget.energy, physicalPrimal, trialPrimal] using bound

/-- Exact squared energy of the same field, computed from its checked curl image. -/
theorem physical_primal_energy :
    WorkCurlBudget.energy (WorkCurlBudget.RawAxialBipyramid.curlGram ℝ) physicalPrimal =
      108114775878768697 / 510150423463296 := by
  change trialEnergy trialPrimal trialPrimal = _
  rw [gram_binding trialPrimal]
  let p := imageVector metric primal.curl_numerators
  let d := primal.denominator.val
  have action (i : Fin 11) : CurlBudgetCertificate.realRows newC trialPrimal i = (p i : ℝ) / d := by
    change _ = (imageVector metric primal.curl_numerators i : ℝ) / _
    rw [← upper_cert.image i, CurlBudgetCertificate.realRows_apply]
    simp only [trialPrimal, CurlBudgetCertificate.represented, CurlBudgetCertificate.intRows,
      Int.cast_sum, Int.cast_mul, ← Finset.sum_div, ← mul_div_assoc, d]
  have qc : (∑ i : Fin 11, (metricWeights metric i : ℚ) * ((p i : ℚ) / d) ^ 2) /
      metric.denominator.val = 108114775878768697 / 510150423463296 := by
    decide +kernel
  change (∑ i : Fin 11, (metricWeights metric i : ℝ) *
      (CurlBudgetCertificate.realRows newC trialPrimal i) ^ 2) / metric.denominator.val = _
  simp_rw [action]
  have castEq := congrArg (fun z : ℚ => (z : ℝ)) qc
  push_cast at castEq
  exact castEq

/-- The accepted adjoint strictly excludes every real native D field with those same signed works
at the squared budget 211. -/
theorem physical_exclusion (v : Field) (hv : PhysicalWork v) :
    211 < WorkCurlBudget.energy (WorkCurlBudget.RawAxialBipyramid.curlGram ℝ) v := by
  have inverse := (trial_inverse v).1
  have original := (original_iff_physical (trialOfField v)).mpr (inverse.symm ▸ hv)
  have strict := adjoint_original rows gram_binding lower_cert original
  simpa only [Nat.cast_ofNat, Nat.cast_one, div_one, trialEnergy, LinearMap.compl₁₂_apply,
    WorkCurlBudget.energy, inverse] using strict

/-- The final native projection has a different zeroth signed work. When submitted as a
replacement for the source receipt, its own accepted moments fail at the first row. -/
theorem native_overwrite :
    ¬ PhysicalWork (fun j => (FrozenWorkBipyramid.finalState.native j : ℝ)) ∧
    FrozenWorkBipyramid.scan FrozenWorkBipyramidData.gramDA FrozenWorkBipyramidData.sourceA
      FrozenWorkBipyramidData.loadD = ok (some 0#usize) := by
  refine ⟨?_, FrozenWorkBipyramid.overwritten_rejected⟩
  intro h
  have hrow := h (Pi.single 0 1)
  rw [single_dotProduct, single_dotProduct, one_mul, one_mul,
    ← matrix_integral _ _ FrozenWorkBipyramid.assemblies.1,
    ← matrix_integral _ _ FrozenWorkBipyramid.assemblies.2.2.2.2] at hrow
  have castRow (g : Matrix Edge Edge ℚ) (a : Edge → ℚ) :
      (realMatrix g *ᵥ (fun k => (a k : ℝ))) 0 = ((g *ᵥ a) 0 : ℝ) :=
    ((Rat.castHom ℝ).map_mulVec g a 0).symm
  rw [castRow, castRow] at hrow
  have different : (FrozenWorkBipyramid.matrix FrozenWorkBipyramidData.gramDD *ᵥ
      FrozenWorkBipyramid.finalState.native) 0 ≠
      (FrozenWorkBipyramid.matrix FrozenWorkBipyramidData.gramDA *ᵥ
        FrozenWorkBipyramid.initial.native) 0 := by decide +kernel
  exact different (by exact_mod_cast hrow)

end Max.ReceiptCurlBipyramid

/-- info: 'Max.ReceiptCurlBipyramid.trial_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ReceiptCurlBipyramid.trial_inverse

/-- info: 'Max.ReceiptCurlBipyramid.curl_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ReceiptCurlBipyramid.curl_action

/-- info: 'Max.ReceiptCurlBipyramid.gram_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ReceiptCurlBipyramid.gram_binding

/-- info: 'Max.ReceiptCurlBipyramid.budget_replays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ReceiptCurlBipyramid.budget_replays

/-- info: 'Max.ReceiptCurlBipyramid.cleared_rhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ReceiptCurlBipyramid.cleared_rhs

/-- info: 'Max.ReceiptCurlBipyramid.feasible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ReceiptCurlBipyramid.feasible_iff

/-- info: 'Max.ReceiptCurlBipyramid.physical_primal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ReceiptCurlBipyramid.physical_primal

/-- info: 'Max.ReceiptCurlBipyramid.physical_primal_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ReceiptCurlBipyramid.physical_primal_energy

/-- info: 'Max.ReceiptCurlBipyramid.physical_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ReceiptCurlBipyramid.physical_exclusion

/-- info: 'Max.ReceiptCurlBipyramid.native_overwrite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ReceiptCurlBipyramid.native_overwrite
