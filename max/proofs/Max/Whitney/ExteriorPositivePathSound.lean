import Max.Whitney.ExteriorCancellationSound
import Max.Whitney.ExteriorPositivePathAdmission
import Max.Whitney.ExteriorPositivePathReplay
import Max.Whitney.PositiveExteriorPathRecord

/-! Refinement of the verified unit-metric exterior prefix on the original CSR defect and scalar target. -/

namespace Max.ExteriorPositivePathSound

open Aeneas Aeneas.Std Result
open MaxExteriorCancellationSource.exterior_cancellation
open MaxExteriorCancellationSource.exterior_cancellation.positive_path
open ExteriorCancellationAdmission ExteriorCancellationIdentity ExteriorCancellationSound
open ExteriorPositivePathAdmission
open ExteriorPositivePathReplay (PrefixVerified activeRow swappedAt edgeAt weightAt residualAt dotTerm)
open PositiveExteriorPath

set_option autoImplicit false
noncomputable section

private def portNumber : Port ≃ Fin 3 where
  toFun
    | .a => 0
    | .b => 1
    | .c => 2
  invFun i := if i = 0 then .a else if i = 1 then .b else .c
  left_inv p := by cases p <;> decide
  right_inv := by decide +kernel

/-- The original directories store all three physical ports of each vertex in order. -/
def slot {n k : ℕ} (count : k = 3 * n) : Coord n ≃ Fin k :=
  ((Equiv.prodCongr (Equiv.refl (Fin n)) portNumber).trans finProdFinEquiv).trans
    (finCongr (by omega : n * 3 = k))

private theorem slot_val {n k : ℕ} (count : k = 3 * n) (j : Fin n) (p : Port) :
    (slot count (j, p)).val = 3 * j.val + (portNumber p).val := Nat.add_comm _ _

private def wordAt : List (ℕ × ℤ) → ℕ → ℤ
  | [], _ => 0
  | (c, w) :: rest, j => if c = j then w else wordAt rest j

private theorem coefficient_value (words : List ExteriorStencilTerm) (j : ℕ) :
    (coefficientWord words j).val =
      wordAt (words.map fun w => (w.column.val, w.numerator.val)) j := by
  induction words with
  | nil => rfl
  | cons w ws ih => by_cases h : w.column.val = j <;> simp [coefficientWord, wordAt, h, ih]

private def rowProduct {k : ℕ} (words : List (ℕ × ℤ)) (s : ℕ) (x : Fin k → ℝ) : ℝ :=
  ∑ j, (wordAt words j.val : ℝ) / s * x j

private theorem row_nil {k : ℕ} (s : ℕ) (x : Fin k → ℝ) : rowProduct [] s x = 0 := by
  simp [rowProduct, wordAt]

private theorem row_cons {k : ℕ} (j : Fin k) (w : ℤ) (rest : List (ℕ × ℤ)) (s : ℕ)
    (x : Fin k → ℝ) (absent : wordAt rest j.val = 0) :
    rowProduct ((j.val, w) :: rest) s x = (w : ℝ) / s * x j + rowProduct rest s x := by
  classical
  have each (i : Fin k) : (wordAt ((j.val, w) :: rest) i.val : ℝ) / s * x i =
      (if i = j then (w : ℝ) / s * x j else 0) + (wordAt rest i.val : ℝ) / s * x i := by
    by_cases eq : i = j
    · subst i
      simp [wordAt, absent]
    · simp [wordAt, eq, show j.val ≠ i.val from fun h => eq (Fin.ext h.symm)]
  simp only [rowProduct, each, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

private theorem row_one {k : ℕ} (j : Fin k) (w : ℤ) (s : ℕ) (x : Fin k → ℝ) :
    rowProduct [(j.val, w)] s x = (w : ℝ) / s * x j := by
  rw [row_cons j w [] s x rfl, row_nil, add_zero]

private theorem row_two {k : ℕ} (j i : Fin k) (w z : ℤ) (s : ℕ) (x : Fin k → ℝ)
    (distinct : i ≠ j) :
    rowProduct [(j.val, w), (i.val, z)] s x = (w : ℝ) / s * x j + (z : ℝ) / s * x i := by
  rw [row_cons j w _ s x, row_one i z s x]
  simp [wordAt, show i.val ≠ j.val from fun h => distinct (Fin.ext h)]

private theorem defect_product (m : ExteriorCancellationModel) (i : PhysicalRow m)
    (x : PhysicalColumn m → ℝ) :
    (defectMatrix ℝ m).mulVec x i = rowProduct
      ((originalRow m i.val).map fun w => (w.column.val, w.numerator.val)) m.denominator.val x := by
  simp [Matrix.mulVec, dotProduct, defectMatrix, originalWord, rowProduct, coefficient_value]

private theorem target_product (m : ExteriorCancellationModel) (x : PhysicalColumn m → ℝ) :
    (targetMatrix ℝ m).mulVec x () = rowProduct
      (m.target.val.map fun w => (w.column.val, w.numerator.val)) m.denominator.val x := by
  simp [Matrix.mulVec, dotProduct, targetMatrix, rowProduct, coefficient_value]

/-- Physical observations use the same original a, b, c slots for both directories. -/
def physicalView {n k : ℕ} (count : k = 3 * n) : (Fin k → ℝ) →ₗ[ℝ] State n :=
  LinearMap.funLeft ℝ ℝ (slot count)

private theorem energy_view {n k : ℕ} (count : k = 3 * n) (x : Fin k → ℝ) :
    PassiveExteriorFamily.energy (physicalView count x) = PassiveExteriorFamily.energy x :=
  Equiv.sum_comp (slot count) (fun j => x j ^ 2)

variable {path : ExteriorPositivePath} {w : ExteriorPrefixWitness} {c : ExteriorPrefixCertificate}

theorem ambient_nonempty (a : PathAdmitted path) : NeZero path.vertices.length :=
  ⟨(a.prefix_pos.trans a.prefix_lt).ne'⟩

private theorem scale_pos (a : PathAdmitted path) : (0 : ℝ) < path.model.denominator.val := by
  exact_mod_cast a.model_admitted.denominator_positive

private theorem interior_edge (a : PathAdmitted path) (j : Fin path.vertices.length)
    (inside : j.val + 1 < path.vertices.length) :
    (vertexAt path.vertices j).edge.val ≠ 0 ∧
      2 * |(vertexAt path.vertices j).edge.val| ≤ denominatorInt path.model := by
  simpa only [if_pos inside] using (a.vertex j).edge

section
variable [NeZero path.vertices.length]

/-- Every coefficient comes from the original admitted vertex and model scale. -/
def decodedPath (a : PathAdmitted path) : Path path.vertices.length where
  swapped j := (vertexAt path.vertices j).swapped
  root_swap := ((a.vertex 0).root (Fin.val_zero _)).1
  edge i := ((vertexAt path.vertices (Fin.castLE (Nat.sub_le _ 1) i)).edge.val : ℝ) /
    path.model.denominator.val
  edge_ne i := by
    have j := interior_edge a (Fin.castLE (Nat.sub_le _ 1) i) (by dsimp; omega)
    exact div_ne_zero (by exact_mod_cast j.1) (scale_pos a).ne'
  edge_bound i := by
    have j := interior_edge a (Fin.castLE (Nat.sub_le _ 1) i) (by dsimp; omega)
    have bound : (2 : ℝ) * |((vertexAt path.vertices
        (Fin.castLE (Nat.sub_le _ 1) i)).edge.val : ℝ)| ≤ path.model.denominator.val := by
      exact_mod_cast j.2
    rw [abs_div, abs_of_pos (scale_pos a), div_le_iff₀ (scale_pos a)]
    linarith
  weak j := ((vertexAt path.vertices j).weak.val : ℝ) / path.model.denominator.val
  weak_nonneg j := div_nonneg (by exact_mod_cast (a.vertex j).weak_nonneg) (scale_pos a).le
  weak_le_one j := (div_le_one (scale_pos a)).mpr (by exact_mod_cast (a.vertex j).weak_le_scale)
  root_weak := by
    rw [((a.vertex 0).root (Fin.val_zero _)).2]
    simpa only [denominatorInt, Int.cast_natCast] using div_self (scale_pos a).ne'

private theorem coeff_at (a : PathAdmitted path) (j : Fin path.vertices.length) :
    coeff (decodedPath a) j.val =
      ((vertexAt path.vertices j).edge.val : ℝ) / path.model.denominator.val := by
  by_cases interior : j.val < path.vertices.length - 1
  · simp only [coeff, dif_pos interior, decodedPath]
    rfl
  · have last : ¬ j.val + 1 < path.vertices.length := by omega
    have zero : (vertexAt path.vertices j).edge.val = 0 := by
      simpa only [if_neg last] using (a.vertex j).edge
    simp [coeff, interior, zero]

private theorem slot_active (a : PathAdmitted path) {k : ℕ} (count : k = 3 * path.vertices.length)
    (j : Fin path.vertices.length) :
    (slot count (j, port (decodedPath a) j .a)).val =
      activeIndex j.val (vertexAt path.vertices j).swapped := by
  rw [slot_val]
  cases sw : (vertexAt path.vertices j).swapped <;>
    simp [port, decodedPath, sw, portNumber, activeIndex, exchange]

private theorem slot_weak (a : PathAdmitted path) {k : ℕ} (count : k = 3 * path.vertices.length)
    (j : Fin path.vertices.length) :
    (slot count (j, port (decodedPath a) j .c)).val =
      weakIndex j.val (vertexAt path.vertices j).swapped := by
  rw [slot_val]
  cases sw : (vertexAt path.vertices j).swapped <;>
    simp [port, decodedPath, sw, portNumber, weakIndex, exchange]

private theorem slot_dummy {n k : ℕ} (count : k = 3 * n) (j : Fin n) :
    (slot count (j, .b)).val = dummyIndex j.val := slot_val count j _

/-- The full original CSR matrix acts as the path defect, at every physical row and
on every state. In particular this identity includes all omitted and structural-zero columns. -/
theorem defect_matches (a : PathAdmitted path) (x : PhysicalColumn path.model → ℝ) :
    physicalView a.row_count ((defectMatrix ℝ path.model).mulVec x) =
      defect (decodedPath a) (physicalView a.state_columns x) := by
  let f := decodedPath a
  let s := path.model.denominator.val
  have one : ((denominatorInt path.model : ℤ) : ℝ) / s = 1 := by
    exact div_self (scale_pos a).ne'
  apply state_ext f
  intro j q
  have row (p : Port) :
      physicalView a.row_count ((defectMatrix ℝ path.model).mulVec x) (j, p) =
        rowProduct (stencilValues (originalRow path.model (slot a.row_count (j, p)).val)) s x :=
    defect_product _ _ _
  cases q with
  | a =>
    rw [row, slot_active, (a.vertex j).active.words_eq, defect_active, coeff_at]
    let col := slot a.state_columns (j, port f j .a)
    have colVal : col.val = activeIndex j.val (vertexAt path.vertices j).swapped :=
      slot_active a _ j
    change rowProduct (expectedActive path.model path.vertices j) s x =
      x col - _ * read f (physicalView a.state_columns x) (j.val + 1) .a
    by_cases hn : j.val + 1 < path.vertices.length
    · let k : Fin path.vertices.length := ⟨j.val + 1, hn⟩
      let next := slot a.state_columns (k, port f k .a)
      have nextVal : next.val = activeIndex (j.val + 1) (vertexAt path.vertices k).swapped :=
        slot_active a _ k
      have distinct : next ≠ col := by
        intro same
        have indices := congrArg (fun t : Coord path.vertices.length => t.1.val)
          ((slot a.state_columns).injective same)
        change j.val + 1 = j.val at indices
        omega
      have there : read f (physicalView a.state_columns x) (j.val + 1) .a = x next :=
        read_fin f _ k _
      have layout : expectedActive path.model path.vertices j =
          [(col.val, denominatorInt path.model), (next.val, -(vertexAt path.vertices j).edge.val)] := by
        rw [colVal, nextVal, expectedActive, dif_pos hn]
      rw [layout, row_two col next _ _ _ _ distinct, one, one_mul, there, Int.cast_neg, neg_div,
        neg_mul, sub_eq_add_neg]
    · have there := read_of_ge f (physicalView a.state_columns x) (Nat.le_of_not_gt hn) .a
      simp only [expectedActive, dif_neg hn, ← colVal, row_one col, one, one_mul, there,
        mul_zero, sub_zero]
  | b =>
    rw [port_b, row, slot_dummy, (a.vertex j).dummy.words_eq, defect_dummy,
      ← slot_dummy a.state_columns j, row_one, one, one_mul]
    rfl
  | c =>
    rw [row, slot_weak, (a.vertex j).weak.words_eq, defect_weak]
    let col := slot a.state_columns (j, port f j .c)
    have colVal : col.val = weakIndex j.val (vertexAt path.vertices j).swapped := slot_weak a _ j
    by_cases zero : (vertexAt path.vertices j).weak.val = 0
    · simp [expectedWeak, zero, row_nil, decodedPath]
    · simp only [expectedWeak, if_neg zero, ← colVal, row_one col]
      rfl

/-- The scalar output is the actual target matrix evaluated at its only output ID. -/
def scalarTarget (m : ExteriorCancellationModel) : (PhysicalColumn m → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj ()).comp (targetMatrix ℝ m).mulVecLin

theorem target_matches (a : PathAdmitted path) (x : PhysicalColumn path.model → ℝ) :
    scalarTarget path.model x = PositiveExteriorPath.target (physicalView a.state_columns x) := by
  obtain ⟨num, words, twice⟩ := a.target
  let root := slot a.state_columns (0, .a)
  have rootID : root.val = 0 := by rw [slot_val]; rfl
  have scaled : (num : ℝ) / path.model.denominator.val = 1 / 2 := by
    have eq : 2 * (num : ℝ) = path.model.denominator.val := by exact_mod_cast twice
    apply (div_eq_iff (scale_pos a).ne').mpr
    linarith
  change (targetMatrix ℝ path.model).mulVec x () = _
  rw [target_product]
  change rowProduct (stencilValues path.model.target.val) _ x = _
  rw [words, ← rootID, row_one root, scaled, target_apply]
  change (1 / 2 : ℝ) * x root = x root / 2
  ring

end

/-- The replayed finite record depends only on its own coefficient words and halo bit. -/
def decodedRecord (w : ExteriorPrefixWitness) (h : ℕ) : PrefixRecord h where
  swapped j := if j.val < h then swappedAt w.vertices j.val else w.halo_swapped
  edge i := (edgeAt w.vertices i.val : ℝ) / w.model_denominator.val
  weak i := ((((ExteriorPositivePathReplay.vertexAt w.vertices i.val).map (·.weak.val)).getD 0
    : ℤ) : ℝ) / w.model_denominator.val

private theorem recorded_vertex (a : PathAdmitted path) (v : PrefixVerified path w c)
    {j : ℕ} (inside : j < path.prefix_len.val) :
    ExteriorPositivePathReplay.vertexAt w.vertices j =
      some (vertexAt path.vertices ⟨j, inside.trans a.prefix_lt⟩) := by
  rw [v.vertices j inside]
  exact List.getElem?_eq_getElem (inside.trans a.prefix_lt)

private theorem recorded_swap (a : PathAdmitted path) (v : PrefixVerified path w c)
    {j : ℕ} (inside : j < path.prefix_len.val) :
    swappedAt w.vertices j = (vertexAt path.vertices ⟨j, inside.trans a.prefix_lt⟩).swapped := by
  simp [swappedAt, recorded_vertex a v inside]

private theorem recorded_edge (a : PathAdmitted path) (v : PrefixVerified path w c)
    {j : ℕ} (inside : j < path.prefix_len.val) :
    edgeAt w.vertices j = (vertexAt path.vertices ⟨j, inside.trans a.prefix_lt⟩).edge.val := by
  simp [edgeAt, recorded_vertex a v inside]

private def sampleAt (n j : ℕ) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  if inside : j < n then LinearMap.proj ⟨j, inside⟩ else 0

/-- The submitted integer numerators act on original residual row IDs in their own scale. -/
def preparedFactor (m : ExteriorCancellationModel) (w : ExteriorPrefixWitness) :
    (PhysicalRow m → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j ∈ Finset.range w.weights.length, ((weightAt w j : ℝ) / w.factor_denominator.val) •
    sampleAt m.defect.length (activeRow j (swappedAt w.vertices j))

private theorem prepared_apply (m : ExteriorCancellationModel) (w : ExteriorPrefixWitness)
    (r : PhysicalRow m → ℝ) :
    preparedFactor m w r = ∑ j ∈ Finset.range w.weights.length,
      ((weightAt w j : ℝ) / w.factor_denominator.val) *
        sampleAt m.defect.length (activeRow j (swappedAt w.vertices j)) r := by
  simp [preparedFactor, LinearMap.sum_apply, smul_eq_mul]

def originalMask (m : ExteriorCancellationModel) :
    (PhysicalRow m → ℝ) →ₗ[ℝ] (PhysicalRow m → ℝ) :=
  ExteriorTargetRecord.projection (retainedRows m)

private theorem owned_retained (a : PathAdmitted path) (j : Fin path.vertices.length)
    (row : PhysicalRow path.model) {words : List (ℕ × ℤ)}
    (owned : RowAdmitted path.model j.val row.val words) :
    row ∈ retainedRows path.model ↔ j.val < path.prefix_len.val := by
  obtain ⟨index, owner, id⟩ := owned.owner
  simp [retainedRows, OwnerRetained, owner, id, a.retained]

section
variable [NeZero path.vertices.length]

theorem record_fits (a : PathAdmitted path) (v : PrefixVerified path w c) :
    (decodedRecord w path.prefix_len.val).Fits (decodedPath a) a.prefix_lt := by
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · by_cases inside : j.val < path.prefix_len.val
    · exact (if_pos inside).trans (recorded_swap a v inside)
    · have eq : j.val = path.prefix_len.val := by omega
      have agree := v.halo
      have below : j.val < path.vertices.length := by rw [eq]; exact a.prefix_lt
      rw [← eq, ExteriorPositivePathReplay.vertexAt, List.getElem?_eq_getElem
        below] at agree
      exact (if_neg inside).trans (Option.some.inj agree).symm
  · let i := Fin.castLE a.prefix_lt.le j
    change (edgeAt w.vertices j.val : ℝ) / w.model_denominator.val = coeff (decodedPath a) i.val
    rw [coeff_at, v.model_denominator, recorded_edge a v j.isLt]
    rfl
  · simp [decodedRecord, decodedPath, v.model_denominator, recorded_vertex a v j.isLt]
    rfl

private theorem weight_matches (a : PathAdmitted path) (v : PrefixVerified path w c)
    (j : ℕ) (inside : j < path.prefix_len.val) :
    (weightAt w j : ℝ) / w.factor_denominator.val = (1 / 2) * alpha (decodedPath a) j := by
  have den : (w.factor_denominator.val : ℝ) ≠ 0 := by exact_mod_cast v.denominator_positive.ne'
  induction j with
  | zero =>
    rw [alpha_zero, mul_one, div_eq_iff den]
    have first : (2 : ℝ) * weightAt w 0 = w.factor_denominator.val := by exact_mod_cast v.first_weight
    linarith
  | succ j ih =>
    have earlier := Nat.lt_of_succ_lt inside
    let idx : Fin path.vertices.length := ⟨j, earlier.trans a.prefix_lt⟩
    have recur : (weightAt w (j + 1) : ℝ) * path.model.denominator.val =
        (weightAt w j : ℝ) * (edgeAt w.vertices j : ℝ) := by
      exact_mod_cast v.next_weight (j + 1) (Nat.succ_pos _) inside
    have coeffEq : coeff (decodedPath a) j =
        (edgeAt w.vertices j : ℝ) / path.model.denominator.val := by
      rw [recorded_edge a v earlier]
      exact coeff_at a idx
    rw [alpha_succ, ← mul_assoc, ← ih earlier, coeffEq,
      (eq_div_iff (scale_pos a).ne').mpr recur]
    ring

private theorem selected_slot (a : PathAdmitted path) (v : PrefixVerified path w c)
    {j : ℕ} (inside : j < path.prefix_len.val) :
    activeRow j (swappedAt w.vertices j) =
      (slot a.row_count (⟨j, inside.trans a.prefix_lt⟩,
        port (decodedPath a) ⟨j, inside.trans a.prefix_lt⟩ .a)).val := by
  rw [slot_active, recorded_swap a v inside]

theorem prepared_matches (a : PathAdmitted path) (v : PrefixVerified path w c)
    (r : PhysicalRow path.model → ℝ) :
    preparedFactor path.model w r =
      factor (decodedPath a) path.prefix_len.val (physicalView a.row_count r) := by
  rw [prepared_apply, v.weight_count, factor_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have inside := Finset.mem_range.mp hj
  let i : Fin path.vertices.length := ⟨j, inside.trans a.prefix_lt⟩
  let row := slot a.row_count (i, port (decodedPath a) i .a)
  have atRow : sampleAt path.model.defect.length row.val r = r row := by
    simp [sampleAt, row.isLt]
  have atView : read (decodedPath a) (physicalView a.row_count r) j .a = r row :=
    read_fin _ _ i _
  rw [weight_matches a v j inside, selected_slot a v inside, atView]
  change (1 / 2 * alpha (decodedPath a) j) * sampleAt _ row.val r = _
  rw [atRow, mul_assoc]

private theorem retained_slot (a : PathAdmitted path) (j : Fin path.vertices.length) (p : Port) :
    slot a.row_count (j, p) ∈ retainedRows path.model ↔ j.val < path.prefix_len.val := by
  have logical (q : Port) : slot a.row_count (j, port (decodedPath a) j q) ∈
      retainedRows path.model ↔ j.val < path.prefix_len.val := by
    cases q with
    | a => exact owned_retained a j _ (by rw [slot_active]; exact (a.vertex j).active)
    | b =>
      rw [port_b]
      exact owned_retained a j _ (by rw [slot_dummy]; exact (a.vertex j).dummy)
    | c => exact owned_retained a j _ (by rw [slot_weak]; exact (a.vertex j).weak)
  simpa using logical (port (decodedPath a) j p)

theorem mask_matches (a : PathAdmitted path) (r : PhysicalRow path.model → ℝ) :
    physicalView a.row_count (originalMask path.model r) =
      mask path.prefix_len.val (physicalView a.row_count r) := by
  funext ⟨j, p⟩
  change (if slot a.row_count (j, p) ∈ retainedRows path.model then _ else _) = _
  by_cases inside : j.val < path.prefix_len.val
  · rw [if_pos ((retained_slot a j p).mpr inside), mask_apply, if_pos inside]
    rfl
  · rw [if_neg (mt (retained_slot a j p).mp inside), mask_apply, if_neg inside]

end

/-- The original residual can have a positive coefficient scale independent of the factor. -/
def decodedResidual (m : ExteriorCancellationModel) (r : Slice I32) (scale : ℕ) :
    PhysicalRow m → ℝ := fun i => (residualAt r i.val : ℝ) / scale

/-- Machine evaluation on a full residual slice and any independent positive denominator. -/
def Evaluates (m : ExteriorCancellationModel) (w : ExteriorPrefixWitness)
    (c : ExteriorPrefixCertificate) : Prop :=
  ∀ (r : Slice I32) (scale : ℕ+), r.length = m.defect.length →
    ∃ out : I128, c.evaluate r = ok (.Ok out) ∧
      let prediction := (out.val : ℝ) / (w.factor_denominator.val * (scale.val : ℝ))
      prediction = preparedFactor m w (decodedResidual m r scale.val) ∧
        prediction^2 ≤ (1 / 3 : ℝ) * PassiveExteriorFamily.energy (decodedResidual m r scale.val)

/-- The full original matrices, retained rows and returned gain denominator appear in the
contract. The finite record includes every retained physical row and its halo columns. -/
structure Certified (path : ExteriorPositivePath) (w : ExteriorPrefixWitness)
    (c : ExteriorPrefixCertificate) (a : PathAdmitted path) : Prop where
  rows : ∀ x : PhysicalColumn path.model → ℝ,
    PrefixRecord.observation a.prefix_lt
        (physicalView a.row_count ((defectMatrix ℝ path.model).mulVec x)) =
      (decodedRecord w path.prefix_len.val).localDefect
        (PrefixRecord.halo a.prefix_lt (physicalView a.state_columns x))
  tail : LocalResidualTarget.HasTail PassiveExteriorFamily.euclidean PassiveExteriorFamily.scalarMetric
    (defectMatrix ℝ path.model).mulVecLin (scalarTarget path.model) (originalMask path.model)
    (preparedFactor path.model w) (1 / (c.tail_denominator.val : ℝ))
  evaluation : ∀ r : PhysicalRow path.model → ℝ, (preparedFactor path.model w r)^2 ≤
    (1 / 3 : ℝ) * PassiveExteriorFamily.energy r
  evaluates : Evaluates path.model w c

private theorem reported_tail (v : PrefixVerified path w c) :
    1 / (c.tail_denominator.val : ℝ) = (1 / 4 : ℝ)^path.prefix_len.val / 3 := by
  rw [v.tail_denominator]
  push_cast
  simp [div_eq_mul_inv, mul_comm]

abbrev HasOriginalTail (m : ExteriorCancellationModel) (W : (PhysicalRow m → ℝ) →ₗ[ℝ] ℝ)
    (g : ℝ) : Prop :=
  LocalResidualTarget.HasTail PassiveExteriorFamily.euclidean PassiveExteriorFamily.scalarMetric
    (defectMatrix ℝ m).mulVecLin (scalarTarget m) (originalMask m) W g

private theorem transport_tail [NeZero path.vertices.length] (a : PathAdmitted path)
    (V : (PhysicalRow path.model → ℝ) →ₗ[ℝ] ℝ) (W : State path.vertices.length →ₗ[ℝ] ℝ)
    (g : ℝ) (predict : ∀ r, V r = W (physicalView a.row_count r))
    (bound : LocalResidualTarget.HasTail PassiveExteriorFamily.euclidean PassiveExteriorFamily.scalarMetric
      (defect (decodedPath a)) PositiveExteriorPath.target (mask path.prefix_len.val) W g) :
    HasOriginalTail path.model V g := by
  refine ⟨PassiveExteriorFamily.euclidean_metric, PassiveExteriorFamily.scalar_metric, ?_,
    bound.gainNonneg, fun x => ?_⟩
  · apply LinearMap.ext
    intro r
    change V (originalMask path.model r) = V r
    simp only [predict, mask_matches a]
    exact LinearMap.congr_fun bound.support _
  · let dx := (defectMatrix ℝ path.model).mulVec x
    change PassiveExteriorFamily.scalarMetric (scalarTarget path.model x - V dx)
        (scalarTarget path.model x - V dx) ≤ g * PassiveExteriorFamily.euclidean dx dx
    rw [target_matches a x, predict dx, PassiveExteriorFamily.euclidean_self,
      ← energy_view a.row_count dx]
    have rows : physicalView a.row_count dx = defect (decodedPath a) (physicalView a.state_columns x) :=
      defect_matches a x
    rw [rows]
    simpa only [LocalResidualTarget.remainder_apply, PassiveExteriorFamily.euclidean_self]
      using bound.bound (physicalView a.state_columns x)

private theorem dot_value (a : PathAdmitted path) (v : PrefixVerified path w c) (r : Slice I32)
    (scale : ℕ) (out : I128)
    (value : out.val = ∑ j ∈ Finset.range w.weights.length, dotTerm w r j) :
    (out.val : ℝ) / (w.factor_denominator.val * (scale : ℝ)) =
      preparedFactor path.model w (decodedResidual path.model r scale) := by
  letI := ambient_nonempty a
  have sum : (out.val : ℝ) = ∑ j ∈ Finset.range w.weights.length,
      (weightAt w j : ℝ) * (residualAt r (activeRow j (swappedAt w.vertices j)) : ℝ) := by
    exact_mod_cast value
  rw [sum, Finset.sum_div, prepared_apply]
  apply Finset.sum_congr rfl
  intro j hj
  have kept : j < path.prefix_len.val := v.weight_count ▸ Finset.mem_range.mp hj
  have bound : activeRow j (swappedAt w.vertices j) < path.model.defect.length := by
    rw [selected_slot a v kept]
    exact Fin.isLt _
  simp only [sampleAt, dif_pos bound, LinearMap.proj_apply, decodedResidual, div_mul_div_comm]

private theorem full_evaluation (a : PathAdmitted path) (v : PrefixVerified path w c)
    (r : PhysicalRow path.model → ℝ) :
    (preparedFactor path.model w r)^2 ≤ (1 / 3 : ℝ) * PassiveExteriorFamily.energy r := by
  letI := ambient_nonempty a
  rw [prepared_matches a v, ← energy_view a.row_count r]
  exact evaluation_gain (decodedPath a) _ _

/-- The captured integer evaluator returns the numerator of the certified original-row
functional, including the squared perturbation bound on its decoded result. -/
theorem evaluate_original (a : PathAdmitted path) (v : PrefixVerified path w c) :
    Evaluates path.model w c := by
  intro r scale length
  have counts : c.witness.vertices.length = c.witness.weights.length := by
    rw [v.witness, v.vertex_count, v.weight_count]
  have width : c.witness.weights.length ≤ 16 := by rw [v.witness, v.weight_count]; exact a.prefix_bound
  have rows : 3 * c.witness.weights.length ≤ c.original_rows.val := by
    rw [v.witness, v.weight_count, v.row_count, a.row_count]
    exact Nat.mul_le_mul_left _ a.prefix_lt.le
  obtain ⟨out, run, subtotal⟩ := ExteriorPositivePathReplay.evaluate_spec c r
    (length.trans v.row_count.symm) counts width rows
  rw [v.witness] at subtotal
  have value := dot_value a v r scale.val out subtotal
  exact ⟨out, run, value, value ▸ full_evaluation a v (decodedResidual path.model r scale.val)⟩

/-- The fitted finite record and the verified numerical weights give bounds on the
original full defect, original scalar target and original Euclidean residual metric. -/
theorem certify (a : PathAdmitted path) (v : PrefixVerified path w c) : Certified path w c a := by
  letI := ambient_nonempty a
  let f := decodedPath a
  let record := decodedRecord w path.prefix_len.val
  have fits := record_fits a v
  let W := record.localFactor.comp (PrefixRecord.observation a.prefix_lt)
  have predict (r : PhysicalRow path.model → ℝ) :
      preparedFactor path.model w r = W (physicalView a.row_count r) := by
    rw [prepared_matches a v r]
    exact (LinearMap.congr_fun (record.factor_matches f a.prefix_lt fits) _).symm
  have abstractTail := record.common_tail f a.prefix_lt fits
  constructor
  · intro x
    rw [defect_matches a x]
    exact LinearMap.congr_fun (record.defect_matches f a.prefix_lt fits) _
  · rw [reported_tail v]
    exact transport_tail a _ W _ predict abstractTail
  · exact full_evaluation a v
  · exact evaluate_original a v

/-- The corrected prediction is bounded for each compatible original load and every estimate. -/
theorem Certified.corrected_error {a : PathAdmitted path} (certified : Certified path w c a)
    (b : PhysicalRow path.model → ℝ) (solution estimate : PhysicalColumn path.model → ℝ)
    (direct : ℝ) (compatible : (defectMatrix ℝ path.model).mulVec solution = b) :
    (LocalResidualTarget.corrected (defectMatrix ℝ path.model).mulVecLin (scalarTarget path.model)
        (preparedFactor path.model w) b estimate direct - (direct + scalarTarget path.model solution))^2 ≤
      (1 / (c.tail_denominator.val : ℝ)) *
        PassiveExteriorFamily.energy ((defectMatrix ℝ path.model).mulVec estimate - b) := by
  simpa only [PassiveExteriorFamily.scalarMetric_apply, ← sq, PassiveExteriorFamily.euclidean_self,
    Matrix.mulVecLin_apply]
    using certified.tail.corrected_error_le compatible estimate direct

/-- On a compatible load the returned machine numerator has the advertised tail error
against the scalar target of every original solution. -/
theorem Certified.evaluate_compatible {a : PathAdmitted path} (certified : Certified path w c a)
    (r : Slice I32) (scale : ℕ+) (length : r.length = path.model.defect.length)
    (solution : PhysicalColumn path.model → ℝ)
    (compatible : (defectMatrix ℝ path.model).mulVec solution = decodedResidual path.model r scale.val) :
    ∃ out : I128, c.evaluate r = ok (.Ok out) ∧
      (scalarTarget path.model solution -
          (out.val : ℝ) / (w.factor_denominator.val * (scale.val : ℝ)))^2 ≤
        (1 / (c.tail_denominator.val : ℝ)) * PassiveExteriorFamily.energy (decodedResidual path.model r scale.val) := by
  obtain ⟨out, run, prediction, _⟩ := certified.evaluates r scale length
  refine ⟨out, run, ?_⟩
  rw [prediction]
  simpa only [LocalResidualTarget.remainder_apply, PassiveExteriorFamily.scalarMetric_apply, ← sq,
    PassiveExteriorFamily.euclidean_self, Matrix.mulVecLin_apply, compatible] using certified.tail.bound solution

/-- An observation of all three original rows of each retained vertex, independent of
the number of vertices in the completion. -/
def observedRows (m : ExteriorCancellationModel) (h : ℕ) :
    (PhysicalRow m → ℝ) →ₗ[ℝ] State h :=
  LinearMap.pi fun i => sampleAt m.defect.length (3 * i.1.val + (portNumber i.2).val)

private theorem observe_matches (a : PathAdmitted path) (r : PhysicalRow path.model → ℝ) :
    observedRows path.model path.prefix_len.val r =
      PrefixRecord.observation a.prefix_lt (physicalView a.row_count r) := by
  funext ⟨j, p⟩
  let k := Fin.castLE a.prefix_lt.le j
  let row := slot a.row_count (k, p)
  have id : row.val = 3 * j.val + (portNumber p).val := slot_val a.row_count k p
  change sampleAt path.model.defect.length (3 * j.val + (portNumber p).val) r = r row
  rw [← id]
  simp [sampleAt, row.isLt]

/-- On each accepted completion the same decoded finite record computes the original-row
functional. Its domain and coefficients depend only on the common submitted witness. -/
theorem factor_from_record (a : PathAdmitted path) (v : PrefixVerified path w c) :
    preparedFactor path.model w =
      (decodedRecord w w.weights.length).localFactor.comp (observedRows path.model w.weights.length) := by
  letI := ambient_nonempty a
  rw [v.weight_count]
  apply LinearMap.ext
  intro r
  rw [LinearMap.comp_apply, observe_matches a r, prepared_matches a v]
  exact (LinearMap.congr_fun ((decodedRecord w path.prefix_len.val).factor_matches
    (decodedPath a) a.prefix_lt (record_fits a v)) _).symm

/-- Replaying one witness on two admitted completions returns the same squared gains.
Equal observations of their retained original residual rows give equal predictions. -/
theorem common_prefix {left right : ExteriorPositivePath} {cl cr : ExteriorPrefixCertificate}
    (al : PathAdmitted left) (ar : PathAdmitted right)
    (leftRun : left.verify_prefix w = ok (.Ok cl)) (rightRun : right.verify_prefix w = ok (.Ok cr)) :
    Certified left w cl al ∧ Certified right w cr ar ∧
      cl.tail_squared_gain = cr.tail_squared_gain ∧
      cl.evaluation_squared_gain = cr.evaluation_squared_gain ∧
      ∀ (x : PhysicalRow left.model → ℝ) (y : PhysicalRow right.model → ℝ),
        observedRows left.model w.weights.length x = observedRows right.model w.weights.length y →
          preparedFactor left.model w x = preparedFactor right.model w y := by
  have vl := ExteriorPositivePathReplay.verify_prefix_spec al.prefix_pos leftRun
  have vr := ExteriorPositivePathReplay.verify_prefix_spec ar.prefix_pos rightRun
  have same : cl.tail_denominator = cr.tail_denominator := by
    apply UScalar.eq_of_val_eq
    rw [vl.tail_denominator, vr.tail_denominator, ← vl.weight_count, ← vr.weight_count]
  refine ⟨certify al vl, certify ar vr, by rw [vl.tail_gain, vr.tail_gain, same],
    vl.evaluation_gain.trans vr.evaluation_gain.symm, fun x y observed => ?_⟩
  rw [factor_from_record al vl, factor_from_record ar vr]
  exact congrArg (decodedRecord w w.weights.length).localFactor observed

/-- One captured replay suffices for every admitted completion sharing the recorded
physical words, scale and halo. Only the original residual directory size changes. -/
theorem certify_completion {other : ExteriorPositivePath} (a : PathAdmitted other)
    (run : path.verify_prefix w = ok (.Ok c))
    (scale : other.model.denominator = path.model.denominator)
    (width : other.prefix_len = path.prefix_len)
    (halo : (ExteriorPositivePathReplay.vertexAt other.vertices path.prefix_len.val).map (·.swapped) =
      (ExteriorPositivePathReplay.vertexAt path.vertices path.prefix_len.val).map (·.swapped))
    (words : ∀ j < path.prefix_len.val, ExteriorPositivePathReplay.vertexAt other.vertices j =
      ExteriorPositivePathReplay.vertexAt path.vertices j) :
    let certificate := { c with original_rows := other.model.defect.len }
    other.verify_prefix w = ok (.Ok certificate) ∧ PrefixVerified other w certificate ∧
      Certified other w certificate a ∧ preparedFactor other.model w =
        (decodedRecord w w.weights.length).localFactor.comp (observedRows other.model w.weights.length) := by
  have accepted := ExteriorPositivePathReplay.verify_prefix_portable run scale width halo words
  have verified := ExteriorPositivePathReplay.verify_prefix_spec a.prefix_pos accepted
  exact ⟨accepted, verified, certify a verified, factor_from_record a verified⟩

private def originalState {n k : ℕ} (count : k = 3 * n) (x : State n) : Fin k → ℝ :=
  fun j => x ((slot count).symm j)

private theorem view_original {n k : ℕ} (count : k = 3 * n) (x : State n) :
    physicalView count (originalState count x) = x := by
  funext i
  exact congrArg x ((slot count).symm_apply_apply i)

private theorem view_injective {n k : ℕ} (count : k = 3 * n) :
    Function.Injective (physicalView count) := by
  intro x y eq
  funext j
  obtain ⟨i, rfl⟩ := (slot count).surjective j
  exact congrFun eq i

/-- The exact finite-path gain can depend on the exterior signed words. -/
def optimalTail (a : PathAdmitted path) : ℝ :=
  letI := ambient_nonempty a
  tailGain (decodedPath a) path.prefix_len.val

/-- The submitted weights attain the exact finite-path bound on the original defect. -/
theorem sharp_original (a : PathAdmitted path) (v : PrefixVerified path w c) :
    HasOriginalTail path.model (preparedFactor path.model w) (optimalTail a) := by
  letI := ambient_nonempty a
  exact transport_tail a _ _ _ (prepared_matches a v) (sharp_tail (decodedPath a) _)

/-- Every supported factor on the original rows has at least this strictly positive gain.
The witness is an actual defect image even when some weak rows vanish. -/
theorem optimal_original (a : PathAdmitted path) :
    0 < optimalTail a ∧ ∀ (W : (PhysicalRow path.model → ℝ) →ₗ[ℝ] ℝ) (g : ℝ),
      HasOriginalTail path.model W g → optimalTail a ≤ g := by
  letI := ambient_nonempty a
  let f := decodedPath a
  let h := path.prefix_len.val
  have positive : 0 < optimalTail a := tailGain_pos f a.prefix_lt
  refine ⟨positive, fun W g bound => ?_⟩
  obtain ⟨y, unseenRows, invisible, output⟩ := sharp_witness f h
  let x := originalState a.state_columns y
  let dx := (defectMatrix ℝ path.model).mulVec x
  have state : physicalView a.state_columns x = y := view_original _ _
  have rows : physicalView a.row_count dx = defect f y :=
    (defect_matches a x).trans (congrArg (defect f) state)
  have hidden : originalMask path.model dx = 0 := by
    apply view_injective a.row_count
    rw [mask_matches a dx, rows, invisible, map_zero]
  let E := PassiveExteriorFamily.energy dx
  have energyEq : E = 4 * optimalTail a := by
    change PassiveExteriorFamily.energy dx = 4 * tailGain f h
    rw [← energy_view a.row_count dx, rows, unseenRows, unseen_energy, tailGain]
    ring
  have Epos : 0 < E := energyEq ▸ mul_pos (by norm_num) positive
  have targetEq : scalarTarget path.model x = (1 / 2) * E := by
    rw [target_matches a, state, output, ← rows, energy_view]
  have obstruct := bound.invisible_bound (x := x) hidden
  change PassiveExteriorFamily.scalarMetric (scalarTarget path.model x) (scalarTarget path.model x) ≤
    g * PassiveExteriorFamily.euclidean dx dx at obstruct
  rw [PassiveExteriorFamily.scalarMetric_apply, PassiveExteriorFamily.euclidean_self, targetEq] at obstruct
  apply le_of_mul_le_mul_right (a := E) _ Epos
  calc optimalTail a * E = (1 / 2 * E) * (1 / 2 * E) := by rw [energyEq]; ring
       _ ≤ g * E := obstruct

/-- The three captured public successes bind the returned certificate to the supplied
original model, the retained record and halo, and the factor actually computed by Rust. -/
theorem public_sound {columns : Usize} {denominator : U32} {retained : Slice Bool}
    {directory : Slice ExteriorDefectRow} {entries target : Slice ExteriorStencilTerm}
    {m : ExteriorCancellationModel} {vertices : Slice ExteriorPathVertex} {h : Usize}
    (modelRun : ExteriorCancellationModel.new columns denominator retained directory entries target =
      ok (.Ok m)) (pathRun : ExteriorPositivePath.new m vertices h = ok (.Ok path))
    (prefixRun : path.verify_prefix w = ok (.Ok c)) :
    m = ⟨columns, denominator, retained, directory, entries, target⟩ ∧ path = ⟨m, vertices, h⟩ ∧
      ∃ a : PathAdmitted path, PrefixVerified path w c ∧ Certified path w c a := by
  obtain ⟨modelId, pathId, a⟩ := constructors_sound modelRun pathRun
  have v := ExteriorPositivePathReplay.verify_prefix_spec a.prefix_pos prefixRun
  exact ⟨modelId, pathId, a, v, certify a v⟩

end
end Max.ExteriorPositivePathSound

/-- info: 'Max.ExteriorPositivePathSound.public_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorPositivePathSound.public_sound

/-- info: 'Max.ExteriorPositivePathSound.common_prefix' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorPositivePathSound.common_prefix

/-- info: 'Max.ExteriorPositivePathSound.certify_completion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorPositivePathSound.certify_completion

/-- info: 'Max.ExteriorPositivePathSound.evaluate_original' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorPositivePathSound.evaluate_original

/-- info: 'Max.ExteriorPositivePathSound.sharp_original' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorPositivePathSound.sharp_original

/-- info: 'Max.ExteriorPositivePathSound.optimal_original' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorPositivePathSound.optimal_original
