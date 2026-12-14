import Max.Whitney.WhitneyReturnFanCover
import Max.Whitney.WhitneyStrictRationalData
import Max.Whitney.WhitneyTwoRunRationalCover

/-! # Bind the exact rational continuation gates to the physical square fans -/

namespace Max.WhitneyStrictRational

open Matrix
open LinearMap (BilinForm)
open WhitneyReturnRuns
open WhitneyReturnContinuation (Manifest strictRegionBound)
open WhitneyReturnFanTransfer (Coord transfer excursion_eq)
open WhitneyReturnFanCover (centerMetric centerRead centerMetric_apply centerRead_apply
  centerMetric_psd)
open WhitneyStrictRationalData
open WhitneyTwoRunRationalData (enter tailVertex)
open WhitneyTwoRunRationalCover (enter_eq leave_eq bridge_eq power_mem_coarseHull)
open WhitneyTerminalStorage (terminal terminal_diag)
open WhitneyFiniteReturnControls (G0 f)
open RemeshingWhitneyControls (Mat realMat squaredEnergy squaredEnergy_pullback realMat_mul)
open WhitneyWriteHaloControlsMatrix (realMat_sub realMat_pullback energy_sub)
open scoped Matrix

set_option autoImplicit false
noncomputable section

def vertex (p : Peripheral) (v : Fin 5) : Module.End ℝ (Coord (.outer p)) :=
  Matrix.toLinAlgEquiv' (realMat (tailVertex p false v))

def vertices (p : Peripheral) : Set (Module.End ℝ (Coord (.outer p))) := Set.range (vertex p)

private def pack : ((Fin 5 → ℝ) × ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun s := Fin.lastCases s.2 s.1
  map_add' x y := by
    ext i
    induction i using Fin.lastCases
    · rfl
    · simp
  map_smul' a y := by
    ext i
    induction i using Fin.lastCases
    · rfl
    · simp

private theorem pack_last (y : Fin 5 → ℝ) (e : ℝ) :
    pack (y, e) (Fin.last 5) = e := by
  change Fin.lastCases e y (Fin.last 5) = e
  rw [Fin.lastCases_last]

private theorem pack_castSucc (y : Fin 5 → ℝ) (e : ℝ) (i : Fin 5) :
    pack (y, e) i.castSucc = y i := by
  change Fin.lastCases e y i.castSucc = y i
  rw [Fin.lastCases_castSucc]

private theorem lastCases_five {α : Type*} (e : α) (z : Fin 5 → α) :
    Fin.lastCases e z (5 : Fin 6) = e := Fin.lastCases_last

private theorem pack_five (y : Fin 5 → ℝ) (e : ℝ) : pack (y, e) (5 : Fin 6) = e :=
  pack_last y e

private theorem real_apply {m n : ℕ} (A : Mat m n) (i : Fin m) (j : Fin n) :
    realMat A i j = (A i j : ℝ) := rfl

private def formB (m : Manifest) (j : ℕ) : BilinForm ℝ ((Fin 5 → ℝ) × ℝ) :=
  (Matrix.toBilin' (realMat (form m j))).compl₁₂ pack pack

private theorem formB_diag (m : Manifest) (j : ℕ) (s : (Fin 5 → ℝ) × ℝ) :
    formB m j s s = squaredEnergy (realMat (form m j)) (pack s) := by
  change Matrix.toBilin' (realMat (form m j)) (pack s) (pack s) = _
  rw [Matrix.toBilin'_apply']
  rfl

private theorem pull_bound {m n : ℕ} {A : Mat m n} {H : Mat m m} {budget : Mat n n}
    (h : (realMat (budget - pull A H)).PosDef) (x : Fin n → ℝ) :
    squaredEnergy (realMat H) (realMat A *ᵥ x) ≤ squaredEnergy (realMat budget) x := by
  have nonneg : 0 ≤ squaredEnergy (realMat (budget - pull A H)) x :=
    h.posSemidef.dotProduct_mulVec_nonneg x
  rwa [pull_eq, realMat_sub, energy_sub, realMat_pullback, squaredEnergy_pullback, sub_nonneg]
    at nonneg

private theorem through_apply (p : Peripheral) (b : Bridge) (v : Fin 5) (y : Fin 5 → ℝ) :
    realMat (through p b v) *ᵥ y = vertex p.other v (transfer.bridge p b y) := by
  rw [← bridge_eq]
  simp only [through, mulᵣ_eq, realMat_mul, ← mulVec_mulVec]
  rfl

private theorem exit_apply (p : Peripheral) (b : Bridge) (v : Fin 5) (y : Fin 5 → ℝ) :
    realMat (exitMatrix p b v) *ᵥ y =
      transfer .center (.outer p.other) (vertex p.other v (transfer.bridge p b y)) := by
  rw [← leave_eq]
  simp only [exitMatrix, mulᵣ_eq, realMat_mul, ← mulVec_mulVec, through_apply]
  rfl

private theorem enter_apply (p : Peripheral) (v : Fin 5) (x : Fin 5 → ℝ) :
    realMat (enterMatrix p v) *ᵥ x =
      pack (vertex p v (transfer (.outer p) .center x), centerRead x) := by
  ext i
  induction i using Fin.lastCases with
  | last =>
    rw [pack_last, centerRead_apply]
    simp [mulVec, dotProduct, real_apply, enterMatrix, lastCases_five]
  | cast i =>
    rw [pack_castSucc, ← enter_eq]
    change (realMat (enterMatrix p v) *ᵥ x) i.castSucc =
      (realMat (tailVertex p false v) *ᵥ (realMat (enter p) *ᵥ x)) i
    rw [mulVec_mulVec, ← realMat_mul, ← mulᵣ_eq]
    have row (j : Fin 5) : realMat (enterMatrix p v) i.castSucc j =
        realMat (mulᵣ (tailVertex p false v) (enter p)) i j := by
      simp [real_apply, enterMatrix]
    simp only [mulVec, dotProduct, row]

private theorem lift_apply (A : Mat 5 5) (y : Fin 5 → ℝ) (e : ℝ) :
    realMat (lift A) *ᵥ pack (y, e) = pack (realMat A *ᵥ y, e) := by
  ext i
  induction i using Fin.lastCases with
  | last =>
    rw [mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp [pack_five, pack_castSucc, lift, real_apply, lastCases_five]
  | cast i =>
    rw [mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp [pack_castSucc, lift, real_apply, mulVec, dotProduct, lastCases_five]

private theorem initial_energy (x : Fin 5 → ℝ) :
    squaredEnergy (realMat initial) x = ((coefficient : ℝ) - (reserve : ℝ)) * centerMetric x x := by
  rw [centerMetric_apply]
  have scale : realMat initial = ((coefficient : ℝ) - (reserve : ℝ)) • realMat G0 := by
    ext i j
    simp [initial, real_apply]
  rw [scale]
  simp only [squaredEnergy, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rfl

private theorem terminal_energy (y : Fin 5 → ℝ) (e : ℝ) :
    squaredEnergy (realMat terminalMatrix) (pack (y, e)) =
      terminal centerMetric centerRead (coefficient : ℝ) (y, e) (y, e) := by
  let a := ((fun i => (f i : ℝ)) ⬝ᵥ y)
  have last : (realMat terminalMatrix *ᵥ pack (y, e)) (Fin.last 5) =
      e - a := by
    rw [mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp [terminalMatrix, real_apply, pack_five, pack_castSucc, lastCases_five, a, dotProduct,
      sub_eq_add_neg, add_comm]
  have top (i : Fin 5) : (realMat terminalMatrix *ᵥ pack (y, e)) i.castSucc =
      (coefficient : ℝ) * (realMat G0 *ᵥ y) i + (f i : ℝ) * (a - e) := by
    rw [mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp [terminalMatrix, real_apply, pack_five, pack_castSucc, lastCases_five, a, mulVec,
      dotProduct, Matrix.vecMulVec_apply, sub_eq_add_neg, add_mul, mul_assoc,
      Finset.sum_add_distrib, Finset.mul_sum, add_assoc]
    rw [← Finset.mul_sum, mul_add, mul_neg]
  rw [terminal_diag, centerMetric_apply, centerRead_apply, squaredEnergy, dotProduct,
    Fin.sum_univ_castSucc]
  simp only [pack_last, pack_castSucc, last, top, mul_add, Finset.sum_add_distrib]
  have lhs : (∑ i, y i * ((coefficient : ℝ) * (realMat G0 *ᵥ y) i)) =
      (coefficient : ℝ) * (y ⬝ᵥ realMat G0 *ᵥ y) := by
    simp only [dotProduct, Finset.mul_sum, mul_left_comm]
  have rhs : (∑ i, y i * ((f i : ℝ) * (a - e))) = a * (a - e) := by
    change (∑ i, y i * ((f i : ℝ) * (a - e))) =
      (∑ i, (f i : ℝ) * y i) * (a - e)
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [lhs, rhs]
  change (coefficient : ℝ) * (y ⬝ᵥ realMat G0 *ᵥ y) + a * (a - e) + e * (e - a) =
    (coefficient : ℝ) * (y ⬝ᵥ realMat G0 *ᵥ y) + (a - e)^2
  ring

/-- The stored matrices satisfy every local gate of the typed manifest. -/
def checked (m : Manifest) : Continuation transfer vertices centerMetric centerRead
    (coefficient : ℝ) (reserve : ℝ) m.start m.layers m.accepts where
  storage _ := formB m
  entry := by
    rintro _ ⟨v, rfl⟩ x
    have h := pull_bound (entry_pos m v) x
    rwa [enter_apply, ← formB_diag, initial_energy] at h
  advance := by
    rintro p j rfl fits b _ ⟨v, rfl⟩ y e
    have h := pull_bound (advance_pos m j fits b v) (pack (y, e))
    rwa [lift_apply, through_apply, ← formB_diag, ← formB_diag] at h
  close := by
    rintro p j rfl fits stop b _ ⟨v, rfl⟩ y e
    have h := pull_bound (close_pos m j fits stop b v) (pack (y, e))
    rwa [lift_apply, exit_apply, terminal_energy, ← formB_diag] at h

theorem excursion_mem_hull (p : Peripheral) (n : ℕ) :
    transfer.excursion p ^ n ∈ convexHull ℝ (vertices p) := by
  let L : Matrix (Fin 5) (Fin 5) ℝ →ₗ[ℝ] Module.End ℝ (Fin 5 → ℝ) :=
    Matrix.toLinAlgEquiv'.toLinearMap
  have h := Set.mem_image_of_mem L (power_mem_coarseHull p n)
  rw [L.image_convexHull, ← Set.range_comp] at h
  rw [excursion_eq, ← map_pow]
  exact h

/-- Every physical depth assignment with three to ten runs has the same positive reserve. -/
theorem strict_slack {p : Peripheral} (runs : Runs p) (min : 3 ≤ runs.switches + 1)
    (max : runs.switches + 1 ≤ 10) (x : Coord .center) :
    (reserve : ℝ) * centerMetric x x ≤
      WhitneyFiniteReturnCover.endpointSlack centerMetric centerRead (coefficient : ℝ)
        LinearMap.id (runs.linearReturn transfer) x x := by
  exact strictRegionBound checked centerMetric_psd (by norm_num [coefficient]) excursion_mem_hull
    runs min max x

theorem gain_bound {p : Peripheral} (runs : Runs p) (min : 3 ≤ runs.switches + 1)
    (max : runs.switches + 1 ≤ 10) (x : Coord .center) :
    let y := runs.linearReturn transfer x
    (centerRead y - centerRead x) ^ 2 ≤
      ((23 / 20 - 1 / 2048) * (187 / 4788) : ℝ) *
        (centerMetric x x - centerMetric y y) := by
  dsimp only
  have h := strict_slack runs min max x
  rw [WhitneyFiniteReturnCover.endpointSlack_diag, RemeshingSignedReturn.lossForm_apply,
    RemeshingSignedReturn.defect_apply] at h
  simp only [LinearMap.id_apply] at h
  have nonneg := mul_nonneg (by norm_num [reserve] : (0 : ℝ) ≤ (reserve : ℝ))
    (centerMetric_psd.nonneg (runs.linearReturn transfer x))
  have c : ((23 / 20 - 1 / 2048) * (187 / 4788) : ℝ) = (coefficient : ℝ) - (reserve : ℝ) := by
    norm_num [coefficient, reserve]
  rw [c]
  linarith only [h, nonneg]

end

end Max.WhitneyStrictRational

/-- info: 'Max.WhitneyStrictRational.gain_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyStrictRational.gain_bound
