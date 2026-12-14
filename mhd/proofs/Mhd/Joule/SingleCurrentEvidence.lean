import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Evidence for single-current heat

Charge uses a face's oriented cells. Heat uses both deposition slots, including
when the slots alias. An unsigned heat identity carries no signs.
-/

namespace Mhd.SingleCurrentEvidence

open Set

noncomputable section

/-- A face has two charge endpoints and two heat slots. The head share is the complement. -/
structure Face (Cell Owner : Type*) where
  tail : Cell
  head : Cell
  tailOwner : Owner
  headOwner : Owner
  tailShare : Icc (0 : ℝ) 1
  resistance : {r : ℝ // 0 < r}

variable {Cell Owner Edge : Type*} [Fintype Edge]

def netInflow [DecidableEq Cell] (faces : Edge → Face Cell Owner) (current : Edge → ℝ)
    (cell : Cell) : ℝ :=
  ∑ e, ((if (faces e).head = cell then current e else 0) -
    (if (faces e).tail = cell then current e else 0))

def Face.weight [DecidableEq Owner] (face : Face Cell Owner) (owner : Owner) : ℝ :=
  (if face.tailOwner = owner then face.tailShare.val else 0) +
  (if face.headOwner = owner then 1 - face.tailShare.val else 0)

theorem Face.weight_nonneg [DecidableEq Owner] (face : Face Cell Owner) (owner : Owner) :
    0 ≤ face.weight owner := by
  unfold Face.weight
  split_ifs <;> linarith only [face.tailShare.property.1, face.tailShare.property.2]

theorem Face.sum_weight [Fintype Owner] [DecidableEq Owner] (face : Face Cell Owner) :
    (∑ owner, face.weight owner) = 1 := by
  simp [Face.weight, Finset.sum_add_distrib]

variable [DecidableEq Owner]

def ownerHeat (faces : Edge → Face Cell Owner) (duration : ℝ) (current : Edge → ℝ)
    (owner : Owner) : ℝ :=
  ∑ e, ((faces e).weight owner * (duration * (faces e).resistance.val)) * current e ^ 2

/-- The total heat identity holds for any signed vector, including an imbalanced one. -/
theorem sum_ownerHeat [Fintype Owner] (faces : Edge → Face Cell Owner) (duration : ℝ)
    (current : Edge → ℝ) :
    (∑ owner, ownerHeat faces duration current owner) =
      ∑ e, (duration * (faces e).resistance.val) * current e ^ 2 := by
  unfold ownerHeat
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, Face.sum_weight, one_mul]

theorem ownerHeat_eq_of_sq_eq (faces : Edge → Face Cell Owner) (duration : ℝ)
    {current other : Edge → ℝ} (same : ∀ e, current e ^ 2 = other e ^ 2) :
    ownerHeat faces duration current = ownerHeat faces duration other := by
  funext owner
  simp only [ownerHeat, same]

/-- An exact zero owner forces zero current on each face with a positive deposit there. -/
theorem current_eq_zero_of_zero_owner (faces : Edge → Face Cell Owner) {duration : ℝ}
    (positive : 0 < duration) (current : Edge → ℝ) {owner : Owner} {e : Edge}
    (zeroHeat : ownerHeat faces duration current owner = 0) (weight : 0 < (faces e).weight owner) :
    current e = 0 := by
  have row_nonneg (f : Edge) : 0 ≤
      ((faces f).weight owner * (duration * (faces f).resistance.val)) * current f ^ 2 :=
    mul_nonneg (mul_nonneg ((faces f).weight_nonneg owner)
      (mul_nonneg positive.le (faces f).resistance.property.le)) (sq_nonneg _)
  have term := (Finset.sum_eq_zero_iff_of_nonneg (fun f _ ↦ row_nonneg f)).mp zeroHeat e
    (Finset.mem_univ e)
  have powerWeight := mul_pos weight (mul_pos positive (faces e).resistance.property)
  have zeroSquare := (mul_eq_zero.mp term).resolve_left powerWeight.ne'
  simpa using zeroSquare

/-- Both slots of a self-loop can contribute to the same owner. -/
theorem loop_deposits_whole [DecidableEq Cell] (face : Face Cell Owner)
    (loop : face.tail = face.head) (sameOwner : face.tailOwner = face.headOwner)
    (duration current : ℝ) :
    (∀ cell, netInflow (fun _ : Unit ↦ face) (fun _ ↦ current) cell = 0) ∧
    ownerHeat (fun _ : Unit ↦ face) duration (fun _ ↦ current) face.tailOwner =
      (duration * face.resistance.val) * current ^ 2 := by
  constructor
  · intro cell
    simp [netInflow, loop]
  · simp [ownerHeat, Face.weight, sameOwner]

/-- Each owner has its own correction bound using that owner's actual slot weights. -/
theorem ownerHeat_correction_bound (faces : Edge → Face Cell Owner) {duration : ℝ}
    (positive : 0 ≤ duration) (current correction : Edge → ℝ) (owner : Owner) :
    |ownerHeat faces duration (current - correction) owner - ownerHeat faces duration current owner| ≤
      ∑ e, ((faces e).weight owner * (duration * (faces e).resistance.val)) *
        (2 * |current e| * |correction e| + correction e ^ 2) := by
  let weight (e : Edge) := (faces e).weight owner * (duration * (faces e).resistance.val)
  rw [ownerHeat, ownerHeat, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun e _ ↦ ?_))
  change |weight e * (current e - correction e) ^ 2 - weight e * current e ^ 2| ≤ _
  have weight_pos : 0 ≤ weight e :=
    mul_nonneg ((faces e).weight_nonneg owner) (mul_nonneg positive (faces e).resistance.property.le)
  rw [← mul_sub, abs_mul, abs_of_nonneg weight_pos]
  apply mul_le_mul_of_nonneg_left _ weight_pos
  calc
    _ = |-(2 * current e * correction e) + correction e ^ 2| := by congr 1; ring
    _ ≤ |-(2 * current e * correction e)| + |correction e ^ 2| := abs_add_le ..
    _ = _ := by
      rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (zero_le_two : 0 ≤ (2 : ℝ)),
        abs_of_nonneg (sq_nonneg (correction e))]

/-- Each face belongs to at most one mode. A face outside the chart has zero current. -/
def disjointCurrent {Mode : Type*} (mode : Edge → Option Mode) (shape : Edge → ℝ)
    (coordinate : Mode → ℝ) (e : Edge) : ℝ :=
  match mode e with
  | none => 0
  | some j => shape e * coordinate j

theorem ownerHeat_disjointChart {Mode : Type*} [Fintype Mode] [DecidableEq Mode]
    (faces : Edge → Face Cell Owner) (duration : ℝ) (owner : Owner)
    (mode : Edge → Option Mode) (shape : Edge → ℝ) (coordinate : Mode → ℝ) :
    ownerHeat faces duration (disjointCurrent mode shape coordinate) owner =
      ∑ j, (∑ e, if mode e = some j then
        ((faces e).weight owner * (duration * (faces e).resistance.val)) * shape e ^ 2 else 0) *
        coordinate j ^ 2 := by
  let weight (e : Edge) := (faces e).weight owner * (duration * (faces e).resistance.val)
  let coeff (e : Edge) (j : Mode) := if mode e = some j then weight e * shape e ^ 2 else 0
  change (∑ e, weight e * disjointCurrent mode shape coordinate e ^ 2) =
    ∑ j, (∑ e, coeff e j) * coordinate j ^ 2
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  cases h : mode e with
  | none => simp [disjointCurrent, coeff, h]
  | some j => simp [disjointCurrent, coeff, h, mul_pow, ite_mul, mul_assoc]

/-- A complete diagonal chart reduces box membership to a linear feasibility problem
in nonnegative squared coordinates. -/
theorem diagonal_box_iff {Mode : Type*} [Fintype Mode]
    (faces : Edge → Face Cell Owner) (duration : ℝ) (allowed : (Edge → ℝ) → Prop)
    (chart : (Mode → ℝ) → (Edge → ℝ)) (coeff : Owner → Mode → ℝ)
    (complete : ∀ current, allowed current ↔ ∃ coordinates, chart coordinates = current)
    (diagonal : ∀ coordinates owner,
      ownerHeat faces duration (chart coordinates) owner = ∑ j, coeff owner j * coordinates j ^ 2)
    (lower upper : Owner → ℝ) :
    (∃ current, allowed current ∧
      ∀ owner, ownerHeat faces duration current owner ∈ Icc (lower owner) (upper owner)) ↔
    (∃ squared : Mode → ℝ, (∀ j, 0 ≤ squared j) ∧
      ∀ owner, (∑ j, coeff owner j * squared j) ∈ Icc (lower owner) (upper owner)) := by
  constructor
  · rintro ⟨current, allowedCurrent, heat⟩
    obtain ⟨coordinates, rfl⟩ := (complete current).mp allowedCurrent
    exact ⟨fun j ↦ coordinates j ^ 2, fun _ ↦ sq_nonneg _, fun owner ↦
      diagonal coordinates owner ▸ heat owner⟩
  · rintro ⟨squared, nonneg, heat⟩
    let coordinates (j : Mode) := Real.sqrt (squared j)
    refine ⟨chart coordinates, (complete _).mpr ⟨coordinates, rfl⟩, fun owner ↦ ?_⟩
    rw [diagonal]
    simpa only [coordinates, Real.sq_sqrt (nonneg _)] using heat owner

private def parallelFaces (_ : Fin 2) : Face (Fin 2) (Fin 2) where
  tail := 0
  head := 1
  tailOwner := 0
  headOwner := 1
  tailShare := ⟨1 / 2, by norm_num [mem_Icc]⟩
  resistance := ⟨1, by norm_num⟩

private def circulation (e : Fin 2) : ℝ := if e = 0 then 1 else -1

/-- Flipping one of two parallel currents preserves heat and breaks continuity. -/
theorem unsigned_parallel_collision :
    (∀ cell, netInflow parallelFaces circulation cell = 0) ∧
    ownerHeat parallelFaces 1 circulation = ownerHeat parallelFaces 1 (fun _ ↦ 1) ∧
    netInflow parallelFaces (fun _ ↦ 1) 1 = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro cell
    fin_cases cell <;> norm_num [netInflow, parallelFaces, circulation, Fin.sum_univ_two]
  · apply ownerHeat_eq_of_sq_eq
    intro e
    fin_cases e <;> norm_num [circulation]
  · norm_num [netInflow, parallelFaces, Fin.sum_univ_two]

end

/-- info: 'Mhd.SingleCurrentEvidence.sum_ownerHeat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_ownerHeat

/-- info: 'Mhd.SingleCurrentEvidence.current_eq_zero_of_zero_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms current_eq_zero_of_zero_owner

/-- info: 'Mhd.SingleCurrentEvidence.ownerHeat_correction_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ownerHeat_correction_bound

/-- info: 'Mhd.SingleCurrentEvidence.diagonal_box_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diagonal_box_iff

/-- info: 'Mhd.SingleCurrentEvidence.ownerHeat_disjointChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ownerHeat_disjointChart

/-- info: 'Mhd.SingleCurrentEvidence.unsigned_parallel_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unsigned_parallel_collision

end Mhd.SingleCurrentEvidence
