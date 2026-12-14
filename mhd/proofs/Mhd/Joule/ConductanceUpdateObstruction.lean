import Mhd.Joule.ConductanceUpdateAlgebra
import Mhd.LocalHeat.LocalHeatProjection
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.BigOperators
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring

/-! # Proper marked-edge determinants omit a signed interaction

The sign of a three-edge interaction appears in the full signed transfer block.
Two positive conductance assignments on the same complete graph give an example
where that sign is invisible to all singleton and pair determinant responses.
-/

namespace Mhd.ConductanceUpdateObstruction

open ConductanceUpdateAlgebra Matrix

/-- A symmetric three-slot transfer block, in the order of its marked edges. -/
def threeSlot {R : Type*} (a b c x y z : R) : Matrix (Fin 3) (Fin 3) R :=
  !![a, x, y; x, b, z; y, z, c]

/-- The determinant polynomial in the three signed conductance increments. -/
def determinantResponse {R : Type*} [CommRing R] (T : Matrix (Fin 3) (Fin 3) R)
    (δ : Fin 3 → R) : R := (1 + diagonal δ * T).det

/-- Flipping the interaction between the last two marks changes only the cubic term. -/
theorem three_slot_determinant_difference {R : Type*} [CommRing R]
    (a b c x y z : R) (δ : Fin 3 → R) :
    determinantResponse (threeSlot a b c x y z) δ -
      determinantResponse (threeSlot a b c x y (-z)) δ = 4 * δ 0 * δ 1 * δ 2 * x * y * z := by
  simp [determinantResponse, threeSlot, Matrix.det_fin_three, Matrix.diagonal_mul]
  ring

theorem three_slot_determinant_agrees {R : Type*} [CommRing R]
    (a b c x y z : R) (δ : Fin 3 → R) (omitted : ∃ i, δ i = 0) :
    determinantResponse (threeSlot a b c x y z) δ =
      determinantResponse (threeSlot a b c x y (-z)) δ := by
  apply sub_eq_zero.mp
  rw [three_slot_determinant_difference]
  obtain ⟨i, hi⟩ := omitted
  fin_cases i
  · change δ 0 = 0 at hi
    simp [hi]
  · change δ 1 = 0 at hi
    simp [hi]
  · change δ 2 = 0 at hi
    simp [hi]

namespace CompleteSix

/-- The first three edges are the marks `(0,1)`, `(2,3)`, `(4,5)`.
All remaining edges connect the three marked pairs, in the order shown here. -/
def tail : Fin 15 → Fin 6 := ![0, 2, 4, 0, 0, 1, 1, 0, 0, 1, 1, 2, 2, 3, 3]

def head : Fin 15 → Fin 6 := ![1, 3, 5, 2, 3, 2, 3, 4, 5, 4, 5, 4, 5, 4, 5]

theorem increasing_orientation : ∀ e, tail e < head e := by decide

theorem complete_topology (u v : Fin 6) (increasing : u < v) : ∃! e, tail e = u ∧ head e = v := by
  let matching (u v : Fin 6) := Finset.univ.filter (fun e ↦ tail e = u ∧ head e = v)
  have count : ∀ u v : Fin 6, u < v → (matching u v).card = 1 := by
    unfold matching
    decide +kernel
  obtain ⟨e, singleton⟩ := Finset.card_eq_one.mp (count u v increasing)
  have belongs : e ∈ matching u v := by rw [singleton]; exact Finset.mem_singleton_self e
  refine ⟨e, (Finset.mem_filter.mp belongs).2, fun f hf ↦ ?_⟩
  have member : f ∈ matching u v := Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩
  rwa [singleton, Finset.mem_singleton] at member

/-- Ground vertex `5` and use signed head-minus-tail incidence. -/
def incidence : Matrix (Fin 5) (Fin 15) ℚ :=
  fun i e ↦ (if head e = i.castSucc then 1 else 0) - (if tail e = i.castSucc then 1 else 0)

def mark (i : Fin 3) : Fin 15 := i.castAdd 12

def probes : Matrix (Fin 5) (Fin 3) ℚ := incidence.submatrix id mark

/-- A change of the cross-edge conductances flips the sign of the interaction of marks `1` and `2`. -/
def conductance (negative : Bool) : Fin 15 → ℚ :=
  if negative then
    ![1, 1, 1, 7 / 6, 1 / 18, 1 / 18, 7 / 6, 7 / 6, 1 / 18, 1 / 18, 7 / 6,
      1 / 18, 7 / 6, 7 / 6, 1 / 18]
  else
    ![1, 1, 1, 13 / 14, 3 / 14, 3 / 14, 13 / 14, 13 / 14, 3 / 14, 3 / 14, 13 / 14,
      13 / 14, 3 / 14, 3 / 14, 13 / 14]

theorem conductance_pos (negative : Bool) : ∀ e, 0 < conductance negative e := by
  cases negative <;> decide +kernel

def grounded (c : Fin 15 → ℚ) : Matrix (Fin 5) (Fin 5) ℚ := incidence * diagonal c * incidenceᵀ

def anchor (negative : Bool) : Matrix (Fin 5) (Fin 5) ℚ := grounded (conductance negative)

private def groundEdge : Fin 5 → Fin 15 := ![8, 10, 12, 14, 2]

private theorem ground_drop (p : Fin 5 → ℚ) (i : Fin 5) :
    (incidenceᵀ *ᵥ p) (groundEdge i) = -p i := by
  have column (j : Fin 5) : incidence j (groundEdge i) = if j = i then -1 else 0 := by
    fin_cases i <;> fin_cases j <;> decide +kernel
  simp [mulVec, dotProduct, column, ite_mul]

theorem grounded_isUnit {c : Fin 15 → ℚ} (positive : ∀ e, 0 < c e) : IsUnit (grounded c) := by
  have kernel (p : Fin 5 → ℚ) (zero : grounded c *ᵥ p = 0) : p = 0 := by
    let d := incidenceᵀ *ᵥ p
    have energy : ∑ e, c e * (d e) ^ 2 = 0 := calc
      _ = d ⬝ᵥ (diagonal c *ᵥ d) := by
        simp only [dotProduct, mulVec_diagonal]
        apply Finset.sum_congr rfl
        intro e _
        ring
      _ = p ⬝ᵥ (grounded c *ᵥ p) := by
        have transposeAction : p ᵥ* incidence = d := by
          simpa only [transpose_transpose] using Matrix.vecMul_transpose incidenceᵀ p
        conv_rhs => rw [grounded, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, transposeAction]
      _ = 0 := by rw [zero, dotProduct_zero]
    funext i
    have term := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ ↦
      mul_nonneg (positive e).le (sq_nonneg (d e)))).1 energy (groundEdge i) (Finset.mem_univ _)
    have vanishes : d (groundEdge i) = 0 := by
      by_contra h
      exact pow_ne_zero 2 h ((mul_eq_zero.mp term).resolve_left (positive (groundEdge i)).ne')
    exact neg_eq_zero.mp (by simpa only [d, ground_drop] using vanishes)
  apply mulVec_injective_iff_isUnit.mp
  intro p q equal
  apply sub_eq_zero.mp (kernel (p - q) ?_)
  rw [mulVec_sub, equal, sub_self]

def edgeIncrement (δ : Fin 3 → ℚ) (e : Fin 15) : ℚ :=
  if h : e.val < 3 then δ ⟨e.val, h⟩ else 0

def editedConductance (negative : Bool) (δ : Fin 3 → ℚ) : Fin 15 → ℚ :=
  conductance negative + edgeIncrement δ

theorem edited_conductance_pos (negative : Bool) (δ : Fin 3 → ℚ) (nonneg : ∀ i, 0 ≤ δ i) (e : Fin 15) :
    0 < editedConductance negative δ e := by
  have h : 0 ≤ edgeIncrement δ e := by
    unfold edgeIncrement
    split
    · exact nonneg _
    · exact le_rfl
  exact add_pos_of_pos_of_nonneg (conductance_pos negative e) h

/-- The marked algebraic update is the grounded operator of the edited graph. -/
theorem updated_eq_grounded (negative : Bool) (δ : Fin 3 → ℚ) :
    updated (anchor negative) probes (diagonal δ) = grounded (editedConductance negative δ) := by
  have increment : incidence * diagonal (edgeIncrement δ) * incidenceᵀ =
      probes * diagonal δ * probesᵀ := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [mul_diagonal, transpose_apply, probes, submatrix_apply, id_eq]
    rw [Fin.sum_univ_add (a := 3) (b := 12)]
    simp [mark, edgeIncrement]
  have diagonals : diagonal (editedConductance negative δ) =
      diagonal (conductance negative) + diagonal (edgeIncrement δ) := (diagonal_add _ _).symm
  rw [grounded, diagonals, Matrix.mul_add, Matrix.add_mul, increment]
  rfl

/-- Determinant ratios of actual grounded updates are the marked determinant polynomials. -/
theorem grounded_determinant_ratio (negative : Bool) (δ : Fin 3 → ℚ) :
    (grounded (editedConductance negative δ)).det / (anchor negative).det =
      determinantResponse (transfer (anchor negative) probes probes) δ := by
  have detUnit := (anchor negative).isUnit_iff_isUnit_det.mp (grounded_isUnit (conductance_pos negative))
  have nonzero : (anchor negative).det ≠ 0 := detUnit.ne_zero
  rw [← updated_eq_grounded, updated, Matrix.mul_assoc, Matrix.det_add_mul _ _ detUnit]
  simp only [determinantResponse, transfer, Matrix.mul_assoc]
  rw [mul_comm (anchor negative).det, mul_div_cancel_right₀ _ nonzero]

private def potentials (negative : Bool) : Matrix (Fin 5) (Fin 3) ℚ :=
  if negative then
    !![-3 / 10, 0, -3 / 10;
      1 / 5, 1 / 10, -1 / 5;
      -1 / 10, -1 / 5, -1 / 5;
      0, 3 / 10, -3 / 10;
      -1 / 10, 1 / 10, -1 / 2]
  else
    !![-3 / 10, -1 / 10, -3 / 10;
      1 / 5, 0, -1 / 5;
      -1 / 10, -3 / 10, -3 / 10;
      0, 1 / 5, -1 / 5;
      -1 / 10, -1 / 10, -1 / 2]

private theorem potential_solves (negative : Bool) : anchor negative * potentials negative = probes := by
  have entry (i j : Fin 5) :
      anchor negative i j = ∑ e, incidence i e * conductance negative e * incidence j e := by
    rw [anchor, grounded, Matrix.mul_apply]
    simp only [mul_diagonal, transpose_apply]
  ext i j
  simp only [Matrix.mul_apply, entry]
  cases negative <;> fin_cases i <;> fin_cases j <;> decide +kernel

def markedTransfer (negative : Bool) : Matrix (Fin 3) (Fin 3) ℚ :=
  threeSlot (1 / 2) (1 / 2) (1 / 2) (1 / 10) (1 / 10) (if negative then -1 / 10 else 1 / 10)

theorem marked_transfer (negative : Bool) :
    transfer (anchor negative) probes probes = markedTransfer negative := by
  have unit := (anchor negative).isUnit_iff_isUnit_det.mp (grounded_isUnit (conductance_pos negative))
  have entries : (anchor negative)⁻¹ * probes = potentials negative := by
    conv_lhs => rw [← potential_solves negative]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ unit, Matrix.one_mul]
  rw [transfer, Matrix.mul_assoc, entries]
  ext i j
  cases negative <;> fin_cases i <;> fin_cases j <;> decide +kernel

theorem marked_first_row_agrees (i : Fin 3) :
    transfer (anchor false) probes probes 0 i = transfer (anchor true) probes probes 0 i := by
  rw [marked_transfer, marked_transfer]
  fin_cases i <;> rfl

/-- Every polynomial for a singleton or pair of marks agrees between the two graphs. -/
theorem proper_determinant_ratios_agree (δ : Fin 3 → ℚ) (omitted : ∃ i, δ i = 0) :
    (grounded (editedConductance false δ)).det / (anchor false).det =
      (grounded (editedConductance true δ)).det / (anchor true).det := by
  rw [grounded_determinant_ratio, grounded_determinant_ratio, marked_transfer, marked_transfer]
  simpa [markedTransfer, neg_div] using three_slot_determinant_agrees
    (1 / 2 : ℚ) (1 / 2) (1 / 2) (1 / 10) (1 / 10) (1 / 10) δ omitted

/-- The full unit-increase determinant ratios expose the signed cubic term. -/
theorem full_determinant_ratios :
    (grounded (editedConductance false 1)).det / (anchor false).det = 833 / 250 ∧
      (grounded (editedConductance true 1)).det / (anchor true).det = 416 / 125 := by
  rw [grounded_determinant_ratio, grounded_determinant_ratio, marked_transfer, marked_transfer]
  simp only [determinantResponse, Matrix.det_fin_three]
  decide +kernel

def frozenCurrent : Fin 15 → ℚ := Pi.single 0 1

def demand : Fin 5 → ℚ := incidence *ᵥ frozenCurrent

private theorem demand_eq : demand = probes *ᵥ (Pi.single 0 1 : Fin 3 → ℚ) := by
  rw [demand, frozenCurrent, mulVec_single_one, mulVec_single_one]
  rfl

/-- Both anchors give the same signed marked drops under the frozen unit-edge demand. -/
theorem anchor_frozen_drops (negative : Bool) :
    signedDrop (anchor negative) probes demand = ![1 / 2, 1 / 10, 1 / 10] := by
  rw [demand_eq, ← transfer_action, marked_transfer, mulVec_single_one]
  funext i
  cases negative <;> fin_cases i <;> rfl

def fullUpdateDrops (negative : Bool) : Fin 3 → ℚ :=
  if negative then ![17 / 52, 5 / 104, 5 / 104] else ![39 / 119, 5 / 119, 5 / 119]

theorem full_update_signedDrop (negative : Bool) :
    signedDrop (grounded (editedConductance negative 1)) probes demand = fullUpdateDrops negative := by
  let c := editedConductance negative 1
  have oldUnit : IsUnit (anchor negative) := grounded_isUnit (conductance_pos negative)
  have update : updated (anchor negative) probes (1 : Matrix (Fin 3) (Fin 3) ℚ) = grounded c := by
    rw [← diagonal_one]
    exact updated_eq_grounded negative 1
  have newUnit : IsUnit (updated (anchor negative) probes (1 : Matrix (Fin 3) (Fin 3) ℚ)) := by
    rw [update]
    exact grounded_isUnit (edited_conductance_pos negative 1 (fun _ ↦ zero_le_one))
  have oldDrop : signedDrop (anchor negative) probes demand = markedTransfer negative *ᵥ Pi.single 0 1 := by
    rw [demand_eq, ← transfer_action, marked_transfer]
  have solve : smallMatrix (anchor negative) probes 1 *ᵥ fullUpdateDrops negative =
      signedDrop (anchor negative) probes demand := by
    rw [smallMatrix, inv_one, marked_transfer, oldDrop]
    funext i
    cases negative <;> fin_cases i <;> decide +kernel
  rw [← update, updated_signedDrop_of_solve oldUnit newUnit isUnit_one probes solve]
  simp only [smallMatrix, inv_one, add_mulVec, one_mulVec] at solve
  rw [← solve, add_sub_cancel_right]

/-- Correct the frozen current by the gradient for the given material. -/
private noncomputable def correctedCurrent (c : Fin 15 → ℚ) : Fin 15 → ℚ :=
  frozenCurrent - diagonal c *ᵥ signedDrop (grounded c) incidence demand

/-- Unit time and unit weight on the first marked edge. -/
private noncomputable def selectedHeat (c : Fin 15 → ℚ) : ℚ := (correctedCurrent c 0)^2 / c 0

private theorem full_update_heat :
    selectedHeat (editedConductance false 1) = 1681 / 28322 ∧
      selectedHeat (editedConductance true 1) = 81 / 1352 := by
  have first (c : Fin 15 → ℚ) :
      signedDrop (grounded c) incidence demand 0 = signedDrop (grounded c) probes demand 0 := by
    simp only [signedDrop, probes, mulVec, dotProduct, transpose_apply, submatrix_apply, id_eq]
    rfl
  simp only [selectedHeat, correctedCurrent, Pi.sub_apply, mulVec_diagonal, first, full_update_signedDrop]
  decide +kernel

open LocalHeatAdjoint

/-- The real heat model uses the same complete topology and inverse conductances as resistances. -/
noncomputable def graph (c : Fin 15 → ℚ) (positive : ∀ e, 0 < c e) : Graph (Fin 6) (Fin 15) where
  tail := tail
  head := head
  resistance e := (c e : ℝ)⁻¹
  resistance_pos e := inv_pos.mpr (by exact_mod_cast positive e)

private theorem cast_incidence {c : Fin 15 → ℚ} (positive : ∀ e, 0 < c e) (i : Fin 5) (e : Fin 15) :
    (incidence i e : ℝ) = (graph c positive).incidence i.castSucc e := by
  simp only [incidence, Graph.incidence, graph, Rat.cast_sub]
  by_cases h : head e = i.castSucc <;> by_cases t : tail e = i.castSucc <;> simp [h, t]

private noncomputable def liftPotential (p : Fin 5 → ℚ) : Fin 6 → ℝ :=
  Fin.lastCases 0 (fun i ↦ (p i : ℝ))

private theorem cast_gradient {c : Fin 15 → ℚ} (positive : ∀ e, 0 < c e) (p : Fin 5 → ℚ)
    (e : Fin 15) : (graph c positive).gradient (liftPotential p) e =
      ((diagonal c *ᵥ (incidenceᵀ *ᵥ p)) e : ℝ) := by
  rw [Graph.gradient, mulVec_diagonal]
  change _ / (c e : ℝ)⁻¹ = _
  rw [div_inv_eq_mul, Rat.cast_mul, mul_comm (c e : ℝ)]
  congr 1
  simp only [mulVec, dotProduct, transpose_apply, liftPotential]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, mul_zero, add_zero, Rat.cast_sum,
    Rat.cast_mul, cast_incidence positive]

private theorem cast_divergence {c : Fin 15 → ℚ} (positive : ∀ e, 0 < c e) (x : Fin 15 → ℚ)
    (i : Fin 5) : (graph c positive).divergence (fun e ↦ (x e : ℝ)) i.castSucc =
      ((incidence *ᵥ x) i : ℝ) := by
  simp only [Graph.divergence, mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul, cast_incidence positive]

private noncomputable def graphCorrection (c : Fin 15 → ℚ) (positive : ∀ e, 0 < c e) :
    Correction (graph c positive) ((graph c positive).divergence (fun e ↦ (frozenCurrent e : ℝ))) where
  potential := liftPotential ((grounded c)⁻¹ *ᵥ demand)
  feasible := by
    let G := graph c positive
    let p := (grounded c)⁻¹ *ᵥ demand
    let f := diagonal c *ᵥ (incidenceᵀ *ᵥ p)
    change G.divergence (G.gradient (liftPotential p)) =
      G.divergence (fun e ↦ (frozenCurrent e : ℝ))
    rw [funext (cast_gradient positive p)]
    have balance : incidence *ᵥ f = demand := by
      dsimp only [f]
      rw [mulVec_mulVec, mulVec_mulVec]
      change grounded c *ᵥ ((grounded c)⁻¹ *ᵥ demand) = demand
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _
        ((grounded c).isUnit_iff_isUnit_det.mp (grounded_isUnit positive)), one_mulVec]
    have groundedBalance (v : Fin 5) : G.divergence (fun e ↦ (f e : ℝ)) v.castSucc =
        G.divergence (fun e ↦ (frozenCurrent e : ℝ)) v.castSucc := by
      rw [cast_divergence positive, cast_divergence positive, balance, demand]
    funext v
    refine Fin.lastCases ?_ groundedBalance v
    have left := G.sum_divergence (fun e ↦ (f e : ℝ))
    have right := G.sum_divergence (fun e ↦ (frozenCurrent e : ℝ))
    rw [Fin.sum_univ_castSucc] at left right
    rw [Finset.sum_congr rfl (fun i _ ↦ groundedBalance i)] at left
    linarith only [left, right]

/-- The same edge heat after the exact real graph correction. -/
noncomputable def graphSelectedHeat (c : Fin 15 → ℚ) (positive : ∀ e, 0 < c e) : ℝ :=
  let G := graph c positive
  let j : Fin 15 → ℝ := fun e ↦ (frozenCurrent e : ℝ)
  G.regionHeat (Pi.single 0 1) 1 (j - (G.correctionOfFeasible (x := j) rfl).current)

private theorem graph_selected_heat_eq (c : Fin 15 → ℚ) (positive : ∀ e, 0 < c e) :
    graphSelectedHeat c positive = (selectedHeat c : ℝ) := by
  let G := graph c positive
  let j : Fin 15 → ℝ := fun e ↦ (frozenCurrent e : ℝ)
  let exactCurrent := (graphCorrection c positive).current
  have corrected (e : Fin 15) : (j - exactCurrent) e = (correctedCurrent c e : ℝ) := by
    change (frozenCurrent e : ℝ) - G.gradient (liftPotential ((grounded c)⁻¹ *ᵥ demand)) e = _
    rw [cast_gradient positive]
    simp only [correctedCurrent, Pi.sub_apply, signedDrop, Rat.cast_sub]
  have region : G.regionHeat (Pi.single 0 1) 1 (j - exactCurrent) =
      G.resistance 0 * (j - exactCurrent) 0 * (j - exactCurrent) 0 := by
    simp only [Graph.regionHeat, Graph.regionCross, Graph.energyPair, Graph.weightedCurrent, one_mul]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro e _ different
      simp [Pi.single_eq_of_ne different]
    · simp
  change G.regionHeat (Pi.single 0 1) 1 (j - (G.correctionOfFeasible (x := j) rfl).current) = _
  rw [(G.correctionOfFeasible (x := j) rfl).current_unique (graphCorrection c positive)]
  change G.regionHeat (Pi.single 0 1) 1 (j - exactCurrent) = _
  rw [region, corrected]
  simp only [G, graph, selectedHeat, Rat.cast_div, Rat.cast_pow]
  ring

noncomputable def fullUpdateGraphHeat (negative : Bool) : ℝ :=
  graphSelectedHeat (editedConductance negative 1) (edited_conductance_pos negative 1 (fun _ ↦ zero_le_one))

/-- A common heat ceiling accepts the first full update and rejects the second. -/
theorem full_update_graph_heat :
    fullUpdateGraphHeat false = 1681 / 28322 ∧ fullUpdateGraphHeat true = 81 / 1352 ∧
      fullUpdateGraphHeat false < 4 / 67 ∧ 4 / 67 < fullUpdateGraphHeat true := by
  simp only [fullUpdateGraphHeat, graph_selected_heat_eq, full_update_heat.1, full_update_heat.2]
  norm_num

end CompleteSix

/-- info: 'Mhd.ConductanceUpdateObstruction.three_slot_determinant_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms three_slot_determinant_difference

/-- info: 'Mhd.ConductanceUpdateObstruction.CompleteSix.marked_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompleteSix.marked_transfer

/-- info: 'Mhd.ConductanceUpdateObstruction.CompleteSix.proper_determinant_ratios_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompleteSix.proper_determinant_ratios_agree

/-- info: 'Mhd.ConductanceUpdateObstruction.CompleteSix.full_update_graph_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompleteSix.full_update_graph_heat

end Mhd.ConductanceUpdateObstruction
