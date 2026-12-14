import Navier.RegisteredSchur.TraceSchur

/-! The coherent hanging trace also enters the left fine cells' horizontal interface. -/

namespace Navier.RegisteredSchur.CoupledTrace

set_option autoImplicit false
set_option warningAsError true

open TraceSchur
open scoped BigOperators

noncomputable section

/-- Slot eleven is the horizontal interface between the left fine cells. -/
def leftHorizontalSpill (moments : Pair) (i : Fin 13) : Pair :=
  if i = 11 then moments else 0

theorem leftHorizontalSpill_sq (moments : Pair) :
    ∑ i, pairSq (leftHorizontalSpill moments i) = pairSq moments := by
  have at_slot (i : Fin 13) :
      pairSq (leftHorizontalSpill moments i) = if i = 11 then pairSq moments else 0 := by
    by_cases at_side : i = 11 <;> simp [leftHorizontalSpill, at_side, pairSq]
  simp [at_slot]

/-- Apply the hanging recovery to the coupled readout before subtracting the
coherent contribution from the affected ordinary trace. -/
def readCoupled (p : ℕ) (B : Halves → Pair) (spill : Pair → Fin 13 → Pair) (e : EdgeData) : EdgeData :=
  { readTop p B e with ordinary := fun i => e.ordinary i + spill e.coarse i }

private theorem pairSq_le_sum (v w : Pair) : pairSq v ≤ 2 * pairSq (v + w) + 2 * pairSq w := by
  rcases v with ⟨x, y⟩
  rcases w with ⟨u, v⟩
  change x ^ 2 + y ^ 2 ≤ 2 * ((x + u) ^ 2 + (y + v) ^ 2) + 2 * (u ^ 2 + v ^ 2)
  nlinarith only [sq_nonneg (x + 2 * u), sq_nonneg (y + 2 * v)]

theorem edge_recovery_of_coupling {p : ℕ} (hp : 4 ≤ p) (B : Halves → Pair)
    (reverse_bound : ∀ y, pairSq (B y) ≤ 2 * halvesSq y)
    (spill : Pair → Fin 13 → Pair) {κ : ℝ} (κ_nonneg : 0 ≤ κ)
    (spill_bound : ∀ v, ∑ i, pairSq (spill v i) ≤ κ * pairSq v) (e : EdgeData) :
    edgeSq e ≤ (48 * (1 + 2 * κ)) * edgeSq (readCoupled p B spill e) := by
  let measured := readCoupled p B spill e
  have ordinary : (∑ i, pairSq (e.ordinary i)) ≤
      2 * (∑ i, pairSq (measured.ordinary i)) + 2 * κ * pairSq e.coarse := by
    calc
      _ ≤ ∑ i, (2 * pairSq (measured.ordinary i) + 2 * pairSq (spill e.coarse i)) :=
        Finset.sum_le_sum fun i _ => pairSq_le_sum (e.ordinary i) (spill e.coarse i)
      _ = 2 * (∑ i, pairSq (measured.ordinary i)) + 2 * (∑ i, pairSq (spill e.coarse i)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by linarith only [spill_bound e.coarse]
  have hanging : pairSq e.coarse + halvesSq e.halves ≤
      48 * (pairSq measured.coarse + halvesSq measured.halves) :=
    hanging_recovery hp B reverse_bound e.coarse e.halves
  have gain : 0 ≤ 1 + 2 * κ := by linarith only [κ_nonneg]
  have ordinary_sq : 0 ≤ ∑ i, pairSq (measured.ordinary i) := by
    unfold pairSq
    positivity
  have halves_sq : 0 ≤ halvesSq e.halves := by unfold halvesSq pairSq; positivity
  have factor_ge : 2 ≤ 48 * (1 + 2 * κ) := by linarith only [κ_nonneg]
  calc
    edgeSq e ≤ 2 * (∑ i, pairSq (measured.ordinary i)) +
        (1 + 2 * κ) * (pairSq e.coarse + halvesSq e.halves) := by
      unfold edgeSq
      nlinarith only [ordinary, mul_nonneg κ_nonneg halves_sq]
    _ ≤ 2 * (∑ i, pairSq (measured.ordinary i)) +
        (48 * (1 + 2 * κ)) * (pairSq measured.coarse + halvesSq measured.halves) := by
      linarith only [mul_le_mul_of_nonneg_left hanging gain]
    _ ≤ _ := by
      change _ ≤ (48 * (1 + 2 * κ)) * edgeSq measured
      unfold edgeSq
      nlinarith only [mul_le_mul_of_nonneg_right factor_ge ordinary_sq]

end

end Navier.RegisteredSchur.CoupledTrace

/-- info: 'Navier.RegisteredSchur.CoupledTrace.edge_recovery_of_coupling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.CoupledTrace.edge_recovery_of_coupling
