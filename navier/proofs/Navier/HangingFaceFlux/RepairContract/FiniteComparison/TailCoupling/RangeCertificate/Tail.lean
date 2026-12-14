import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate.FiveCell

/-! Optional tail admission uses exactly the 900 original order-eight coefficients after the
weighted transpose has produced the final field. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate

open Matrix

/-- Embed the original order-eight slots in the same cells and components at a higher order. -/
def lowSlot {k : ℕ} (hk : 8 ≤ k) (s : Slot 8) : Slot k :=
  (s.1, match s.2 with
    | .inl (i, j) => .inl (i.castLE (by omega), j.castLE (by omega))
    | .inr (i, j) => .inr (i.castLE (by omega), j.castLE (by omega)))

theorem card_low_slots : Fintype.card (Slot 8) = 900 := by
  simp [Slot, Component, RectangularSweep.Cell, Fintype.card_prod, Fintype.card_sum]

private theorem basisField_lowSlot {k : ℕ} (hk : 8 ≤ k) (s : Slot 8) :
    basisField (lowSlot hk s) = basisField s := by
  rcases s with ⟨c, ⟨i, j⟩ | ⟨i, j⟩⟩ <;> rfl

private theorem evaluate_single {k : ℕ} (s : Slot k) :
    evaluate k (Pi.single s 1) = basisField s := by
  simp [evaluate, Fintype.linearCombination_apply_single]

private theorem inner_basisField {k : ℕ}
    (x : Slot k → ℝ) (j : Slot k) : inner ℝ (evaluate k x) (basisField j) = slotMass j * x j := by
  rw [← evaluate_single, evaluate_inner, massPair, dotProduct_single_one]

/-- The physical order-eight orthogonality test is equivalent to exact zero in all low slots. -/
theorem mem_orderEight_orthogonal_iff {k : ℕ} (hk : 8 ≤ k) (x : Slot k → ℝ) :
    evaluate k x ∈ (evaluate 8).rangeᗮ ↔ ∀ s : Slot 8, x (lowSlot hk s) = 0 := by
  rw [Submodule.mem_orthogonal']
  constructor
  · intro h s
    have hpair := h (basisField s) ⟨Pi.single s 1, evaluate_single s⟩
    rw [← basisField_lowSlot hk s, inner_basisField] at hpair
    exact (mul_eq_zero.mp hpair).resolve_left (by exact_mod_cast (slotMass_pos _).ne')
  · rintro h _ ⟨a, rfl⟩
    rw [show evaluate 8 a = ∑ s, a s • basisField s from Fintype.linearCombination_apply ..,
      inner_sum]
    apply Finset.sum_eq_zero
    intro s _
    rw [real_inner_smul_right, ← basisField_lowSlot hk s, inner_basisField, h s, mul_zero, mul_zero]

/-- Given the native row-kernel identification, the reconstructed field is in the full quotient.
It belongs to the tail exactly when its order-eight rational slots vanish. -/
theorem physicalField_mem_tail_iff {k : ℕ} (hk : 8 ≤ k) {A : Matrix (Row k) (Slot k) ℚ}
    (hrows : ExactNativeRows A) (l : Row k → ℚ) :
    physicalField A l ∈ nativeQuotient k ⊓ (evaluate 8).rangeᗮ ↔
      ∀ s : Slot 8, rangeField slotMass A l (lowSlot hk s) = 0 := by
  rw [Submodule.mem_inf, and_iff_right (physicalField_mem hrows l)]
  simpa [physicalField] using
    mem_orderEight_orthogonal_iff hk (fun j => ((rangeField slotMass A l j : ℚ) : ℝ))

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.RangeCertificate
