import Max.Hypotheses.PolyMax.Bidegree.Kernel
import Max.Hypotheses.PolyMax.Bidegree.Truncated
import Max.Hypotheses.PolyMax.Sheet.Augmented
import Max.Hypotheses.PolyMax.Sheet.Orientation

/-! # A truncated count for sheets of one parity

The three spatial directions cost a fixed (6,15) multiplier. After
the column costs, at most m+24 ratio degrees remain in both endpoints
together. One endpoint therefore has degree at most ⌊(m+24)/2⌋.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Parity

open Bidegree Relative

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n}

/-- Product of the non-anchor signs. -/
def sign (s : Anchored j) : ℝ := ∏ i : Ratio j, polarity (s.val i.val)

def budget (n : ℕ) : ℕ := Truncated.cut (n-1) ((n-1+24)/2)

theorem card (j : Fin n) : Fintype.card (Ratio j) = n-1 := by
  rw [Fintype.card_subtype_compl (fun i => i = j),Fintype.card_subtype_eq,Fintype.card_fin]

private theorem total (j : Fin n) :
    (∑ i, degrees j i) = (5 + Fintype.card (Ratio j),9 + 2 * Fintype.card (Ratio j)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_option]
  simp [degrees,Prod.mk_add_mk,Nat.mul_comm]

/-- Extra bidegree (4k,16k) can be spent on a sign test. -/
theorem split (j : Fin n) (k : ℕ) (a b : Degree)
    (le : a + b + (Fintype.card Spatial,Fintype.card (Ratio j)) ≤
      ((6,15) + ((4*k,16*k) : Degree)) + ∑ i, degrees j i) :
    let m := Fintype.card (Ratio j)
    a ≤ (m+7+4*k,(m+24+16*k)/2) ∨ b ≤ (m+7+4*k,(m+24+16*k)/2) := by
  rw [total] at le
  have h₁ := le.1
  have h₂ := le.2
  simp only [Prod.fst_add,Prod.snd_add,Spatial,Fintype.card_option,Fintype.card_fin] at h₁ h₂
  by_cases h : a.2 ≤ (Fintype.card (Ratio j)+24+16*k)/2
  · exact Or.inl ⟨by dsimp; omega,h⟩
  exact Or.inr ⟨by dsimp; omega,by dsimp; omega⟩

/-- A common parity makes the oriented kernel positive on the selected lifts. -/
theorem lifted {ι : Type} {mask : ι → Anchored j} {c : ℝ}
    (same : ∀ i, sign (mask i) = c) : LiftedBound mask (budget n) := by
  intro p q t ht K _ s y z inj roots simple
  let r (i : Spatial ⊕ Ratio j) : ℝ := (Fintype.equivFin _ i).val
  have hr : Function.Injective r := fun _ _ he =>
    (Fintype.equivFin _).injective (Fin.ext (Nat.cast_injective (R := ℝ) he))
  let m := Fintype.card (Ratio j)
  let h := (m+24)/2
  have red := truncated_reduces (α := Spatial) (by simp [Spatial]) hr (degrees j)
    rfl (fun _ => rfl) (fun _ => rfl) (h := h) (by dsimp [h]; omega)
  rw [budget,← card j]
  apply bound_at (F := system p q j t) (x := z) red _ _ roots simple
  · intro i
    rw [model_d]
    exact system_degrees p q j t i
  refine interpolates_of_orientation (F := system p q j t) (system_degrees p q j t)
    ((level _ _ _).smul_mem c (Orientation.degree p q j t)) (by
      simpa only [Nat.mul_zero,Nat.add_zero,Prod.mk_add_mk] using split j 0) inj roots ?_
  intro i
  have pos : 0 < Orientation.H p q j t (z i) * (jacobian (system p q j t) (z i)).det *
      sign (mask (s i)) := Orientation.signed ht (simple i)
  rw [same] at pos
  simpa only [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_comm,mul_left_comm] using pos

end
end Max.Hypotheses.PolyMax.Sheet.Parity
