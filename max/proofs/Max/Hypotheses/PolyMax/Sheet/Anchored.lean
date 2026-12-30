import Max.Hypotheses.PolyMax.Sheet

/-! # Choosing one representative of each pair of signings -/

namespace Max.Hypotheses.PolyMax.Sheet

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}

abbrev Anchored (j : Fin n) := {s : Signs n // s j = true}

def flip (s : Signs n) : Signs n := fun i => !(s i)

@[simp] theorem flip_flip (s : Signs n) : flip (flip s) = s := by
  ext
  simp [flip]

@[simp] theorem charges_flip (q : Fin n → ℝ) (s : Signs n) :
    charges q (flip s) = -charges q s := by
  ext i
  cases h : s i <;> simp [charges,flip,polarity,h]

def signedPairs (j : Fin n) : Signs n ≃ Anchored j × Bool where
  toFun s := (⟨if s j then s else flip s,by cases h : s j <;> simp [h,flip]⟩,s j)
  invFun z := if z.2 then z.1.val else flip z.1.val
  left_inv s := by cases h : s j <;> simp [h]
  right_inv := by
    rintro ⟨⟨s,h⟩,b⟩
    cases b <;> simp [h,show flip s j = false by simp [flip,h]]

theorem anchored_card (j : Fin n) : Fintype.card (Anchored j) * 2 = 2^n := by
  simpa only [card_signs,Fintype.card_prod,Fintype.card_bool] using
    (Fintype.card_congr (signedPairs j)).symm

theorem anchored_sum (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) :
    (∑ s : Signs n, (isolatedLocus p (charges q s)).ncard) =
      (∑ s : Anchored j, (isolatedLocus p (charges q s)).ncard) * 2 := by
  rw [← Equiv.sum_comp (signedPairs j).symm,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,signedPairs,Equiv.coe_fn_symm_mk,if_true,Bool.false_eq_true,
    if_false,charges_flip,reverse_eq,Finset.sum_add_distrib,mul_two]

/-- The all-positive mask leaves the original signed charges unchanged. -/
theorem le_anchored_sum (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) :
    (isolatedLocus p q).ncard ≤ ∑ s : Anchored j, (isolatedLocus p (charges q s)).ncard := by
  let a : Anchored j := ⟨fun _ => true,rfl⟩
  have h : charges q a = q := by ext; simp [a,charges,polarity]
  simpa only [h] using (Finset.single_le_sum (f := fun s : Anchored j =>
    (isolatedLocus p (charges q s)).ncard) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))

end
end Max.Hypotheses.PolyMax.Sheet
