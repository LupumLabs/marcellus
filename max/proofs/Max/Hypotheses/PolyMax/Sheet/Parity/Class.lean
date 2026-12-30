import Max.Hypotheses.PolyMax.Sheet.Parity.Cut

/-! # Sizes of the anchored parity classes -/

namespace Max.Hypotheses.PolyMax.Sheet.Parity

open Relative Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n}

abbrev Class (j : Fin n) (c : ℝ) := {s : Anchored j // sign s = c}

def original (j : Fin n) : Class j 1 :=
  ⟨⟨fun _ => true,rfl⟩,by simp [sign,polarity]⟩

theorem sign_sq (s : Anchored j) : sign s ^ 2 = 1 := by
  rw [sign,← prod_pow]
  refine prod_eq_one fun i _ => ?_
  cases s.val i.val <;> norm_num [polarity]

private def toggle (i : Ratio j) (s : Anchored j) : Anchored j :=
  ⟨fun k => if k = i.val then !(s.val k) else s.val k,by simp [Ne.symm i.property,s.property]⟩

private theorem toggle_twice (i : Ratio j) : Function.Involutive (toggle i) := by
  intro s
  ext k
  by_cases h : k = i.val <;> simp [toggle,h]

private theorem toggle_sign (i : Ratio j) (s : Anchored j) : sign (toggle i s) = -sign s := by
  have eq : ∏ a ∈ univ.erase i, polarity ((toggle i s).val a.val) =
      ∏ a ∈ univ.erase i, polarity (s.val a.val) := by
    refine prod_congr rfl fun k hk => ?_
    have ne : k.val ≠ i.val := fun h => (mem_erase.mp hk).1 (Subtype.ext h)
    simp [toggle,ne]
  rw [sign,sign,← mul_prod_erase _ _ (mem_univ i),eq,
    ← mul_prod_erase _ (fun a : Ratio j => polarity (s.val a.val)) (mem_univ i),← neg_mul]
  cases hs : s.val i.val <;> simp [toggle,polarity,hs]

/-- For a single site only the positive class is present. -/
theorem original_card (j : Fin n) : Fintype.card (Class j 1) = 2^(n-2) := by
  have h := anchored_card j
  by_cases hn : 2 ≤ n
  · obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Ratio j) by rw [card]; omega)
    let e : Class j 1 ≃ {s : Anchored j // ¬sign s = 1} :=
      Equiv.subtypeEquiv (toggle_twice i).toPerm (by
        intro s
        change sign s = 1 ↔ ¬sign (toggle i s) = 1
        rw [toggle_sign]
        rcases sq_eq_one_iff.mp (sign_sq s) with u|u <;> norm_num [u])
    have hc := Fintype.card_congr e
    rw [Fintype.card_subtype_compl (fun s : Anchored j => sign s = 1)] at hc
    change Fintype.card (Class j 1) = Fintype.card (Anchored j) - Fintype.card (Class j 1) at hc
    have pow : 2^n = 2^(n-2) * 4 := by
      conv => lhs; rw [← Nat.sub_add_cancel hn,pow_add]
      rfl
    omega
  have pos := Fintype.card_pos_iff.mpr (Nonempty.intro (original j))
  have sub := Fintype.card_le_of_injective (fun s : Class j 1 => s.val) Subtype.val_injective
  have := j.isLt
  have : 2^n = 2 := by rw [show n = 1 by omega,pow_one]
  rw [show n-2 = 0 by omega,pow_zero]
  omega

end
end Max.Hypotheses.PolyMax.Sheet.Parity
