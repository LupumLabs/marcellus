import Max.Hypotheses.PolyMax.Projective.Level.Basic
import Max.Hypotheses.PolyMax.Projective.Level.Transfer.Rows

/-! # Counting each level of the missing row through an inversion -/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Level

open Finset Polynomial

set_option autoImplicit false
noncomputable section

variable {n a : ℕ} {t c : Fin (n+1) → ℝ} {α s : ℝ}

/-- Adjacent sign changes; `budget c = changes c / 2`. -/
def changes (c : Fin (n+1) → ℝ) : ℕ :=
  (univ.filter fun i : Fin n => c i.castSucc * c i.succ < 0).card

theorem budget_eq (c : Fin (n+1) → ℝ) : budget c = changes c / 2 := rfl

private theorem sign {x y p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    x * p * (y * q) < 0 ↔ y * x < 0 := by
  rw [show x * p * (y * q) = y * x * (p * q) by ring]
  exact ⟨fun h => neg_of_mul_neg_left h (mul_pos hp hq).le,
    fun h => mul_neg_of_neg_of_pos h (mul_pos hp hq)⟩

/-- The new node adds a sign change exactly when the level has the sign of the last coefficient. -/
theorem changes_coeffs (ht : StrictMono t) (c : Fin (n+1) → ℝ) (α : ℝ) (a : ℕ) (s : ℝ) :
    changes (coeffs t c α a s) = (if 0 < s * c (Fin.last n) then 1 else 0) + changes c := by
  have pos (j : Fin (n+1)) : 0 < (t j - pole t) ^ ((2*a+1 : ℝ) - (2*a+2)*α) :=
    Real.rpow_pos_of_pos (sub_pole_pos ht j) _
  rw [changes,changes,card_filter,card_filter,Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) (if_congr ?_ rfl rfl)
    (Fintype.sum_equiv Fin.revPerm _ _ fun i => if_congr ?_ rfl rfl)
  · rw [Fin.castSucc_zero,coeffs,Fin.cons_zero,Fin.cons_succ,Fin.rev_zero,neg_mul,← mul_assoc,
      neg_lt_zero,mul_pos_iff_of_pos_right (pos _)]
  · rw [← Fin.succ_castSucc,coeffs,Fin.cons_succ,Fin.cons_succ,Fin.revPerm_apply,
      Fin.rev_castSucc,Fin.rev_succ]
    exact sign (pos _) (pos _)

private theorem zero_level (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (ha : 1 ≤ α) (a : ℕ) :
    (level t c α a 0).encard ≤ ((budget c).choose (a+1) : ℕ) := by
  rw [level_zero]
  exact Moments.bound ht nz ha (a+1)

/-- A nonzero level is counted by the sign changes of the transferred coefficients. -/
theorem bound_of_nonzero (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (ha : 1 ≤ α) (a : ℕ)
    (hs : s ≠ 0) :
    (level t c α a s).encard ≤ ((budget (coeffs t c α a s)).choose (a+1) : ℕ) :=
  (encard_le ht c α a s).trans
    (Moments.bound (nodes_strict ht) (coeffs_nonzero ht nz hs α a) ha (a+1))

/-- Every level of the missing row is a full system with one more node. -/
theorem bound (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (ha : 1 ≤ α) (a : ℕ) (s : ℝ) :
    (level t c α a s).encard ≤ (((changes c + 1) / 2).choose (a+1) : ℕ) := by
  rcases eq_or_ne s 0 with rfl | hs
  · refine (zero_level ht nz ha a).trans ?_
    exact_mod_cast Nat.choose_le_choose (a+1) (Nat.div_le_div_right (Nat.le_succ _))
  · refine (bound_of_nonzero ht nz ha a hs).trans ?_
    rw [budget_eq,changes_coeffs ht]
    exact_mod_cast Nat.choose_le_choose (a+1) (Nat.div_le_div_right (by split_ifs <;> omega))

/-- No extra sign change when the level and the last coefficient have opposite signs. -/
theorem bound_of_nonpos (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (ha : 1 ≤ α) (a : ℕ)
    {s : ℝ} (hs : s * c (Fin.last n) ≤ 0) :
    (level t c α a s).encard ≤ ((budget c).choose (a+1) : ℕ) := by
  rcases eq_or_ne s 0 with rfl | h
  · exact zero_level ht nz ha a
  · refine (bound_of_nonzero ht nz ha a h).trans (le_of_eq ?_)
    rw [budget_eq,changes_coeffs ht,if_neg (not_lt.mpr hs),zero_add,budget_eq]

end
end Max.Hypotheses.PolyMax.Projective.Moments.Level
