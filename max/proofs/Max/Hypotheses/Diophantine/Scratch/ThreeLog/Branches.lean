import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Solutions

/-! # Sign counts and sharp individual bounds

The sum equation has five solutions. Each difference equation has ten.
Requiring every prime to occur leaves five tuples across all branches.
The individual maxima are 8, 7, 4, 3 and 3 in increasing prime order.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Branches

open Equation Search Solutions

set_option autoImplicit false

def Sum : Tuple → Prop
  | (a, b, c, d, e) => 2 ^ a * 3 ^ b + 5 ^ c * 7 ^ d = 11 ^ e

def Right : Tuple → Prop
  | (a, b, c, d, e) => 2 ^ a * 3 ^ b + 11 ^ e = 5 ^ c * 7 ^ d

def Left : Tuple → Prop
  | (a, b, c, d, e) => 5 ^ c * 7 ^ d + 11 ^ e = 2 ^ a * 3 ^ b

private theorem card (P : Tuple → Prop) (f : Tuple → Bool)
    (eq : ∀ t, f t = true ↔ P t) (h : ∀ t, P t → Solved t) :
    {t | P t}.ncard = (answers.filter f).length := by
  have e : {t | P t} = ((answers.filter f).toFinset : Set Tuple) := by
    ext t
    simp only [Set.mem_setOf_eq, Finset.mem_coe, List.mem_toFinset, List.mem_filter, eq]
    refine ⟨fun ht => ⟨?_, ht⟩, And.right⟩
    have m : t ∈ {t | Solved t} := h t ht
    simpa only [exact_set, Finset.mem_coe, List.mem_toFinset] using m
  rw [e, Set.ncard_coe_finset, List.toFinset_card_of_nodup (distinct.filter f)]

theorem sum_count : {t | Sum t}.ncard = 5 := by
  let f : Tuple → Bool := fun (a, b, c, d, e) => decide (2 ^ a * 3 ^ b + 5 ^ c * 7 ^ d = 11 ^ e)
  rw [card Sum f (by rintro ⟨a, b, c, d, e⟩; exact decide_eq_true_iff)
    (by rintro ⟨a, b, c, d, e⟩ h; exact Or.inl h)]
  decide +kernel

theorem right_count : {t | Right t}.ncard = 10 := by
  let f : Tuple → Bool := fun (a, b, c, d, e) => decide (2 ^ a * 3 ^ b + 11 ^ e = 5 ^ c * 7 ^ d)
  rw [card Right f (by rintro ⟨a, b, c, d, e⟩; exact decide_eq_true_iff)
    (by rintro ⟨a, b, c, d, e⟩ h; exact Or.inr (Or.inl h))]
  decide +kernel

theorem left_count : {t | Left t}.ncard = 10 := by
  let f : Tuple → Bool := fun (a, b, c, d, e) => decide (5 ^ c * 7 ^ d + 11 ^ e = 2 ^ a * 3 ^ b)
  rw [card Left f (by rintro ⟨a, b, c, d, e⟩; exact decide_eq_true_iff)
    (by rintro ⟨a, b, c, d, e⟩ h; exact Or.inr (Or.inr h))]
  decide +kernel

def positive : List Tuple :=
  [(3, 1, 1, 1, 1), (4, 4, 1, 1, 3), (7, 1, 1, 3, 3), (1, 3, 2, 1, 2), (5, 3, 3, 1, 1)]

theorem positive_iff (a b c d e : ℕ) :
    (Solution a b c d e ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e) ↔
      (a, b, c, d, e) ∈ positive := by
  let f : Tuple → Bool := fun (a, b, c, d, e) =>
    decide (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e)
  have h : answers.filter f = positive := by decide +kernel
  rw [← h, List.mem_filter, iff_mem]
  exact and_congr_right fun _ => decide_eq_true_iff.symm

theorem bounds {a b c d e : ℕ} (h : Solution a b c d e) :
    a ≤ 8 ∧ b ≤ 7 ∧ c ≤ 4 ∧ d ≤ 3 ∧ e ≤ 3 := by
  let f : Tuple → Bool := fun (a, b, c, d, e) =>
    decide (a ≤ 8 ∧ b ≤ 7 ∧ c ≤ 4 ∧ d ≤ 3 ∧ e ≤ 3)
  have t : answers.all f = true := by decide +kernel
  exact decide_eq_true_iff.mp (List.all_eq_true.mp t _ ((iff_mem _ _ _ _ _).mp h))

/-- Three witnesses attain all five individual upper bounds. -/
theorem attained : Solution 8 0 1 2 1 ∧ Solution 1 7 4 1 0 ∧ Solution 7 1 1 3 3 := by
  unfold Solution sign
  decide

end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Branches
