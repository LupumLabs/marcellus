import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSolutions
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Solutions

/-! # Sign counts, support and individual maxima for six primes

The three additive branches have 14, 15 and 19 solutions respectively.
Exactly two tuples use all six primes. The individual maxima are
10, 7, 4, 3, 3, 3. Removing tuples with a positive exponent at thirteen
and forgetting the last coordinate recovers the five-prime list in order.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixBranches

open SixEquation SixSearch SixSolutions

set_option autoImplicit false

def Sum : Tuple → Prop
  | (a, b, c, d, e, f) => 2 ^ a * 3 ^ b + 5 ^ c * 7 ^ d = 11 ^ e * 13 ^ f

def Right : Tuple → Prop
  | (a, b, c, d, e, f) => 2 ^ a * 3 ^ b + 11 ^ e * 13 ^ f = 5 ^ c * 7 ^ d

def Left : Tuple → Prop
  | (a, b, c, d, e, f) => 5 ^ c * 7 ^ d + 11 ^ e * 13 ^ f = 2 ^ a * 3 ^ b

private theorem card (P : Tuple → Prop) (g : Tuple → Bool)
    (eq : ∀ t, g t = true ↔ P t) (h : ∀ t, P t → Solved t) :
    {t | P t}.ncard = (answers.filter g).length := by
  have e : {t | P t} = ((answers.filter g).toFinset : Set Tuple) := by
    ext t
    simp only [Set.mem_setOf_eq, Finset.mem_coe, List.mem_toFinset, List.mem_filter, eq]
    refine ⟨fun ht => ⟨?_, ht⟩, And.right⟩
    have m : t ∈ {t | Solved t} := h t ht
    simpa only [exact_set, Finset.mem_coe, List.mem_toFinset] using m
  rw [e, Set.ncard_coe_finset, List.toFinset_card_of_nodup (distinct.filter g)]

theorem sum_count : {t | Sum t}.ncard = 14 := by
  let g : Tuple → Bool := fun (a, b, c, d, e, f) =>
    decide (2 ^ a * 3 ^ b + 5 ^ c * 7 ^ d = 11 ^ e * 13 ^ f)
  rw [card Sum g (by rintro ⟨a, b, c, d, e, f⟩; exact decide_eq_true_iff)
    (by rintro ⟨a, b, c, d, e, f⟩ h; exact Or.inl h)]
  decide +kernel

theorem right_count : {t | Right t}.ncard = 15 := by
  let g : Tuple → Bool := fun (a, b, c, d, e, f) =>
    decide (2 ^ a * 3 ^ b + 11 ^ e * 13 ^ f = 5 ^ c * 7 ^ d)
  rw [card Right g (by rintro ⟨a, b, c, d, e, f⟩; exact decide_eq_true_iff)
    (by rintro ⟨a, b, c, d, e, f⟩ h; exact Or.inr (Or.inl h))]
  decide +kernel

theorem left_count : {t | Left t}.ncard = 19 := by
  let g : Tuple → Bool := fun (a, b, c, d, e, f) =>
    decide (5 ^ c * 7 ^ d + 11 ^ e * 13 ^ f = 2 ^ a * 3 ^ b)
  rw [card Left g (by rintro ⟨a, b, c, d, e, f⟩; exact decide_eq_true_iff)
    (by rintro ⟨a, b, c, d, e, f⟩ h; exact Or.inr (Or.inr h))]
  decide +kernel

def positive : List Tuple := [(2, 3, 1, 1, 1, 1), (4, 2, 1, 3, 1, 2)]

theorem positive_iff (a b c d e f : ℕ) :
    (Solution a b c d e f ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f) ↔
      (a, b, c, d, e, f) ∈ positive := by
  let g : Tuple → Bool := fun (a, b, c, d, e, f) =>
    decide (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f)
  have h : answers.filter g = positive := by decide +kernel
  rw [← h, List.mem_filter, iff_mem]
  exact and_congr_right fun _ => decide_eq_true_iff.symm

theorem bounds {a b c d e f : ℕ} (h : Solution a b c d e f) :
    a ≤ 10 ∧ b ≤ 7 ∧ c ≤ 4 ∧ d ≤ 3 ∧ e ≤ 3 ∧ f ≤ 3 := by
  let g : Tuple → Bool := fun (a, b, c, d, e, f) =>
    decide (a ≤ 10 ∧ b ≤ 7 ∧ c ≤ 4 ∧ d ≤ 3 ∧ e ≤ 3 ∧ f ≤ 3)
  have t : answers.all g = true := by decide +kernel
  exact decide_eq_true_iff.mp (List.all_eq_true.mp t _ ((iff_mem _ _ _ _ _ _).mp h))

/-- Three witnesses attain all six upper bounds. -/
theorem attained : Solution 10 1 3 1 0 3 ∧ Solution 1 7 4 1 0 0 ∧ Solution 7 1 1 3 3 0 := by
  unfold Solution Equation.sign
  decide

theorem five_prime :
    answers.filterMap (fun (a, b, c, d, e, f) =>
      if f = 0 then some (a, b, c, d, e) else none) = Solutions.answers := by
  decide +kernel

end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixBranches
