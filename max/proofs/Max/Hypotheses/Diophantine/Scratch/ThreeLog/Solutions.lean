import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Search

/-! # The complete five-prime solution set

There are exactly 25 natural exponent tuples over the three possible
positive-term sign equations. The maximum individual exponent is 8 and
this is attained. Completeness uses the analytic bound, the modular
descent and the bounded division search. Each listed tuple is also tested
directly against the original equations.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Solutions

open Equation Search

set_option autoImplicit false

/-- Entries are ordered as the exponents of 2, 3, 5, 7 and 11. -/
def answers : List Tuple :=
  [(1, 0, 0, 0, 0), (2, 1, 0, 0, 1), (3, 0, 0, 1, 0), (1, 1, 0, 1, 0),
   (1, 2, 0, 1, 1), (2, 0, 0, 1, 1), (7, 0, 0, 1, 2), (4, 1, 0, 2, 0),
   (3, 2, 0, 2, 2), (1, 1, 1, 0, 0), (2, 0, 1, 0, 0), (4, 0, 1, 0, 1),
   (1, 1, 1, 0, 1), (2, 2, 1, 1, 0), (3, 1, 1, 1, 1), (4, 4, 1, 1, 3),
   (8, 0, 1, 2, 1), (7, 1, 1, 3, 3), (3, 1, 2, 0, 0), (2, 2, 2, 0, 1),
   (5, 1, 2, 0, 2), (1, 3, 2, 1, 2), (2, 0, 3, 0, 2), (5, 3, 3, 1, 1),
   (1, 7, 4, 1, 0)]

theorem checked : scan = answers := by decide +kernel

theorem distinct : answers.Nodup := by decide +kernel

def Solved : Tuple → Prop
  | (a, b, c, d, e) => Solution a b c d e

private def test : Tuple → Bool
  | (a, b, c, d, e) =>
    decide ((2 ^ a * 3 ^ b + 5 ^ c * 7 ^ d = 11 ^ e ∨
      2 ^ a * 3 ^ b + 11 ^ e = 5 ^ c * 7 ^ d ∨
      5 ^ c * 7 ^ d + 11 ^ e = 2 ^ a * 3 ^ b) ∧ height a b c d e ≤ 8)

theorem sound {a b c d e : ℕ} (h : (a, b, c, d, e) ∈ answers) :
    Solution a b c d e ∧ height a b c d e ≤ 8 := by
  have t : answers.all test = true := by decide +kernel
  unfold Solution sign
  exact decide_eq_true_iff.mp ((List.all_eq_true.mp t) _ h)

theorem iff_mem (a b c d e : ℕ) :
    Solution a b c d e ↔ (a, b, c, d, e) ∈ answers := by
  refine ⟨fun h => ?_, fun h => (sound h).1⟩
  rw [← checked]
  exact complete h

/-- Expanded statement of all three sign equations. -/
theorem all_signs (a b c d e : ℕ) :
    (2 ^ a * 3 ^ b + 5 ^ c * 7 ^ d = 11 ^ e ∨
      2 ^ a * 3 ^ b + 11 ^ e = 5 ^ c * 7 ^ d ∨
      5 ^ c * 7 ^ d + 11 ^ e = 2 ^ a * 3 ^ b) ↔
    (a, b, c, d, e) ∈ answers :=
  iff_mem a b c d e

theorem exact_set : {t : Tuple | Solved t} = (answers.toFinset : Set Tuple) := by
  ext ⟨a, b, c, d, e⟩
  simp only [Set.mem_setOf_eq, Solved, Finset.mem_coe, List.mem_toFinset]
  exact iff_mem _ _ _ _ _

theorem count : {t : Tuple | Solved t}.ncard = 25 := by
  rw [exact_set, Set.ncard_coe_finset, List.toFinset_card_of_nodup distinct]
  rfl

theorem sharp : (∀ a b c d e, Solution a b c d e → height a b c d e ≤ 8) ∧
    ∃ a b c d e, Solution a b c d e ∧ height a b c d e = 8 := by
  refine ⟨fun a b c d e h => (sound ((iff_mem _ _ _ _ _).mp h)).2, 8, 0, 1, 2, 1, ?_⟩
  unfold Solution sign height
  decide

end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Solutions
