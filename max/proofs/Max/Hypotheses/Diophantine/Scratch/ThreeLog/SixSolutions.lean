import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSearch

/-! # Complete solution set for six primes

The 48 entries are ordered by the last four exponents. Membership is
equivalent to one of the three sign equations for natural exponents.
The maximum exponent is ten. The verification of the scan and the
direct test of each entry against the equations are separate checks.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSolutions

open SixEquation SixSearch

set_option autoImplicit false

/-- Exponents are ordered according to 2, 3, 5, 7, 11, 13. -/
def answers : List Tuple :=
  [(1, 0, 0, 0, 0, 0), (2, 1, 0, 0, 0, 1), (2, 1, 0, 0, 1, 0), (4, 2, 0, 0, 1, 1),
   (3, 0, 0, 1, 0, 0), (1, 1, 0, 1, 0, 0), (1, 1, 0, 1, 0, 1), (1, 4, 0, 1, 0, 2),
   (1, 2, 0, 1, 1, 0), (2, 0, 0, 1, 1, 0), (7, 0, 0, 1, 2, 0), (4, 1, 0, 2, 0, 0),
   (2, 2, 0, 2, 0, 1), (6, 1, 0, 2, 1, 1), (3, 2, 0, 2, 2, 0), (9, 0, 0, 3, 0, 2),
   (1, 5, 0, 3, 1, 1), (1, 1, 1, 0, 0, 0), (2, 0, 1, 0, 0, 0), (1, 2, 1, 0, 0, 1),
   (3, 0, 1, 0, 0, 1), (4, 0, 1, 0, 1, 0), (1, 1, 1, 0, 1, 0), (2, 2, 1, 1, 0, 0),
   (4, 1, 1, 1, 0, 1), (3, 1, 1, 1, 1, 0), (2, 3, 1, 1, 1, 1), (4, 4, 1, 1, 3, 0),
   (8, 0, 1, 2, 1, 0), (6, 3, 1, 3, 0, 1), (4, 2, 1, 3, 1, 2), (7, 1, 1, 3, 3, 0),
   (3, 1, 2, 0, 0, 0), (2, 1, 2, 0, 0, 1), (4, 2, 2, 0, 0, 2), (2, 2, 2, 0, 1, 0),
   (5, 1, 2, 0, 2, 0), (1, 4, 2, 1, 0, 1), (1, 1, 2, 1, 0, 2), (5, 0, 2, 1, 1, 1),
   (1, 3, 2, 1, 2, 0), (2, 5, 2, 2, 0, 3), (1, 2, 3, 0, 1, 1), (2, 0, 3, 0, 2, 0),
   (10, 1, 3, 1, 0, 3), (5, 3, 3, 1, 1, 0), (8, 1, 4, 0, 1, 1), (1, 7, 4, 1, 0, 0)]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem checked : scan = answers := by decide +kernel

theorem distinct : answers.Nodup := by decide +kernel

def Solved : Tuple → Prop
  | (a, b, c, d, e, f) => Solution a b c d e f

private def test : Tuple → Bool
  | (a, b, c, d, e, f) =>
    decide ((2 ^ a * 3 ^ b + 5 ^ c * 7 ^ d = 11 ^ e * 13 ^ f ∨
      2 ^ a * 3 ^ b + 11 ^ e * 13 ^ f = 5 ^ c * 7 ^ d ∨
      5 ^ c * 7 ^ d + 11 ^ e * 13 ^ f = 2 ^ a * 3 ^ b) ∧ height a b c d e f ≤ 10)

theorem sound {a b c d e f : ℕ} (h : (a, b, c, d, e, f) ∈ answers) :
    Solution a b c d e f ∧ height a b c d e f ≤ 10 := by
  have t : answers.all test = true := by decide +kernel
  unfold Solution Equation.sign
  exact decide_eq_true_iff.mp ((List.all_eq_true.mp t) _ h)

theorem iff_mem (a b c d e f : ℕ) :
    Solution a b c d e f ↔ (a, b, c, d, e, f) ∈ answers := by
  refine ⟨fun h => ?_, fun h => (sound h).1⟩
  rw [← checked]
  exact complete h

/-- Expanded endpoint with all three sign equations. -/
theorem all_signs (a b c d e f : ℕ) :
    (2 ^ a * 3 ^ b + 5 ^ c * 7 ^ d = 11 ^ e * 13 ^ f ∨
      2 ^ a * 3 ^ b + 11 ^ e * 13 ^ f = 5 ^ c * 7 ^ d ∨
      5 ^ c * 7 ^ d + 11 ^ e * 13 ^ f = 2 ^ a * 3 ^ b) ↔
    (a, b, c, d, e, f) ∈ answers :=
  iff_mem a b c d e f

theorem exact_set : {t : Tuple | Solved t} = (answers.toFinset : Set Tuple) := by
  ext ⟨a, b, c, d, e, f⟩
  simp only [Set.mem_setOf_eq, Solved, Finset.mem_coe, List.mem_toFinset]
  exact iff_mem _ _ _ _ _ _

theorem count : {t : Tuple | Solved t}.ncard = 48 := by
  rw [exact_set, Set.ncard_coe_finset, List.toFinset_card_of_nodup distinct]
  rfl

theorem maximum {a b c d e f : ℕ} (h : Solution a b c d e f) : height a b c d e f ≤ 10 :=
  (sound ((iff_mem _ _ _ _ _ _).mp h)).2

theorem attained : Solution 10 1 3 1 0 3 ∧ height 10 1 3 1 0 3 = 10 := by
  unfold Solution Equation.sign
  decide

end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSolutions
