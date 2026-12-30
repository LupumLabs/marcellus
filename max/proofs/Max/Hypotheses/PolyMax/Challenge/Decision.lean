import Max.Hypotheses.PolyMax.Challenge.Decision.Bisect
import Max.Hypotheses.PolyMax.Challenge.Decision.Box
import Max.Hypotheses.PolyMax.Challenge.Decision.Range

/-! # An executable reference count for Polynomial Maxwell

The finite search is intended as a specification for faster verified
methods. Its worst-case bounds are far beyond practical enumeration.
A proposed upper bound can be tested by a single threshold query
per positive site count.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Decision

set_option autoImplicit false

variable {n : ℕ}

/-- The shortcut bounds can settle a threshold without enumerating arrays. -/
def reaches (n k : ℕ) : Bool :=
  decide (k ≤ lower n) || (decide (k ≤ upper n) && inBox n k (Chamber.budget n))

theorem reaches_iff (hn : 0 < n) (k : ℕ) : reaches n k = true ↔ k ≤ maxCount n := by
  rw [reaches,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,record_iff hn]
  exact ⟨fun h => h.elim (fun small => small.trans (lower_le hn)) And.right,
    fun le => Or.inr ⟨le.trans (le_upper hn),le⟩⟩

/-- Bisect only over counts of the correct parity. The value at zero
is set to zero and plays no role in the challenge. -/
def count (n : ℕ) : ℕ :=
  let parity := (n-1)%2
  parity + 2 * lastTrue (fun i => reaches n (parity + 2*i)) (lower n / 2)
    (upper n / 2 - lower n / 2)

theorem count_eq (hn : 0 < n) : count n = maxCount n := by
  have parity := maxCount_parity hn
  have spec (i) : reaches n ((n-1)%2 + 2*i) = true ↔ i ≤ maxCount n / 2 := by
    rw [reaches_iff hn]
    omega
  have lo := lower_le hn
  have hi := le_upper hn
  dsimp only [count]
  rw [lastTrue_eq spec (by omega) (by omega)]
  omega

theorem bound_iff (B : ℕ → ℕ) : Bound B ↔ ∀ n : ℕ, 0 < n → count n ≤ B n := by
  rw [bound_iff_maxCount]
  exact forall_congr' fun _ => forall_congr' fun hn => by rw [count_eq hn]

/-- A purely arithmetic formulation at the same exponent. -/
theorem polynomial_iff : PolynomialBound ↔
    ∃ C d : ℕ, ∀ n : ℕ, 0 < n → count n ≤ C * n ^ d :=
  exists_congr fun _ => exists_congr fun _ => bound_iff _

def violation (C d n : ℕ) : Bool :=
  decide (0 < n) && reaches n (C*n^d + 1)

theorem violation_iff (C d n : ℕ) :
    violation C d n = true ↔ 0 < n ∧ C*n^d < maxCount n := by
  rw [violation,Bool.and_eq_true,decide_eq_true_eq]
  exact and_congr_right fun hn => reaches_iff hn _

theorem polynomial_iff_no_violation : PolynomialBound ↔
    ∃ C d : ℕ, ∀ n : ℕ, violation C d n = false := by
  unfold PolynomialBound
  refine exists_congr fun C => exists_congr fun d => ?_
  rw [bound_iff_maxCount]
  simp only [← Bool.not_eq_true,violation_iff,not_and,not_lt]

end Max.Hypotheses.PolyMax.Challenge.Decision
