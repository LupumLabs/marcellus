import Mathlib.Data.Nat.Sqrt
import Max.Heat.TreeLieRuns

/-!
# A universal obstruction for two hidden errors

Until a probe is constant on a full-height fresh subtree, answer no and
keep the missed child. Each discarded sibling still has one lie left.
Charge the one-lie bound on the original height just before the constant
probe and the two-lie bound on the fresh height immediately afterwards.
-/

namespace Max.TreeTwoLies

open AdaptiveProbes BatchedProbes

set_option autoImplicit false

/-- Largest height affordable with one lie and z probes. -/
def inverse (z : ℕ) : ℕ := z - ((8*z).sqrt + 1) / 2

theorem inverse_le (z : ℕ) : inverse z ≤ z := Nat.sub_le _ _

/-- For n ≤ z and e = z-n, the triangular test is equivalent to
8z < (2e+1)², giving the integer square root formula. -/
theorem le_inverse_iff {n z : ℕ} : n ≤ inverse z ↔ 2*n ≤ (z-n)*(z-n-1) := by
  by_cases zero : n = 0
  · simp [zero]
  by_cases lt : z < n
  · rw [show z-n = 0 by omega]
    have := inverse_le z
    simp only [Nat.zero_mul]
    omega
  let e := z-n
  have sq : (2*e+1)*(2*e+1) = 4*(e*e) + 4*e + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_mul_mul_comm]
    omega
  have est := Nat.sqrt_lt (m := 8*z) (n := 2*e+1)
  rw [sq] at est
  have sub : e*(e-1) = e*e - e := by rw [Nat.mul_sub, Nat.mul_one]
  change n ≤ z - ((8*z).sqrt + 1) / 2 ↔ 2*n ≤ e*(e-1)
  omega

theorem inverse_bound (z : ℕ) : 2 * inverse z ≤ (z-inverse z)*(z-inverse z-1) :=
  le_inverse_iff.mp le_rfl

theorem inverse_mono : Monotone inverse := by
  intro a b le
  exact le_inverse_iff.mpr ((inverse_bound a).trans (Nat.mul_le_mul (by omega) (by omega)))

/-- Upper bound on the number of digits affordable at each overhead. -/
def capacity : ℕ → ℕ
  | 0 => 0
  | e+1 => inverse (capacity e + (e+1))

theorem capacity_mono : Monotone capacity := by
  apply monotone_nat_of_le_succ
  intro e
  induction e with
  | zero => exact Nat.zero_le _
  | succ e ih => exact inverse_mono (Nat.add_le_add ih (Nat.le_succ _))

variable {A Q : Type*} {ask : Q → A → Prop} {n k : ℕ} {s : Set A}

private theorem one_lie (win : TreeLies.Feasible ask 1 n k) : n ≤ inverse k := by
  obtain ⟨_, _, tree, live, ok⟩ := win
  apply le_inverse_iff.mpr
  rw [← TreeLies.twice_capacity]
  exact Nat.mul_le_mul_left _ (TreeLies.weighted tree live ok).2

private theorem bound (win : TreeLies.Feasible ask 2 n k) : n ≤ capacity (k-n) := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    by_cases zero : n = 0
    · simp [zero]
    obtain ⟨d, le, lt, before, after⟩ := win.pause (by omega)
    have enough := after.height
    have rest := ih _ (show k-d-1 < k by omega) after
    rw [show k-n = (k-d-1-(n-d))+1 by omega, capacity]
    exact (one_lie before).trans (inverse_mono (by omega))

/-- Strip visible erasures before applying the two-lie obstruction. -/
theorem necessary {u t : ℕ} (tree : Tree ask n s) (pos : 0 < n) (lies : 1 < t)
    (sol : Sequential ask s k u t) : n + u ≤ k ∧ n ≤ capacity (k-u-n) := by
  have fresh (x) (hx : x ∈ s) : 2 < initial s t x := by
    rw [initial, if_pos hx]
    exact Nat.succ_lt_succ lies
  have hard : ¬Done (initial s t) := fun h =>
    pos.not_ge (TreeLies.Feasible.height (ask := ask) (t := 2) (k := 0) ⟨s, _, tree, fresh, h⟩)
  obtain ⟨_, clean⟩ := Wins.strip sol hard
  have win : TreeLies.Feasible ask 2 n (k-u) := ⟨s, _, tree, fresh, clean⟩
  have := win.height
  exact ⟨by omega, bound win⟩

/-- An integer comparison rules out all budgets through n+e+u. -/
theorem lower_bound {u t e : ℕ} (tree : Tree ask n s) (lies : 1 < t)
    (small : capacity e < n) (sol : Sequential ask s k u t) : n + e + u < k := by
  have bound := (necessary tree (by omega) lies sol).2
  by_contra! le
  exact small.not_ge (bound.trans (capacity_mono (by omega)))

end Max.TreeTwoLies
