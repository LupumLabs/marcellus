import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixDescent

/-! # Explicit bit threshold for four small rational bases

For bases of height at most 2⁶⁴ the final height budget is 2¹²⁶⁹ n¹¹⁴.
Thus 4V is 2⁵²⁹⁶ n⁴⁷⁸. At n ≥ 12288 even this larger quantity fits
in n − 1 bits. Only natural number inequalities are used.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixBits

open SixSchedule SixMatrix SixPrimitive

set_option autoImplicit false
noncomputable section

variable {n m p s : ℕ}

def A (n : ℕ) := 2 * 64 * q n 64 ^ 3

def B (n : ℕ) := 2 * A n * (A n * L n ^ 2)

theorem first (hn : 16 ≤ n) : 64 ≤ A n := by
  have h := qpos (H := 64) hn (by decide)
  exact le_trans (by decide : 64 ≤ 2 * 64) (Nat.le_mul_of_pos_right _ (by positivity))

theorem next (hn : 16 ≤ n) : A n ≤ B n := by
  have hp := (show 0 < 64 by decide).trans_le (first hn)
  have hl := Lpos hn
  exact (Nat.le_mul_of_pos_left _ (show 0 < 2 by decide)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

theorem mul {x y i j : ℕ} (a : x ≤ 2 ^ i) (b : y ≤ 2 ^ j) : x * y ≤ 2 ^ (i + j) := by
  rw [pow_add]
  exact Nat.mul_le_mul a b

theorem power {x i : ℕ} (a : x ≤ 2 ^ i) (k : ℕ) : x ^ k ≤ 2 ^ (i * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left a _

theorem line (h : n ≤ 2 ^ m) : L n ≤ 2 ^ (30 + 3 * m) := by
  rw [show 30 + 3 * m = (10 + m) * 3 by omega]
  exact power (mul (by decide : 1024 ≤ 2 ^ 10) h) 3

theorem height (h : n ≤ 2 ^ m) : B n ≤ 2 ^ (1269 + 114 * m) := by
  have u : q n 64 ≤ 2 ^ (199 + 18 * m) := by
    rw [show 199 + 18 * m = 19 + (30 + 3 * m) * 6 by omega]
    exact mul (by decide : 2 * 64 ^ 3 ≤ 2 ^ 19) (power (line h) 6)
  have v : A n ≤ 2 ^ (604 + 54 * m) := by
    rw [show 604 + 54 * m = 7 + (199 + 18 * m) * 3 by omega]
    exact mul (by decide : 2 * 64 ≤ 2 ^ 7) (power u 3)
  rw [show 1269 + 114 * m =
    (1 + (604 + 54 * m)) + ((604 + 54 * m) + (30 + 3 * m) * 2) by omega]
  exact mul (mul (by decide : 2 ≤ 2 ^ 1) v) (mul v (power (line h) 2))

theorem total (h : n ≤ 2 ^ m) : 4 * V n (B n) ≤ 2 ^ (5296 + 478 * m) := by
  rw [show 5296 + 478 * m =
    2 + ((8 + m) + ((1269 + 114 * m) * 4 + (30 + 3 * m) * 7)) by omega]
  exact mul (by decide : 4 ≤ 2 ^ 2) (mul (mul (by decide : 256 ≤ 2 ^ 8) h)
    (mul (power (height h) 4) (power (line h) 7)))

theorem blocks (m : ℕ) (hm : 12 ≤ m) : 1024 * (m + 1) ≤ 2 ^ (m + 2) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [show m + 1 + 2 = m + 2 + 1 by omega, pow_succ]
    omega

set_option maxRecDepth 4000 in
theorem threshold (hn : 12288 ≤ n) :
    B n ≤ 2 ^ n ∧ 4 * V n (B n) ≤ 2 ^ (n - 1) := by
  let m := n / 1024
  have hm : 12 ≤ m := by unfold m; omega
  have h : n ≤ 2 ^ (m + 2) := le_trans (by unfold m; omega) (blocks m hm)
  exact ⟨(height h).trans (Nat.pow_le_pow_right (by decide) (by unfold m; omega)),
    (total h).trans (Nat.pow_le_pow_right (by decide) (by unfold m; omega))⟩

theorem budget (hn : 12288 ≤ n) (hs : s ≤ 3) :
    s * V n (B n) + 4 * n ≤ 2 ^ (n - 1) := by
  have hn' : 16 ≤ n := by omega
  have pb : 0 < B n := lt_of_lt_of_le (by decide : 0 < 64) ((first hn').trans (next hn'))
  have hk := (Lpos hn').trans_le (Klarge n pb)
  have pay : 4 * n ≤ V n (B n) :=
    le_trans (by omega : 4 * n ≤ 256 * n) (Nat.le_mul_of_pos_right _ hk)
  refine le_trans ?_ (threshold hn).2
  linarith only [Nat.mul_le_mul_right (V n (B n)) hs, pay]

/-- Uniform strict four-base estimate for the six-prime equation. -/
theorem bound [Fact p.Prime] (hs : 0 < s) (even : p = 2 → 2 ≤ s) (small : s ≤ 3)
    (hn : 12288 ≤ n) {γ : Roots 3} {c : Keys 3} (h : Data p s n 64 γ c) :
    padicValRat p (form γ c - 1) < ((2 ^ (n - 1) : ℕ) : ℤ) := by
  have hn' : 16 ≤ n := by omega
  have v := SixDescent.bound hs even hn' (by decide) (first hn') (next hn')
    (threshold hn).1 le_rfl le_rfl h
  exact v.trans_le (Nat.cast_le.mpr (budget hn small))

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixBits
