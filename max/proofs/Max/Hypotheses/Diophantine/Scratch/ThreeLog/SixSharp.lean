import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixRefine
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixPair
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixBits

/-! # Sharpened four-base descent

Only the first interpolation uses a three-dimensional additive space.
A narrow direction is handled at the original exponent budget. A planar
collision skips to the pair estimate at twice that budget. Both branches
fit in a common explicit threshold.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSharp

open SixMatrix SixPrimitive SixSchedule

set_option autoImplicit false
noncomputable section

variable {n m p s : ℕ}

def A (n : ℕ) := 2 * 64 * (64 * L n ^ 2) ^ 2

def H (n : ℕ) := 2 * A n

theorem first (hn : 16 ≤ n) : 64 ≤ A n := by
  have := Lpos hn
  exact le_trans (by decide : 64 ≤ 2 * 64) (Nat.le_mul_of_pos_right _ (by positivity))

theorem next (n : ℕ) : A n ≤ H n := Nat.le_mul_of_pos_left _ (by decide)

theorem height (h : n ≤ 2 ^ m) : H n ≤ 2 ^ (140 + 12 * m) := by
  have h₁ := SixBits.mul (by decide : 64 ≤ 2 ^ 6) (SixBits.power (SixBits.line h) 2)
  rw [show 140 + 12 * m = 1 + (7 + (6 + (30 + 3 * m) * 2) * 2) by omega]
  exact SixBits.mul (by decide : 2 ≤ 2 ^ 1)
    (SixBits.mul (by decide : 2 * 64 ≤ 2 ^ 7) (SixBits.power h₁ 2))

theorem side (h : n ≤ 2 ^ m) : q n 64 ≤ 2 ^ (199 + 18 * m) := by
  rw [show 199 + 18 * m = 19 + (30 + 3 * m) * 6 by omega]
  exact SixBits.mul (by decide : 2 * 64 ^ 3 ≤ 2 ^ 19) (SixBits.power (SixBits.line h) 6)

theorem total (h : n ≤ 2 ^ m) : 4 * V (2 * n) (H n) ≤ 2 ^ (802 + 70 * m) := by
  have dn := SixBits.mul (by decide : 2 ≤ 2 ^ 1) h
  rw [show 802 + 70 * m =
    2 + ((8 + (1 + m)) + ((140 + 12 * m) * 4 + (30 + 3 * (1 + m)) * 7)) by omega]
  exact SixBits.mul (by decide : 4 ≤ 2 ^ 2) (SixBits.mul (SixBits.mul (by decide : 256 ≤ 2 ^ 8) dn)
    (SixBits.mul (SixBits.power (height h) 4) (SixBits.power (SixBits.line dn) 7)))

theorem block (m : ℕ) : 1024 * (m + 1) ≤ 2 ^ (m + 10) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show m + 1 + 10 = m + 10 + 1 by omega, pow_succ]
    omega

set_option maxRecDepth 4000 in
theorem threshold (hn : 1600 ≤ n) :
    H n ≤ 2 ^ n ∧ q n 64 ≤ 2 ^ n ∧ 4 * V (2 * n) (H n) ≤ 2 ^ (n - 1) := by
  let m := n / 1024
  have h : n ≤ 2 ^ (m + 10) := le_trans (by unfold m; omega) (block m)
  have t : 802 + 70 * (m + 10) ≤ n - 1 := by
    by_cases low : m = 1
    · omega
    unfold m at *
    omega
  exact ⟨(height h).trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (side h).trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (total h).trans (Nat.pow_le_pow_right (by decide) t)⟩

theorem narrow_cap (n : ℕ) : 2 * A n * (A n * L n ^ 2) ≤ SixPair.cap n (H n) := by
  unfold SixPair.cap H
  exact le_trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (show A n ≤ 2 * A n by omega))) (by ring_nf; exact le_rfl)

theorem line_le (n : ℕ) : L n ≤ L (2 * n) :=
  Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _

theorem planar_cap (hn : 16 ≤ n) : 64 * q n 64 * 4 ≤ SixPair.cap (2 * n) (H n) := by
  have eq : 64 * q n 64 * 4 = 2 ^ 27 * L n ^ 6 := by unfold q; ring
  have sm : 2 ^ 27 * L n ^ 6 ≤ H n ^ 2 * L n ^ 2 := by
    rw [show H n ^ 2 * L n ^ 2 = 2 ^ 40 * L n ^ 10 by unfold H A; ring]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (Lpos hn) (by decide))
  rw [eq]
  exact sm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (line_le n) _))

theorem larger (n h : ℕ) : V n h ≤ V (2 * n) h :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (line_le n) _))

theorem pay (hn : 16 ≤ n) (small : s ≤ 3) :
    s * V (2 * n) (H n) + 5 * n ≤ 4 * V (2 * n) (H n) := by
  have pos : 0 < H n := lt_of_lt_of_le (by decide : 0 < 64) ((first hn).trans (next n))
  have hk := (Lpos (n := 2 * n) (by omega)).trans_le (Klarge (2 * n) pos)
  have e : 5 * n ≤ V (2 * n) (H n) :=
    le_trans (by omega : 5 * n ≤ 256 * (2 * n)) (Nat.le_mul_of_pos_right _ hk)
  linarith only [e, Nat.mul_le_mul_right (V (2 * n) (H n)) small]

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSharp
