import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixCompare

/-! # One integral schedule for at most four rational bases

The input n bounds the exponent bit length. Each base has bit height
at most H, with H itself at most 2^n. The same values of K, L, q and V
suffice in all dimensions up to three. These parameters prioritize a
polynomial valuation bound over a sharp numerical constant.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSchedule

open SixMatrix SixCompare OneUnit

set_option autoImplicit false
noncomputable section

def L (n : ℕ) := (1024 * n) ^ 3

def K (n H : ℕ) := H ^ 4 * L n ^ 7

def q (n H : ℕ) := 2 * H ^ 3 * L n ^ 6

def R (n H : ℕ) := 3 * q n H + L n

def V (n H : ℕ) := 256 * n * K n H

def D (n H : ℕ) := L n * (K n H - 1)

variable {n H d p s : ℕ} {c : Keys d} {γ : Roots d}

theorem Lpos (hn : 16 ≤ n) : 0 < L n := by unfold L; positivity

theorem qpos (hn : 16 ≤ n) (hh : 0 < H) : 0 < q n H := by
  have := Lpos hn
  unfold q
  positivity

theorem Klarge (n : ℕ) (hh : 0 < H) : L n ≤ K n H :=
  (Nat.le_self_pow (by decide : 7 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos hh))

theorem width (n : ℕ) (hh : 0 < H) : R n H ≤ 7 * H ^ 3 * L n ^ 6 := by
  have h : L n ≤ H ^ 3 * L n ^ 6 := (Nat.le_self_pow (by decide : 6 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos hh))
  unfold R q
  linarith only [h]

theorem Lbits (hn : 16 ≤ n) : L n ≤ 2 ^ (6 * n) := by
  have low : 1024 ≤ 2 ^ n :=
    (by decide : 1024 ≤ 2 ^ 16).trans (Nat.pow_le_pow_right (by decide) hn)
  have h := Nat.mul_le_mul low (Nat.lt_two_pow_self (n := n)).le
  rw [L, show 6 * n = (n + n) * 3 by ring, pow_mul, pow_add]
  exact Nat.pow_le_pow_left h _

theorem bits (hn : 16 ≤ n) (hh : 0 < H) (size : H ≤ 2 ^ n) :
    2 * 2 ^ n * R n H ≤ 2 ^ (44 * n) := by
  have r := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 7 ≤ 2 ^ 3)
    (Nat.pow_le_pow_left size 3)) (Nat.pow_le_pow_left (Lbits hn) 6)
  refine (Nat.mul_le_mul (Nat.mul_le_mul (by decide : 2 ≤ 2 ^ 1) (le_refl (2 ^ n)))
    ((width n hh).trans r)).trans ?_
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cost (n : ℕ) (hh : 0 < H) : H * R n H * L n ≤ 7 * K n H := by
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (width n hh))).trans_eq ?_
  unfold K
  ring

theorem budget (dim : d ≤ 3) (hn : 16 ≤ n) (hh : 0 < H) (size : H ≤ 2 ^ n) :
    Budget d (K n H) (L n) (R n H) n H (V n H) (44 * n) (7 * K n H) := by
  refine ⟨dim, Lpos hn, Klarge n hh, bits hn hh size, cost n hh, ?_, ?_⟩
  · rw [V, mul_pow, ← mul_assoc]
    apply Nat.mul_le_mul_right
    have le := Nat.pow_le_pow_right (by omega : 0 < 256 * n) dim
    refine (Nat.mul_le_mul_left 12 le).trans ?_
    unfold L
    rw [mul_pow, mul_pow, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  have e : 0 < K n H := (Lpos hn).trans_le (Klarge n hh)
  unfold V
  linarith only [Nat.mul_le_mul_right (K n H) hn, e]

/-- The ordinary branch for every supplied nonzero square minor. -/
theorem valuation [Fact p.Prime] (hs : 0 < s) (dim : d ≤ 3)
    (hn : 16 ≤ n) (hh : 0 < H) (size : H ≤ 2 ^ n)
    (key : ∀ i, (c i).natAbs ≤ 2 ^ n) (height : ∀ i, OneClear.height (γ i) ≤ 2 ^ H)
    (hg : ∀ i, Principal p s (γ i)) (nz : form γ c ≠ 1) (pivot : ¬(p : ℤ) ∣ c (Fin.last d))
    (selected : Selected (K n H) (L n) (R n H) γ c) :
    padicValRat p (form γ c - 1) < ((s * V n H : ℕ) : ℤ) :=
  SixCompare.valuation hs key height hg nz pivot (budget dim hn hh size) selected

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSchedule
