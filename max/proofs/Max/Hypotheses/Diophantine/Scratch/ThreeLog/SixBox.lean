import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixPower
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixLinear

/-! # One verified exponent exclusion for six primes

The input is a prime power, an even power for removing signs and four
multipliers. Every modular power, centered coefficient, bound and
determinant in the certificate is checked by kernel reduction.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixBox

open SixPower SixLinear
open Equation (sign)

set_option autoImplicit false

def vector (p k s u v w z : ℕ) : Vec :=
  ![(coord p k s u : ℤ), (coord p k s v : ℤ), (coord p k s w : ℤ), (coord p k s z : ℤ)]

def valid (p k s u v w z H : ℕ) (t : Fin 4 → ℕ) : Prop :=
  2 < p ^ (k + s) ∧ k < 2 ^ 14 ∧
  Check p k s u ∧ Check p k s v ∧ Check p k s w ∧ Check p k s z ∧
  (∀ i, fits (p ^ k) H (rows (p ^ k) (vector p k s u v w z) t i)) ∧
  volume (rows (p ^ k) (vector p k s u v w z) t) ≠ 0

instance validDecidable (p k s u v w z H : ℕ) (t : Fin 4 → ℕ) :
    Decidable (valid p k s u v w z H t) := by
  unfold valid
  infer_instance

variable {p k s r u v w z a b c d H x : ℕ} {t : Fin 4 → ℕ}

theorem vanish (h : valid p k s u v w z H t) (box : max (max a b) (max c d) ≤ H)
    (hd : (p : ℤ) ^ (k + s) ∣ (u : ℤ) ^ a * (v : ℤ) ^ b - (w : ℤ) ^ c * (z : ℤ) ^ d) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  obtain ⟨pos, limit, hu, hv, hw, hz, size, det⟩ := h
  have dv : ((p ^ k : ℕ) : ℤ) ∣ (p : ℤ) ^ (k + s) := by
    rw [Nat.cast_pow]
    exact pow_dvd_pow _ (by omega)
  have ne : (p : ℤ) ^ (k + s) ≠ 0 := by
    exact_mod_cast (by omega : p ^ (k + s) ≠ 0)
  have h := linear dv ne (coordinate limit hu) (coordinate limit hv)
    (coordinate limit hw) (coordinate limit hz) hd
  exact SixLinear.vanish size det (by omega) (by omega) (by omega) (by omega) h

/-- The local block cannot be a multiple of the indicated prime power. -/
def Restricts (p N u v w z H : ℕ) : Prop :=
  ∀ {x a b c d : ℕ}, sign x (u ^ a * v ^ b) (w ^ c * z ^ d) →
    0 < x → max (max a b) (max c d) ≤ H → ¬ p ^ N ∣ x

theorem verify (k s r : ℕ) (hr : Even r) (t : Fin 4 → ℕ)
    (h : valid p k s (u ^ r) (v ^ r) (w ^ r) (z ^ r) H t) :
    Restricts p (k + s) u v w z H := by
  intro x a b c d sol pos size hd
  have power := (show (p : ℤ) ^ (k + s) ∣ (x : ℤ) by exact_mod_cast hd).trans
    (Signs.powers sol hr)
  have test : (p : ℤ) ^ (k + s) ∣
      ((u ^ r : ℕ) : ℤ) ^ a * ((v ^ r : ℕ) : ℤ) ^ b -
      ((w ^ r : ℕ) : ℤ) ^ c * ((z ^ r : ℕ) : ℤ) ^ d := by
    push_cast at power ⊢
    simpa only [mul_pow, ← pow_mul, Nat.mul_comm] using power
  obtain ⟨rfl, rfl, rfl, rfl⟩ := vanish h size test
  have tiny := Equation.unit (x := x) (by simpa using sol) pos
  exact h.1.not_ge ((Nat.le_of_dvd pos hd).trans_eq tiny)

end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixBox
