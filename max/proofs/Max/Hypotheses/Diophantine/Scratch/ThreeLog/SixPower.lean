import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Raise

/-! # Four-coordinate finite precision linearization

The powered bases have an even common exponent. A balanced recursion
computes x^(p^k) modulo the working modulus with only fourteen levels
for k below 16384. Multiplying two scaled powers on each side then gives
a single linear congruence on the four remaining exponents.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixPower

set_option autoImplicit false

def walk (m p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | n + 1, k, x =>
    if k = 0 then x else
    let y := walk m p n (k / 2) x
    let z := walk m p n (k / 2) y
    if k % 2 = 0 then z else z ^ p % m

variable {k n m p s a b c d q : ℕ}

theorem power (m p x : ℕ) (h : k < 2 ^ n) : walk m p n k x ≡ x ^ (p ^ k) [MOD m] := by
  induction n generalizing x k with
  | zero =>
    have z : k = 0 := by omega
    simp [z, walk, Nat.ModEq]
  | succ n ih =>
    by_cases z : k = 0
    · simp [walk, z, Nat.ModEq]
    have le : k / 2 < 2 ^ n := by rw [pow_succ] at h; omega
    have g := (ih (walk m p n (k / 2) x) le).trans ((ih x le).pow (p ^ (k / 2)))
    rw [← pow_mul, ← pow_add] at g
    rw [walk, if_neg z]
    by_cases parity : k % 2 = 0
    · rw [if_pos parity]
      rwa [show k / 2 + k / 2 = k by omega] at g
    rw [if_neg parity]
    have t := g.pow p
    rw [← pow_mul, ← pow_succ, show k / 2 + k / 2 + 1 = k by omega] at t
    simpa only [Nat.ModEq, Nat.mod_mod] using t

def residue (p k s x : ℕ) := walk (p ^ k * p ^ (k + s)) p 14 k x

def coord (p k s x : ℕ) := residue p k s x / p ^ (k + s)

def Check (p k s x : ℕ) : Prop :=
  residue p k s x = 1 + p ^ (k + s) * coord p k s x

instance checkDecidable (p k s x : ℕ) : Decidable (Check p k s x) := by
  unfold Check
  infer_instance

theorem coordinate {x : ℕ} (limit : k < 2 ^ 14) (test : Check p k s x) :
    (x : ℤ) ^ (p ^ k) ≡ 1 + (p : ℤ) ^ (k + s) * (coord p k s x : ℤ)
      [ZMOD ((p ^ k : ℕ) : ℤ) * (p : ℤ) ^ (k + s)] := by
  have h := (power (p ^ k * p ^ (k + s)) p x limit).symm
  rw [show walk (p ^ k * p ^ (k + s)) p 14 k x = _ from test] at h
  exact_mod_cast Int.natCast_modEq_iff.mpr h

variable {x y z w D u v t r : ℤ}

theorem linear (hd : (q : ℤ) ∣ D) (hn : D ≠ 0)
    (hx : x ^ q ≡ 1 + D * u [ZMOD q * D]) (hy : y ^ q ≡ 1 + D * v [ZMOD q * D])
    (hz : z ^ q ≡ 1 + D * t [ZMOD q * D]) (hw : w ^ q ≡ 1 + D * r [ZMOD q * D])
    (h : D ∣ x ^ a * y ^ b - z ^ c * w ^ d) :
    (q : ℤ) ∣ u * a + v * b - (t * c + r * d) := by
  have g := Raise.power hd h
  have eq (x : ℤ) (a : ℕ) : (x ^ a) ^ q = (x ^ q) ^ a := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [mul_pow, mul_pow, eq x, eq y, eq z, eq w] at g
  have first := Raise.product hd (Raise.scale hd hx a) (Raise.scale hd hy b)
  have second := Raise.product hd (Raise.scale hd hz c) (Raise.scale hd hw d)
  have test := Int.modEq_iff_dvd.mp (second.symm.trans ((Int.modEq_iff_dvd.mpr g).trans first))
  rw [add_sub_add_left_eq_sub, ← mul_sub, mul_comm (q : ℤ)] at test
  exact (mul_dvd_mul_iff_left hn).mp test

end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixPower
