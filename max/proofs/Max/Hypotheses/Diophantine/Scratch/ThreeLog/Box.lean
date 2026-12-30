import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Short

/-! # A finite certificate for one exponent bound

The three component tests certify the residues themselves. Each of the
three rows must be a short modular multiple of the resulting coefficient
vector, and the ordinary integer determinant must be nonzero. The box
allows zero components and excludes only the all-zero exponent vector.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Box

open Equation Binary Short
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false

structure Rows where
  first : Row
  second : Row
  third : Row

def valid (q D H x y z : ℕ) (t : Rows) : Prop :=
  0 < D ∧ q ∣ D ∧ q < 2 ^ 320 ∧
  Check q D x ∧ Check q D y ∧ Check q D z ∧
  fits q H (coord q D x) (coord q D y) (coord q D z) t.first ∧
  fits q H (coord q D x) (coord q D y) (coord q D z) t.second ∧
  fits q H (coord q D x) (coord q D y) (coord q D z) t.third ∧
  det t.first t.second t.third ≠ 0

instance validDecidable (q D H x y z : ℕ) (t : Rows) : Decidable (valid q D H x y z t) := by
  unfold valid
  infer_instance

variable {q D H x y z a b e p r N : ℕ} {t : Rows}

theorem vanish (h : valid q D H x y z t) (ha : a ≤ H) (hb : b ≤ H) (he : e ≤ H)
    (dv : (D : ℤ) ∣ (x : ℤ) ^ a * (y : ℤ) ^ b - (z : ℤ) ^ e) :
    a = 0 ∧ b = 0 ∧ e = 0 := by
  obtain ⟨pos, dvd, limit, cx, cy, cz, f, g, j, ne⟩ := h
  have hd : (q : ℤ) ∣ D := by exact_mod_cast dvd
  have test := Raise.linear hd (Int.natCast_ne_zero.mpr pos.ne')
    (coordinate limit cx) (coordinate limit cy) (coordinate limit cz) dv
  exact independent ne (zero f ha hb he test) (zero g ha hb he test) (zero j ha hb he test)

/-- The remaining block w is not divisible by the indicated prime power. -/
def Restricts (p N x y H : ℕ) : Prop :=
  ∀ {w a b e : ℕ}, sign w (x ^ a * y ^ b) (11 ^ e) →
    exponents a b e ≠ 0 → vecInfNorm (exponents a b e) ≤ H → ¬p ^ N ∣ w

theorem verify (r q : ℕ) (hr : Even r) (t : Rows)
    (h : valid q (p ^ N) H (x ^ r) (y ^ r) (11 ^ r) t) : Restricts p N x y H := by
  intro w a b e sol nz size dvd
  rw [norm] at size
  obtain ⟨ha, hb, he⟩ := show a ≤ H ∧ b ≤ H ∧ e ≤ H by omega
  have power := (show ((p ^ N : ℕ) : ℤ) ∣ (w : ℤ) by exact_mod_cast dvd).trans
    (Signs.powers sol hr)
  push_cast at power
  have test : ((p ^ N : ℕ) : ℤ) ∣
      ((x ^ r : ℕ) : ℤ) ^ a * ((y ^ r : ℕ) : ℤ) ^ b - ((11 ^ r : ℕ) : ℤ) ^ e := by
    push_cast
    simpa only [mul_pow, ← pow_mul, Nat.mul_comm] using power
  obtain ⟨rfl, rfl, rfl⟩ := vanish h ha hb he test
  exact nz (by ext i; fin_cases i <;> simp [exponents])

end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Box
