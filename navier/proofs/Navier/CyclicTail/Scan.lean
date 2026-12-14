import Mathlib.Data.Nat.Basic

/-! Integer certificate for an orbit of sign-reflected Fourier rows. -/

namespace Navier.CyclicTail

def inward (x : ℕ) : ℕ := if x = 0 then 1 else x - 1

def Inactive (x w y z : ℕ) : Prop := (x < 3 ∨ w < 3) ∧ y < 3 ∧ z < 3

/-- Nonnegative trace and determinant of the scaled two-plane comparison. -/
def Fits (x w y z cap : ℕ) : Prop :=
  let d := y * y + z * z
  let a := x * x + d
  let b := w * w + d
  let ab := a * b
  let r := (x + w) * y
  let trace := (ab + 1) * r * r + (a * a * a + b * b * b) * z * z
  let minor := r * r + ab * z * z
  let scaled := 2 * ab * cap
  let lam := scaled * scaled
  trace * 900000000 ≤ 2 * ab * lam ∧
  trace * 900000000 * lam ≤ ab * lam * lam + minor * minor * 900000000 * 900000000

def Covers (x w y z cap : ℕ) : Prop := Inactive x w y z ∨ Fits x w y z cap

def PairBound (x y z cost : ℕ) : Prop :=
  ∃ lo hi, Covers x (inward x) y z lo ∧ Covers x (x + 1) y z hi ∧ lo + hi = cost

def RowBound (x y z budget : ℕ) : Prop :=
  ∃ p q r, PairBound x y z p ∧ PairBound y z x q ∧ PairBound z x y r ∧ p + q + r ≤ budget

def Near (budget : ℕ) : Prop :=
  ∀ x y z, x < 7 → y < 7 → z < 7 → RowBound x y z budget

end Navier.CyclicTail
