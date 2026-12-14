import Mathlib.Data.Nat.Basic

/-! A finite schedule for rolling prefix checks with two hidden errors. -/

namespace Max.HarmonicLiftRolling

set_option autoImplicit false

/-- The certified and tentative prefixes have m and h digits left.
The budget k covers both possible answers to every checkpoint test. -/
inductive Fits : ℕ → ℕ → ℕ → Prop
  | stop {k : ℕ} : Fits 0 0 k
  | last {m k : ℕ} (cost : m+2 ≤ k) : Fits m 0 k
  | step {m h k c e : ℕ} (pos : 1 ≤ c) (le : c ≤ h)
      (room : 2*m ≤ e*(e-1)) (outer : c+m+2 ≤ k) (inner : c+1+h+e ≤ k)
      (next : Fits h (h-c) (k-c-1)) : Fits m h k

end Max.HarmonicLiftRolling
