import Max.Heat.HarmonicLiftRollingFits

/-! A check with no new digits can help at a residual checkpoint.
A uniform start always admits a schedule of strictly positive widths. -/

namespace Max.HarmonicLiftRolling

set_option autoImplicit false

/-- Permit a second check of a proper tentative prefix. A zero width
still consumes a question and certifies that prefix on acceptance. -/
inductive Recheck : ℕ → ℕ → ℕ → Prop
  | stop {k : ℕ} : Recheck 0 0 k
  | last {m k : ℕ} (cost : m+2 ≤ k) : Recheck m 0 k
  | step {m h k c e : ℕ} (pos : 1 ≤ h) (proper : 0 < c ∨ h < m) (le : c ≤ h)
      (room : 2*m ≤ e*(e-1)) (outer : c+m+2 ≤ k) (inner : c+1+h+e ≤ k)
      (next : Recheck h (h-c) (k-c-1)) : Recheck m h k

variable {m h j k : ℕ}

theorem Recheck.pad (plan : Recheck m h j) (le : j ≤ k) : Recheck m h k := by
  induction plan generalizing k with
  | stop => exact .stop
  | last cost => exact .last (by omega)
  | step pos proper size room outer inner _ ih =>
    exact .step pos proper size room (by omega) (by omega) (ih (by omega))

theorem Fits.recheck (plan : Fits m h k) : Recheck m h k := by
  induction plan with
  | stop => exact .stop
  | last cost => exact .last cost
  | step pos size room outer inner _ ih =>
    exact .step (by omega) (.inl pos) size room outer inner ih

end Max.HarmonicLiftRolling
