import Max.Heat.RollingRecheck

/-! Normalizing rolling schedules at fixed overhead. -/

namespace Max.HarmonicLiftRolling

set_option autoImplicit false

variable {m h k : ℕ}

private theorem Fits.finish (plan : Fits m 0 k) (pos : 0 < m) : m+2 ≤ k := by
  cases plan with
  | stop => omega
  | last cost => exact cost
  | step => omega

/-- Delete one digit. At a uniform checkpoint the outer height can even
stay fixed, since the triangular test leaves room for the outer test. -/
private theorem Fits.drop_digit (plan : Fits m h k) (pos : 0 < h) (le : h ≤ m)
    {a : ℕ} (small : a ≤ m) (slack : a < m ∨ h = m) :
    Fits a (h-1) (k-1) := by
  induction plan generalizing a with
  | stop | last => omega
  | @step m h k c e cp size room outer inner next ih =>
    by_cases one : h = 1
    · subst h
      exact .last (by omega)
    by_cases all : c = h
    · subst c
      rw [Nat.sub_self] at next
      have terminal := next.finish pos
      refine .step (c := h-1) (e := e) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
      rw [Nat.sub_self]
      exact .last (by omega)
    have extra : 2 ≤ e := by
      by_contra bad
      rw [show e-1 = 0 by omega, Nat.mul_zero] at room
      omega
    refine .step cp (by omega) (e := e) (by omega) (by omega) (by omega) ?_
    rw [show h-1-c = h-c-1 by omega, show k-1-c-1 = k-c-1-1 by omega]
    exact ih (by omega) (by omega) (by omega) (.inl (by omega))

theorem Fits.shorten (plan : Fits m h k) (pos : 0 < h) (le : h ≤ m) :
    Fits (m-1) (h-1) (k-1) :=
  plan.drop_digit pos le (by omega) (.inl (by omega))

private theorem three_of_room {e : ℕ} (large : 1 < m) (room : 2*m ≤ e*(e-1)) :
    3 ≤ e := by
  by_contra low
  have := Nat.le_trans room (Nat.mul_le_mul (show e ≤ 2 by omega) (show e-1 ≤ 1 by omega))
  omega

/-- Replace a recheck by guessing one bit. The first positive width of
the old continuation pays for the new triangular test. -/
private theorem replace_zero (pos : 0 < h) (slack : m+3 ≤ k)
    (plan : Fits h h (k-1)) : Fits m h k := by
  have tri : 2*h ≤ (k-h-3)*(k-h-4) := by
    cases plan with
    | stop | last => omega
    | step cp _ room _ inner _ =>
      exact Nat.le_trans room (Nat.mul_le_mul (by omega) (by omega))
  have shift : 2*m ≤ (k-h-2)*(k-h-3) := by
    by_cases small : k ≤ h+3
    · rw [show k-h-3 = 0 by omega, Nat.zero_mul] at tri
      omega
    rw [show k-h-2 = k-h-4+2 by omega, Nat.add_mul, Nat.mul_comm (k-h-4)]
    omega
  have shorter : Fits h (h-1) (k-1-1) :=
    plan.drop_digit pos (by omega) (by omega) (.inr rfl)
  refine .step (c := 1) (e := k-h-2) (by omega) pos ?_ (by omega) ?_ shorter
  · rwa [show k-h-2-1 = k-h-3 by omega]
  by_contra bad
  rw [show k-h-3 = 0 by omega, Nat.zero_mul] at tri
  omega

/-- Once a positive guess fits the outer test, no rechecks are needed.
Every nonterminal successor already has this slack. -/
theorem Recheck.normalize (plan : Recheck m h k) (le : h ≤ m)
    (slack : 0 < h → m+3 ≤ k) : Fits m h k := by
  induction plan with
  | stop => exact .stop
  | last cost => exact .last cost
  | @step m h k c e pos proper size room outer inner next ih =>
    have cont := ih (Nat.sub_le _ _) (by
      intro live
      have large : 1 < m := by omega
      have := three_of_room large room
      omega)
    by_cases zero : c = 0
    · subst c
      exact replace_zero pos (slack pos) cont
    exact .step (by omega) size room outer inner cont

theorem Recheck.uniform (plan : Recheck h h k) : Fits h h k := by
  apply plan.normalize (by omega)
  intro pos
  cases plan <;> omega

/-- At positive height, a recheck is essential precisely at the outer
floor and only when a uniform search fits the remaining questions. -/
theorem recheck_only_iff (le : h ≤ m) :
    Recheck m h k ∧ ¬ Fits m h k ↔
      0 < h ∧ h < m ∧ k = m+2 ∧ Fits h h (k-1) := by
  constructor
  · rintro ⟨plan, bad⟩
    have tight : ¬ (0 < h → m+3 ≤ k) := fun slack => bad (plan.normalize le slack)
    cases plan with
    | stop | last => omega
    | @step m h k c e pos proper size room outer inner next =>
      have zero : c = 0 := by omega
      subst c
      exact ⟨pos, by omega, by omega, next.uniform⟩
  rintro ⟨pos, lt, rfl, rest⟩
  have tri : 2*h ≤ (m-h-1)*(m-h-2) := by
    cases rest with
    | stop | last => omega
    | step cp _ room _ inner _ =>
      exact Nat.le_trans room (Nat.mul_le_mul (by omega) (by omega))
  have gap : 2 < m-h := by
    by_contra bad
    rw [show m-h-2 = 0 by omega, Nat.mul_zero] at tri
    omega
  constructor
  · refine .step (c := 0) (e := m-h+1) pos (.inr lt) (by omega) ?_ (by omega) (by omega) rest.recheck
    rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
    have lower := Nat.le_trans tri
      (Nat.mul_le_mul (show m-h-1 ≤ m-h-1 by omega) (show m-h-2 ≤ m-h by omega))
    have eq : (m-h-1)*(m-h)+(m-h) = (m-h)*(m-h) := by
      rw [← Nat.succ_mul, show (m-h-1).succ = m-h by omega]
    omega
  intro fit
  cases fit <;> omega

theorem recheck_control : Recheck 4 1 6 ∧ ¬ Fits 4 1 6 := by
  refine (recheck_only_iff (by decide)).mpr ⟨by decide, by decide, rfl, ?_⟩
  exact .step (c := 1) (e := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
    (.last (by decide))

end Max.HarmonicLiftRolling
