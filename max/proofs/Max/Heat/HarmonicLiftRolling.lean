import Max.Heat.HarmonicLiftOneLie
import Max.Heat.RollingRecheck

/-!
# Rolling prefix checks with two hidden errors

A certified prefix contains every live candidate. A tentative prefix
contains every candidate of weight at least two. One positive check
certifies the old tentative prefix and retains the new one. A negative
check leaves a mixed one-error problem at the old pair of prefixes.
-/

namespace Max.HarmonicLiftRolling

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftAdaptive HarmonicLiftOneLie TreeLies

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {n m h k e c : ℕ}
  {w : Word → ℕ} {r p : Word}

/-- Domination by the pair of prefixes with maximum weight a. -/
structure Checkpoint (r p : Word) (m h a : ℕ) (w : Word → ℕ) : Prop where
  cap : ∀ x, w x ≤ a
  live : ∀ x, 0 < w x → x ∈ extensions r m
  heavy : ∀ x, 1 < w x → x ∈ extensions p h

/-- Outside the guessed prefix, a positive check costs one weight in
addition to the earlier disagreement. Rejection lowers the global cap. -/
private theorem check {t : ℕ} (sel : Selects ask n)
    (outer : r.length + m = n) (inner : p.length + h = n) (le : c ≤ h)
    (state : Checkpoint r p m h (t+2) w)
    (yes : ∀ s : Word, s.length + (h-c) = n → ∀ v ≤ w,
      (∀ x, 0 < v x → x ∈ extensions p h) →
      (∀ x, t < v x → x ∈ extensions s (h-c)) → Wins ask k 0 v)
    (no : ∀ v, Checkpoint r p m h (t+1) v → Wins ask k 0 v) :
    Wins ask (k+1+c) 0 w := by
  apply guess (t := t+1) sel inner le state.cap
    (fun x hx => state.heavy x (by omega))
  intro s hs v sub guessed
  have size : s.length + (h-c) = n := by omega
  have len (x) (hx : 0 < v x) : x.length = n := by
    obtain ⟨u, hu, rfl⟩ := state.live x (hx.trans_le (sub x))
    simp [hu, outer]
  have restart (z : Word → ℕ) (zv : z ≤ v) (cap : ∀ x, z x ≤ t+1) : Wins ask k 0 z :=
    no z ⟨cap, fun x hx => state.live x (hx.trans_le ((zv.trans sub) x)),
      fun x hx => state.heavy x (hx.trans_le ((zv.trans sub) x))⟩
  have shrink (x : Word) (hx : x.take s.length = s) : x.take p.length = s.take p.length := by
    conv => rhs; rw [← hx, List.take_take, min_eq_left (by omega)]
  -- If the guess has no common extension with p, the cap has already fallen.
  by_cases nested : s.take p.length = p
  case neg =>
    apply (restart v le_rfl _).pad (Nat.le_succ _)
    intro x
    by_contra! high
    have lx := len x (by omega)
    have old := state.heavy x ((show 1 < v x by omega).trans_le (sub x))
    have new := (prefix_iff (lx.trans size.symm)).mpr (guessed x high)
    exact nested ((shrink x new).symm.trans ((prefix_iff (lx.trans inner.symm)).mpr old))
  obtain ⟨q, test⟩ := sel s (by omega)
  have hit (x) (hx : t+1 < v x) : ask q x := by
    have lx := len x (by omega)
    exact (test x lx).mpr ((prefix_iff (lx.trans size.symm)).mpr (guessed x hx))
  apply step q
  intro b
  have zv : update ask v q b ≤ v := update_le _ _
  by_cases pos : b
  · have spent {a : ℕ} {x : Word} (hx : a < update ask v q b x) (miss : ¬ask q x) :
        a+1 < v x := by
      rw [update, if_neg (show ask q x ≠ b from fun eq => miss (eq.mpr pos))] at hx
      omega
    refine yes s size _ (zv.trans sub) ?_ ?_
    · intro x hx
      by_cases a : ask q x
      · have lx := len x (hx.trans_le (zv x))
        exact (prefix_iff (lx.trans inner.symm)).mp ((shrink x ((test x lx).mp a)).trans nested)
      exact state.heavy x ((spent hx a).trans_le (sub x))
    intro x hx
    have lx := len x ((Nat.zero_le t).trans_lt (hx.trans_le (zv x)))
    apply (prefix_iff (lx.trans size.symm)).mp
    apply (test x lx).mp
    by_contra miss
    exact miss (hit x (spent hx miss))
  apply restart _ zv
  intro x
  by_cases high : t+1 < v x
  · have bound : v x ≤ t+2 := (sub x).trans (state.cap x)
    rw [update, if_neg (show ask q x ≠ b from fun eq => pos (eq.mp (hit x high)))]
    omega
  exact (zv x).trans (le_of_not_gt high)

/-- After rejection, only the inner prefix can still absorb an error.
Guess until the one-error suffix fits at the next smaller overhead. -/
theorem mixed_budget (sel : Selects ask n) (outer : r.length + m = n)
    (inner : p.length + h = n) (le : h ≤ m) (room : 2*m ≤ e*(e-1))
    (state : Checkpoint r p m h 2 w) : Wins ask (max (m+1) (h+e)) 0 w := by
  rw [← twice_capacity] at room
  cases e with
  | zero =>
    rw [capacity] at room
    have zero : m = 0 := by omega
    subst m
    exact done (finished state.live)
  | succ e =>
    rw [capacity] at room
    let c := min h (h+e-m)
    have left : h-c ≤ capacity e := by unfold c; omega
    have cost : m+1+c ≤ max (m+1) (h+(e+1)) := by unfold c; omega
    apply Wins.pad _ cost
    apply check (t := 0) sel outer inner (min_le_left _ _) state
    · intro s size v sub _ live
      by_cases zero : h-c = 0
      · rw [zero] at live
        exact done (finished live)
      have cap (x) : v x ≤ 2 := (sub x).trans (state.cap x)
      exact (decreasing sel size left cap live).pad (by unfold c at *; omega)
    intro v after
    exact clean sel outer after.cap after.live

/-- A finite schedule wins from every state it dominates. -/
theorem Recheck.wins (sel : Selects ask n) (fit : Recheck m h k) (outer : r.length + m = n)
    (inner : p.length + h = n) (le : h ≤ m) (state : Checkpoint r p m h 3 w) :
    Wins ask k 0 w := by
  induction fit generalizing r p w with
  | stop => exact done (finished state.live)
  | @last m k cost =>
    apply Wins.pad _ cost
    apply check (t := 1) (c := 0) sel outer inner le_rfl state
    · exact fun _ _ _ _ live _ => done (finished live)
    intro v after
    have room : 2*m ≤ (m+1)*(m+1-1) := by
      rw [Nat.succ_sub_one]
      cases m with
      | zero => exact le_rfl
      | succ m => exact Nat.mul_le_mul_right _ (by omega)
    exact (mixed_budget sel outer inner le room after).pad (by omega)
  | @step m h k c e _ _ size room first second _ ih =>
    have enough : (k-c-1)+1+c ≤ k := by omega
    apply Wins.pad _ enough
    apply check (t := 1) sel outer inner size state
    · intro s sz v sub live heavy
      exact ih inner sz (Nat.sub_le _ _) ⟨fun x => (sub x).trans (state.cap x), live, heavy⟩
    intro v after
    exact (mixed_budget sel outer inner le room after).pad (by omega)

theorem wins (sel : Selects ask n) (fit : Fits m h k) (outer : r.length + m = n)
    (inner : p.length + h = n) (le : h ≤ m) (state : Checkpoint r p m h 3 w) :
    Wins ask k 0 w :=
  fit.recheck.wins sel outer inner le state

/-- Start with two empty prefixes. Retry each erased question. -/
theorem sufficient (sel : Selects ask n) (fit : Fits n n k) (u : ℕ) :
    Sequential ask {w | w.length = n} (k+u) u 2 := by
  let s := {w : Word | w.length = n}
  have live (x) (hx : 0 < initial s 2 x) : x ∈ extensions [] n := by
    rw [extensions_nil]
    by_contra h
    exact (show initial s 2 x = 0 from if_neg h).not_gt hx
  have cap (x) : initial s 2 x ≤ 3 := by unfold initial; split <;> omega
  have state : Checkpoint [] [] n n 3 (initial s 2) :=
    ⟨cap, live, fun x hx => live x (by omega)⟩
  exact (wins sel fit (by simp) (by simp) le_rfl state).retry u

end Max.HarmonicLiftRolling
