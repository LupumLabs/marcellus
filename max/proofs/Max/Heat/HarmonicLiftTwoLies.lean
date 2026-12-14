import Max.Heat.HarmonicLiftRolling
import Max.Heat.RollingSchedule
import Max.Heat.RollingBound
import Max.Heat.TwoLieEnvelope

/-! # Sharp two-error overhead for adaptive harmonic lift identification -/

namespace Max.HarmonicLiftTwoLies

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftRobust HarmonicLiftExterior
open HarmonicLiftRolling RollingBound

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {n k u : ℕ}

noncomputable def lower (n : ℕ) : ℕ :=
  n + ⌈gamma * Real.sqrt n + TreeTwoLies.offset⌉₊

private theorem schedule {m h : ℕ} (hm : h ≤ m) (inv : invariant m h) (room : budget h ≤ k) :
    Fits m h k := by
  induction h using Nat.strong_induction_on generalizing m k with
  | h h ih =>
    by_cases zero : h = 0
    · subst h
      exact .last ((terminal inv).trans room)
    obtain ⟨e, lo, hi, fit, outer, inner, next, cost⟩ :=
      block_step hm (Nat.pos_of_ne_zero zero) inv
    exact .step lo hi fit (outer.trans room) (inner.trans room)
      (ih (h-block h) (by omega) (Nat.sub_le _ _) next (by omega))

theorem necessary (model : Represented ask n) (pos : 0 < n)
    (sol : Sequential ask {w | w.length = n} k u 2) : lower n + u ≤ k := by
  rw [← extensions_nil] at sol
  have tree := HarmonicLiftBatches.tree [] n (ask := ask) (by simpa using model)
  obtain ⟨le, bound⟩ := TreeTwoLies.necessary tree pos (by decide) sol
  have := Nat.ceil_le.mpr (TreeTwoLies.overhead pos bound)
  unfold lower
  omega

theorem fits_budget (n : ℕ) {k : ℕ} (room : budget n ≤ k) : Fits n n k :=
  schedule le_rfl (RollingBound.initial n) room

theorem upper (sel : Selects ask n) (u : ℕ) :
    Sequential ask {w | w.length = n} (budget n + u) u 2 :=
  sufficient sel (fits_budget n le_rfl) u

theorem gap (n : ℕ) : budget n ≤ lower n + 4 := by
  have lt : ⌊gamma * Real.sqrt n⌋₊ < ⌈gamma * Real.sqrt n + TreeTwoLies.offset⌉₊ := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    exact lt_of_le_of_lt (Nat.floor_le (mul_nonneg gamma_pos.le (Real.sqrt_nonneg n)))
      ((lt_add_of_pos_right _ TreeTwoLies.offset_pos).trans_le (Nat.le_ceil _))
  unfold lower budget
  omega

theorem empty (ask : Q → Word → Prop) (u : ℕ) :
    Sequential ask {w | w.length = 0} 0 u 2 := by
  apply done
  apply HarmonicLiftOneLie.finished (p := [])
  rw [extensions_nil]
  intro x hx
  by_contra h
  rw [AdaptiveProbes.initial, if_neg h] at hx
  omega

/-- The bounds apply at every positive length and include erasure retries. -/
def Bounds (ask : Q → Word → Prop) (n u : ℕ) : Prop :=
  (∀ k, Sequential ask {w | w.length = n} k u 2 → lower n + u ≤ k) ∧
    Sequential ask {w | w.length = n} (budget n + u) u 2

theorem mixed_drives (pos : 0 < n) (u : ℕ) : Bounds mixed n u :=
  ⟨fun _ => necessary (fun ⟨a,b,c⟩ => .inl ⟨a,b,c, fun _ _ => Iff.rfl⟩) pos,
    upper (mixed_selects n) u⟩

theorem free_ports (pos : 0 < n) (u : ℕ) : Bounds Lift n u :=
  ⟨fun _ => necessary (divider_drive n) pos, upper (divider_selects n) u⟩

theorem bounded_ports (pos : 0 < n) (u : ℕ) : Bounds (bounded n) n u :=
  ⟨fun _ => necessary (fun d => divider_drive n d.val) pos, upper (bounded_selects n) u⟩

/-- The finite schedule lowers the upper endpoint from 127 to 126. -/
theorem hundred_digits (model : Represented ask 100) (sel : Selects ask 100) (u : ℕ) :
    (∀ k, Sequential ask {w | w.length = 100} k u 2 → 124 + u ≤ k) ∧
      Sequential ask {w | w.length = 100} (126 + u) u 2 := by
  constructor
  · intro k sol
    rw [← extensions_nil] at sol
    have tree := HarmonicLiftBatches.tree [] 100 (ask := ask) (by simpa using model)
    have small : TreeTwoLies.capacity 23 < 100 := by decide +kernel
    have := TreeTwoLies.lower_bound tree (by decide) small sol
    omega
  apply sufficient sel
  exact fits_of_accepts (cs := [9,9,8,8,8,7,7,6,6,5,5,5,4,4,3,3,2,1]) le_rfl (by decide)

end Max.HarmonicLiftTwoLies
