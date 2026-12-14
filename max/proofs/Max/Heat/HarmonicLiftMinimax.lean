import Max.Heat.HarmonicLiftExtraction
import Max.Heat.RollingNormalization
import Max.Heat.RollingCapacityPlan

/-! Exact two-lie budgets for prefix queries. The lower bound allows
every represented strategy, including branches outside the rolling family. -/

namespace Max.HarmonicLiftMinimax

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftAdaptive HarmonicLiftRobust
open HarmonicLiftRolling

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {n m h k u : ℕ}

/-- The outer region is live and only the tentative region can absorb
lies. If all of it is fresh, allowing rechecks gives the exact test. -/
theorem checkpoint_iff {r p : Word} {w : Word → ℕ}
    (model : Represented ask n) (sel : Selects ask n)
    (outer : r.length + m = n) (inner : p.length + h = n) (nested : r <+: p)
    (state : Checkpoint r p m h 3 w) (live : ∀ x ∈ extensions r m, 0 < w x)
    (fresh : ∀ x ∈ extensions p h, 2 < w x) :
    Wins ask k 0 w ↔ Recheck m h k :=
  ⟨HarmonicLiftExtraction.necessary model outer inner nested live fresh,
    fun plan => plan.wins sel outer inner (by have := nested.length_le; omega) state⟩

/-- Even a strategy using arbitrary prefixes yields a positive schedule.
A terminal game needs no erasure allowance. -/
theorem necessary (model : Represented ask n)
    (win : Sequential ask {x | x.length = n} k u 2) : Fits n n (k-u) := by
  let w := initial {x : Word | x.length = n} 2
  have clean : Wins ask (k-u) 0 w := by
    by_cases stop : Done w
    · exact done stop
    exact (Wins.strip win stop).2
  have fresh (x) (hx : x ∈ extensions [] n) : 2 < w x := by
    rw [extensions_nil] at hx
    simp only [w, initial, if_pos hx]
    decide
  exact (HarmonicLiftExtraction.necessary model (by simp) (by simp) List.prefix_rfl
    (fun x hx => Nat.lt_trans (by decide) (fresh x hx)) fresh clean).uniform

/-- Natural subtraction handles zero digits even with more erasures
than questions. A nonempty word cannot fit zero questions. -/
theorem uniform_iff (model : Represented ask n) (sel : Selects ask n) :
    Sequential ask {x | x.length = n} k u 2 ↔ Fits n n (k-u) := by
  refine ⟨necessary model, fun plan => ?_⟩
  by_cases enough : u ≤ k
  · simpa only [Nat.sub_add_cancel enough] using sufficient sel plan u
  have zero : k-u = 0 := by omega
  have win := sufficient sel plan 0
  rw [zero, Nat.add_zero, Sequential] at win
  exact done win

theorem synthesize_iff_win (model : Represented ask n) (sel : Selects ask n) (q u : ℕ) :
    (∃ cs, synthesize n 0 q = some cs) ↔ Sequential ask {x | x.length = n} (n+q+u) u 2 := by
  rw [synthesize_iff, uniform_iff model sel, Nat.add_sub_cancel, Nat.add_zero]

theorem hundred_digits (model : Represented ask 100) (sel : Selects ask 100) :
    Sequential ask {x | x.length = 100} k u 2 ↔ 126+u ≤ k := by
  rw [uniform_iff model sel]
  constructor
  · intro plan
    by_contra bad
    exact not_fits_100_125 (plan.recheck.pad (by omega)).uniform
  exact fun le => (fits_100_126.recheck.pad (by omega)).uniform

end Max.HarmonicLiftMinimax
