import Max.Heat.HarmonicLiftOutsideShift

/-! # The first improvement from retaining a full outside tree

At height seven the exterior can have six levels. The general
shift theorem with d = 1 applies from this point on. -/

namespace Max.HarmonicLiftOutsideTree

open AdaptiveProbes BatchedProbes TreeLies HarmonicLiftBatches HarmonicLiftRoot

set_option autoImplicit false

variable {A Q : Type*} {ask : Q → A → Prop} {n m t k e : ℕ} {s u : Set A}
  {w : A → ℕ}

/-- Here e counts the lies still available to each outside candidate. -/
theorem necessary_outside (tr : Tree ask n s) (other : Tree ask m u) (sep : Apart ask s u)
    (fresh : ∀ x ∈ s, t+1 < w x) (older : ∀ x ∈ u, e < w x)
    (large : e+4 ≤ n) (room : n ≤ m) (tall : 6 ≤ m) (win : Wins ask k 0 w) :
    n + 3*(t+1) + e + 2 ≤ k :=
  HarmonicLiftOutsideShift.necessary_outside (d := 1) tr other sep fresh older large room
    (Nat.succ_le_succ tall) win

theorem necessary_tree {u : ℕ} (tr : Tree ask n s) (large : 7 ≤ n)
    (tp : 0 < t) (fresh : ∀ x ∈ s, t < w x) (win : Wins ask k u w) :
    n + 3*t + min (t+1) (n-3) + u ≤ k :=
  HarmonicLiftOutsideShift.necessary_tree (d := 1) tr large tp fresh win

section Words

variable {ask : Q → Word → Prop} {u : ℕ}

theorem necessary (model : Represented ask n) (large : 7 ≤ n) (tp : 0 < t)
    (win : Sequential ask {x | x.length = n} k u t) :
    n + 3*t + min (t+1) (n-3) + u ≤ k :=
  HarmonicLiftOutsideShift.necessary (d := 1) model large tp win

theorem sharp (large : 7 ≤ n) : SharpFrom n (n-4) :=
  HarmonicLiftOutsideShift.sharp (d := 1) large

theorem exact_budget (model : Represented ask n) (sel : Selects ask n)
    (large : 7 ≤ n) (dense : n ≤ t+4) :
    Sequential ask {x | x.length = n} k u t ↔ 2*n + 3*t - 3 + u ≤ k :=
  HarmonicLiftOutsideShift.exact_budget (d := 1) model sel (by omega) large dense

end Words

end Max.HarmonicLiftOutsideTree
