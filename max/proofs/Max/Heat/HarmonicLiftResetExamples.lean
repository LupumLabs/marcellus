import Max.Heat.HarmonicLiftAnnulus
import Max.Heat.HarmonicLiftOutsideTree
import Max.Heat.HarmonicLiftReset

/-! # Nine- and ten-digit reset reductions

The two-lie continuations have short rolling schedules. For each height
a single three-lie residual suffices to settle the next two prices. -/

namespace Max.HarmonicLiftReset

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftOrbit HarmonicLiftRoot
open HarmonicLiftRolling HarmonicLiftDensity TreeLies

set_option autoImplicit false

variable {n r k : ℕ}

/-- The exact rolling schedule test applies because the exterior has
weight one and the whole inside block has weight three. -/
theorem accepted_two_iff (fit : r ≤ n) :
    Accepted n r 2 k ↔ Recheck n (n-r) k := by
  let p := List.replicate r false
  have size : p.length + (n-r) = n := by simp [p, Nat.add_sub_of_le fit]
  apply HarmonicLiftMinimax.checkpoint_iff (prefix_represented n) (prefix_selects n)
    (r := []) (by simp) size List.nil_prefix
  · constructor
    · intro x
      unfold accepted
      split_ifs <;> decide
    · intro x hx
      rw [extensions_nil]
      by_contra miss
      simp [accepted, show x.length ≠ n from miss] at hx
    intro x hx
    have len : x.length = n := by
      by_contra miss
      simp [accepted, miss] at hx
    have hit : p <+: x := by
      by_contra miss
      simp [accepted, len, show ¬List.replicate r false <+: x from miss] at hx
    obtain ⟨y, rfl⟩ := hit
    rw [List.length_append] at len
    exact ⟨y, by omega, rfl⟩
  · rw [extensions_nil]
    intro x hx
    simp [accepted, show x.length = n from hx]
    split <;> decide
  rintro _ ⟨y, hy, rfl⟩
  simp [accepted, p, hy, Nat.add_sub_of_le fit]

theorem nine_two : cost 9 2 = 18 := by
  have win : Game 9 2 18 := (HarmonicLiftMinimax.synthesize_iff_win
    (prefix_represented 9) (prefix_selects 9) 9 0).mp (Option.isSome_iff_exists.mp (by decide))
  exact le_antisymm (cost_le.mpr win) (HarmonicLiftOutsideTree.necessary
    (prefix_represented 9) (by decide) (by decide : 0 < 2) (attained 9 2))

/-- The rejection leaves at most three guesses. Widths one and two
already overspend on the fresh subtree alone. -/
theorem nine_opening_iff (pos : 0 < r) (fit : r ≤ 9) (budget : r+1+k ≤ 22) :
    Opening 9 r 3 k ↔ r = 3 ∧ k = 18 ∧ Accepted 9 3 3 18 := by
  rw [opening_iff fit (by decide), ← cost_le, show 3-1 = 2 by decide, nine_two]
  constructor
  · rintro ⟨low, win⟩
    have width : r = 3 := by
      by_contra ne
      have := HarmonicLiftOutsideTree.necessary (prefix_represented (9-r))
        (by omega) (by decide : 0 < 3) (win.inside fit)
      omega
    obtain rfl : r = 3 := width
    obtain rfl : k = 18 := by omega
    exact ⟨rfl, rfl, win⟩
  rintro ⟨rfl, rfl, win⟩
  exact ⟨le_rfl, win⟩

theorem ten_two : cost 10 2 = 20 := by
  have win : Game 10 2 20 := (HarmonicLiftMinimax.synthesize_iff_win
    (prefix_represented 10) (prefix_selects 10) 10 0).mp (Option.isSome_iff_exists.mp (by decide))
  exact le_antisymm (cost_le.mpr win) HarmonicLiftAnnulus.ten_two

/-- The schedule [1,2,2,1,1] handles both mixed replies to the repeated child. -/
theorem ten_mixed : Accepted 10 3 2 16 :=
  (accepted_two_iff (by decide)).mpr ((synthesize_iff (h := 7) (g := 3) (q := 9)).mp
    ⟨[1,2,2,1,1], by decide⟩).recheck

/-- A three-digit root block can restart at all four possible credits. -/
private theorem restart_four (fit : 3 ≤ n)
    (zero : n ≤ Rounded.price (n-3) 1 - 1)
    (one : 2*n ≤ (Rounded.price (n-3) 2-1-n)*(Rounded.price (n-3) 2-1-n-1))
    (two : cost n 2 ≤ Rounded.price (n-3) 3 - 1)
    (three : cost n 3 ≤ Rounded.price (n-3) 4 - 1) :
    cost n 4 ≤ Rounded.price (n-3) 4 + 3 := by
  apply cost_le.mpr
  apply HarmonicLiftBacktrack.root_block (prefix_selects n) Rounded.budget fit
  intro i ip le
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl
  · exact (truthful (prefix_selects n) (by omega)).mpr zero
  · exact (HarmonicLiftOneLie.exact_budget (prefix_represented n)
      (prefix_selects n) _ 0).mpr one
  · exact cost_le.mp two
  exact cost_le.mp three

theorem nine_prices (residual : Accepted 9 3 3 18) : cost 9 3 = 22 ∧ cost 9 4 = 26 := by
  have win : Opening 9 3 3 18 :=
    (nine_opening_iff (by decide) (by decide) (by decide)).mpr ⟨rfl, rfl, residual⟩
  have three : cost 9 3 ≤ 22 := cost_le.mpr win.game
  have four : cost 9 4 ≤ 26 := restart_four (by decide) (by decide) (by decide)
    (by rw [nine_two]; decide) three
  have low (t : ℕ) (tp : 0 < t) := HarmonicLiftOutsideTree.necessary
    (prefix_represented 9) (by decide) tp (attained 9 t)
  exact ⟨le_antisymm three (low 3 (by decide)), le_antisymm four (low 4 (by decide))⟩

theorem ten_prices (residual : Accepted 10 4 3 18) : cost 10 3 = 24 ∧ cost 10 4 = 28 := by
  have yes : Accepted 10 3 3 20 :=
    Accepted.double (by decide) (by decide) residual (ten_mixed.pad (by decide))
  have win : Opening 10 3 3 20 :=
    (opening_iff (by decide) (by decide)).mpr ⟨cost_le.mp ten_two.le, yes⟩
  have three : cost 10 3 ≤ 24 := cost_le.mpr win.game
  have four : cost 10 4 ≤ 28 := restart_four (by decide) (by decide) (by decide)
    (by rw [ten_two]; decide) three
  exact ⟨le_antisymm three HarmonicLiftAnnulus.ten_three,
    le_antisymm four HarmonicLiftAnnulus.ten_four⟩

/-- The larger residual covers both heights, with no change in budget. -/
theorem prices (residual : Accepted 10 4 3 18) :
    (cost 9 3 = 22 ∧ cost 9 4 = 26) ∧ (cost 10 3 = 24 ∧ cost 10 4 = 28) :=
  ⟨nine_prices residual.drop, ten_prices residual⟩

end Max.HarmonicLiftReset
