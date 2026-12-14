import Max.Heat.HarmonicLiftAnnulus
import Max.Heat.HarmonicLiftNestedTrade
import Max.Heat.PrefixChainGuided

/-! # Persistence of the root-two price

A first return to a strict saving must come from the shorter word
at the new allowance. The width-two envelope and the previous height's
saturation bound leave only a finite interval to inspect. -/

namespace Max.HarmonicLiftPersistence

open HarmonicLiftRoot HarmonicLiftDensity HarmonicLiftOutsideShift TreeLies

set_option autoImplicit false

variable {n t s : ℕ}

private theorem upper (large : 3 ≤ n) (pos : 0 < t) :
    cost n t ≤ 2*n + 3*t - 3 :=
  cost_le.mpr (root_two (prefix_selects n) large pos 0)

/-- Below this allowance the width-two term already saves a question. -/
theorem necessary (large : 4 ≤ n) (eq : cost n t = 2*n + 3*t - 3) :
    n ≤ 2*t + 2 := by
  by_cases pos : 0 < t
  · have bound := cost_le.mpr (rounded (prefix_selects n) (by omega) pos 0)
    have width := (Rounded.minimum (n-1) pos (by decide : 0 < 2)).1
    unfold Rounded.cost at width
    omega
  have cheap : cost n 0 ≤ n :=
    cost_le.mpr ((truthful (prefix_selects n) (by omega)).mpr le_rfl)
  rw [show t = 0 by omega] at eq
  omega

/-- The trade needs sharpness at the preceding height only from the
*next* allowance on. -/
theorem propagate (large : 4 ≤ n) (eq : cost n t = 2*n + 3*t - 3)
    (prev : SharpFrom (n-1) (t+1)) : SharpFrom n t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  intro a le
  induction a, le using Nat.le_induction with
  | base =>
    intro j win
    exact eq ▸ cost_le.mpr win
  | succ a le ih =>
    intro j win
    rcases win.trade with ⟨i, rfl, shorter⟩ | ⟨i, rfl, less⟩
    · have := prev (a+1) (by omega) i shorter
      omega
    have := ih i less
    omega

/-- A counterexample would contain two adjacent allowances witnessing
the reversal and a strict saving one height lower. -/
theorem reversal (large : 5 ≤ n) (eq : cost n s = 2*n + 3*s - 3)
    (failure : ¬ SharpFrom n s) :
    ∃ t, s ≤ t ∧ n ≤ 2*t + 2 ∧ t + HarmonicLiftOutsideShift.shift (n-1) + 5 < n ∧
      cost n t = 2*n + 3*t - 3 ∧ cost n (t+1) < 2*n + 3*t ∧
      cost (n-1) (t+1) < 2*(n-1) + 3*t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  rw [show m+2-1 = m+1 by omega]
  have first := necessary (by omega) eq
  unfold SharpFrom at failure
  push Not at failure
  obtain ⟨a, le, j, win, short⟩ := failure
  have cheaper := lt_of_le_of_lt (cost_le.mpr win) short
  clear win short j
  induction a, le using Nat.le_induction with
  | base => omega
  | succ t le ih =>
    by_cases save : cost (m+2) t < 2*(m+2) + 3*t - 3
    · exact ih save
    have here := le_antisymm (upper (n := m+2) (by omega) (by omega : 0 < t))
      (le_of_not_gt save)
    rcases (attained (m+2) (t+1)).trade with ⟨i, h, smaller⟩ | ⟨i, h, fewer⟩
    · have := cost_le.mpr smaller
      refine ⟨t, le, by omega, ?_, here, by omega, by omega⟩
      by_contra! late
      have prev := sharp (n := m+1) (d := HarmonicLiftOutsideShift.shift (m+1))
        ((shift_iff (by omega : 4 ≤ m+1)).mp le_rfl)
      have := prev (t+1) (by omega) i smaller
      omega
    have := cost_le.mpr fewer
    omega

/-- At heights five through fifteen the arithmetic interval contains
only the two indicated pairs. -/
private theorem window (lo : 5 ≤ n) (hi : n ≤ 15) (early : n ≤ 2*t + 2)
    (late : t + HarmonicLiftOutsideShift.shift (n-1) + 5 < n) :
    (n = 14 ∧ t = 6) ∨ (n = 15 ∧ t = 7) := by
  have one := shift_iff (d := 1) (show 4 ≤ n-1 by omega)
  have two := shift_iff (d := 2) (show 4 ≤ n-1 by omega)
  rw [show capacity (1+3) = 6 by decide] at one
  rw [show capacity (2+3) = 10 by decide] at two
  omega

/-- Once the root-two strategy is optimal it remains optimal, through
height fifteen. This does not assume an exact table at any height. -/
theorem through_fifteen (lo : 5 ≤ n) (hi : n ≤ 15)
    (eq : cost n s = 2*n + 3*s - 3) : SharpFrom n s := by
  by_contra failure
  obtain ⟨t, _, early, late, sat, _⟩ := reversal lo eq failure
  rcases window lo hi early late with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := cost_le.mpr (PrefixChain.fourteen_six.game (n := 14) (t := 6))
    omega
  have := cost_le.mpr (PrefixChain.fifteen_seven.game (n := 15) (t := 7))
  omega

private theorem shift_fifteen : HarmonicLiftOutsideShift.shift 15 = 2 := by
  have lo := (shift_iff (d := 2) (by decide : 4 ≤ 15)).mpr (by decide)
  have hi := mt (shift_iff (d := 3) (by decide : 4 ≤ 15)).mp (by decide)
  omega

/-- The four entries are ordered by height, with allowances eight and
nine in each row. A saving at fifteen and nine requires a saving in
the preceding column too, by annulus descent. -/
theorem sixteen_iff :
    (∃ s, cost 16 s = 2*16 + 3*s - 3 ∧ ¬ SharpFrom 16 s) ↔
      (cost 15 8 = 50 ∧ cost 15 9 = 53) ∧ (cost 16 8 = 53 ∧ cost 16 9 = 55) := by
  constructor
  · rintro ⟨s, eq, failure⟩
    obtain ⟨t, _, early, late, sat, save, prev⟩ := reversal (by decide) eq failure
    change t + HarmonicLiftOutsideShift.shift 15 + 5 < 16 at late
    rw [shift_fifteen] at late
    have eight : t = 8 := by
      by_contra ne
      obtain rfl : t = 7 := by omega
      have := cost_le.mpr (PrefixChain.sixteen_seven.game (n := 16) (t := 7))
      omega
    subst t
    change cost 15 9 < 54 at prev
    change cost 16 9 < 56 at save
    have low := lower (by decide : 4 ≤ 15) (by decide : 0 < 9)
    rw [shift_fifteen] at low
    have high := lower (by decide : 4 ≤ 16) (by decide : 0 < 9)
    have shift16 := (shift_iff (d := 3) (by decide : 4 ≤ 16)).mpr (by decide)
    refine ⟨⟨?_, by omega⟩, sat, by omega⟩
    have bound := HarmonicLiftAnnulus.plateau (n := 15) (t := 8)
      (by rw [shift_fifteen]; decide) (by decide) (by rw [shift_fifteen])
    rw [shift_fifteen] at bound
    by_contra ne
    have enough : 51 ≤ cost 15 8 := by omega
    have := HarmonicLiftAnnulus.descent (n := 15) (t := 9) (d := 2)
      (by decide) (by decide) enough
    omega
  rintro ⟨_, sat, save⟩
  refine ⟨8, sat, fun all => ?_⟩
  have := all 9 (by decide) _ (attained _ _)
  omega

/-- If the game two digits shorter has saturated, the only possible
saving must also save at the preceding lie allowance. -/
theorem credit (large : 6 ≤ n) (pos : 2 ≤ t)
    (near : n ≤ t + HarmonicLiftOutsideShift.shift (n-2) + 5) :
    min (2*n + 3*t - 3) (cost n (t-1) + 3) ≤ cost n t := by
  have bound := HarmonicLiftNestedTrade.trade (n := n) (by omega) pos
  rw [price (by omega : 3 ≤ n-2) (by omega : n-2 ≤ t + HarmonicLiftOutsideShift.shift (n-2) + 3)]
    at bound
  omega

/-- The exact reversal pattern at height sixteen is impossible. -/
theorem no_rectangle :
    ¬ ((cost 15 8 = 50 ∧ cost 15 9 = 53) ∧ (cost 16 8 = 53 ∧ cost 16 9 = 55)) := by
  rintro ⟨_, sat, save⟩
  have le := (shift_iff (d := 2) (by decide : 4 ≤ 14)).mpr (by decide)
  have bound := credit (by decide : 6 ≤ 16) (by decide : 2 ≤ 9) (by
    change 16 ≤ 9 + HarmonicLiftOutsideShift.shift 14 + 5
    omega)
  change min 56 (cost 16 8 + 3) ≤ cost 16 9 at bound
  omega

theorem through_nineteen (lo : 5 ≤ n) (hi : n ≤ 19)
    (eq : cost n s = 2*n + 3*s - 3) : SharpFrom n s := by
  by_cases prior : n ≤ 15
  · exact through_fifteen lo prior eq
  by_contra failure
  by_cases jump : n = 16
  · subst n
    exact no_rectangle (sixteen_iff.mp ⟨s, eq, failure⟩)
  obtain ⟨t, _, early, _, sat, save, _⟩ := reversal lo eq failure
  have gap : t + HarmonicLiftOutsideShift.shift (n-2) + 6 < n := by
    by_contra! close
    have bound := credit (by omega : 6 ≤ n) (by omega : 2 ≤ t+1) (by omega)
    rw [Nat.add_sub_cancel, sat] at bound
    omega
  have two := (shift_iff (d := 2) (by omega : 4 ≤ n-2)).mpr
    (by rw [show capacity (2+3) = 10 by decide]; omega)
  have three := shift_iff (d := 3) (by omega : 4 ≤ n-2)
  rw [show capacity (3+3) = 15 by decide] at three
  rcases (show (n = 17 ∧ t = 8) ∨ (n = 18 ∧ t = 8) ∨ (n = 19 ∧ t = 9) by omega)
    with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have := cost_le.mpr (PrefixChain.seventeen_eight.game (n := 17) (t := 8))
    omega
  · have := cost_le.mpr (PrefixChain.eighteen_eight.game (n := 18) (t := 8))
    omega
  have := cost_le.mpr (PrefixChain.nineteen_nine.game (n := 19) (t := 9))
  omega

end Max.HarmonicLiftPersistence
