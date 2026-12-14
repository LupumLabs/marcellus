import Max.Heat.HarmonicLiftMinimax
import Max.Heat.HarmonicLiftRoot
import Max.Heat.HarmonicLiftRootLower
import Max.Heat.HarmonicLiftThreeSurvivors

/-!
# Exact uniform games through five digits

The root strategy is sharp at three digits for every positive allowance.
Sharpness at a longer word propagates to all larger allowances once
the preceding height has stabilized. At height five the starting
point comes from the exact two-lie schedule obstruction.
-/

namespace Max.HarmonicLiftRoot

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftBacktrack HarmonicLiftRolling TreeLies

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {n k t u : ℕ}

private theorem feasible (model : Represented ask n)
    (win : Sequential ask {x | x.length = n} k 0 t) : Feasible ask t n k := by
  rw [← extensions_nil] at win
  exact ⟨_, _, tree [] n (by simpa using model), fun x hx => by simp [initial, hx], win⟩

/-- In the canonical game, three questions at the top either buy one
unit of credit or two questions can be removed with one digit. -/
theorem Game.trade (win : Game (n+2) (t+1) k) :
    (∃ j, k = j+2 ∧ Game (n+1) (t+1) j) ∨ (∃ j, k = j+3 ∧ Game (n+2) t j) :=
  HarmonicLiftRoot.trade (feasible (prefix_represented _) win)

/-- The root-two budget is necessary at every allowance from t on. -/
def SharpFrom (n t : ℕ) : Prop :=
  ∀ a, t ≤ a → ∀ j, Game n a j → 2*n + 3*a - 3 ≤ j

/-- One sharp base case suffices at each new height. -/
theorem SharpFrom.next (prev : SharpFrom (n+1) t) :
    SharpFrom (n+2) t ↔ ¬ Game (n+2) t (2*(n+2) + 3*t - 4) := by
  constructor
  · intro sharp win
    have := sharp t le_rfl _ win
    omega
  intro base a le
  induction a, le using Nat.le_induction with
  | base =>
    intro j win
    by_contra! short
    exact base (Wins.pad win (by omega))
  | succ a le ih =>
    intro j ok
    rcases ok.trade with ⟨i, rfl, short⟩ | ⟨i, rfl, low⟩
    · have := prev (a+1) (by omega) i short
      omega
    have := ih i low
    omega

theorem sharp_three : SharpFrom 3 1 := by
  intro a _ j win
  have := HarmonicLiftThreeSurvivors.necessary (n := 3) (by decide) win
  omega

theorem sharp_four : SharpFrom 4 1 := by
  apply sharp_three.next.mpr
  intro win
  have size := (HarmonicLiftOneLie.exact_budget (prefix_represented 4) (prefix_selects 4)
    7 0).mp win
  exact (by decide : ¬ (2*4 ≤ (7-0-4)*(7-0-4-1))) size

theorem sharp_five : SharpFrom 5 2 := by
  have prev : SharpFrom 4 2 := fun a le => sharp_four a (by omega)
  apply prev.next.mpr
  intro win
  have plan := HarmonicLiftMinimax.necessary (prefix_represented 5) (k := 12) (u := 0) win
  exact (synthesize_none_iff (h := 5) (g := 0) (q := 7)).mp (by decide) plan

/-- At height six a single losing budget would suffice for all t ≥ 3. -/
theorem six_reduction : SharpFrom 6 3 ↔ ¬ Game 6 3 17 := by
  have prev : SharpFrom 5 3 := fun a le => sharp_five a (by omega)
  exact prev.next

theorem transfer (model : Represented ask n) (large : 2 ≤ n)
    (win : Sequential ask {x | x.length = n} k u t) : Game n t (k-u) := by
  have active : ¬Done (initial {x : Word | x.length = n} t) := by
    intro stop
    have := HarmonicLiftThreeSurvivors.necessary large
      (show Sequential ask {x | x.length = n} 0 0 t from stop)
    omega
  obtain ⟨_, clean⟩ := Wins.strip win active
  obtain ⟨_, _, tr, fresh, ok⟩ := feasible model clean
  exact game_of_tree tr fresh ok

/-- Convert a lower bound in the canonical model to an exact budget,
including visible erasures, for every represented family selecting all cuts. -/
theorem SharpFrom.exact_budget {a : ℕ} (sharp : SharpFrom n a)
    (model : Represented ask n) (sel : Selects ask n) (large : 3 ≤ n)
    (le : a ≤ t) (tp : 0 < t) :
    Sequential ask {x | x.length = n} k u t ↔ 2*n + 3*t - 3 + u ≤ k := by
  constructor
  · intro win
    have := sharp t le _ (transfer model (by omega) win)
    omega
  intro room
  have win := root_two sel large tp 0
  simpa only [Sequential, Nat.sub_add_cancel (show u ≤ k by omega)] using
    (win.pad (m := k-u) (by omega)).retry u

theorem truthful (sel : Selects ask n) (large : 2 ≤ n) :
    Sequential ask {x | x.length = n} k u 0 ↔ n + u ≤ k := by
  refine ⟨fun h => HarmonicLiftThreeSurvivors.necessary large h, fun le => ?_⟩
  have win := fixed sel (d := 1) (by decide) 0 0
  simpa only [Sequential, Nat.sub_add_cancel (show u ≤ k by omega)] using
    (win.pad (m := k-u) (by simp [fixedCost]; omega)).retry u

theorem two_iff (sel : Selects ask 2) :
    Sequential ask {x | x.length = 2} k u t ↔ 2 + 3*t + u ≤ k := by
  refine ⟨HarmonicLiftThreeSurvivors.necessary (by decide), fun room => ?_⟩
  simpa only [Sequential, Nat.sub_add_cancel (show u ≤ k by omega)] using
    ((two sel t 0).pad (m := k-u) (by omega)).retry u

theorem three_iff (sel : Selects ask 3) :
    Sequential ask {x | x.length = 3} k u t ↔ 3 + 3*t + u ≤ k := by
  by_cases zero : t = 0
  · subst t
    exact truthful sel (by decide)
  refine ⟨HarmonicLiftThreeSurvivors.necessary (by decide), fun room => ?_⟩
  have win := root_two sel (by decide) (Nat.pos_of_ne_zero zero) 0
  simpa only [Sequential, Nat.sub_add_cancel (show u ≤ k by omega)] using
    (win.pad (m := k-u) (by omega)).retry u

theorem four_iff (model : Represented ask 4) (sel : Selects ask 4) :
    Sequential ask {x | x.length = 4} k u t ↔ (if t = 0 then 4 else 3*t+5) + u ≤ k := by
  split
  · next zero =>
    subst t
    exact truthful sel (by decide)
  rw [sharp_four.exact_budget model sel (by decide) (by omega) (by omega)]
  omega

theorem five_iff (model : Represented ask 5) (sel : Selects ask 5) :
    Sequential ask {x | x.length = 5} k u t ↔
      (if t = 0 then 5 else if t = 1 then 9 else 3*t+7) + u ≤ k := by
  split
  · next zero =>
    subst t
    exact truthful sel (by decide)
  split
  · next one =>
    subst t
    rw [HarmonicLiftOneLie.exact_budget model sel]
    constructor
    · intro size
      by_contra! short
      have := Nat.mul_le_mul (show k-u-5 ≤ 3 by omega) (show k-u-5-1 ≤ 2 by omega)
      omega
    intro room
    exact le_trans (by decide : 2*5 ≤ 4*3) (Nat.mul_le_mul (by omega) (by omega))
  rw [sharp_five.exact_budget model sel (by decide) (by omega) (by omega)]
  omega

/-- The three-question trade is only necessary. Its credit alternative
at height five and two lies permits twelve, one below the true cost. -/
theorem trade_strict : Game 5 1 9 ∧ ¬ Game 5 2 12 := by
  constructor
  · exact (five_iff (prefix_represented 5) (prefix_selects 5)).mpr (by decide)
  intro win
  have := sharp_five 2 le_rfl 12 win
  omega

/-- Decreasing the envelope argument by two instead of one already
fails at three digits and a single lie. -/
theorem double_shift_fails : ¬ Game 3 1 (3 + 2*1 + Rounded.envelope (3-2) 1 - 2) := by
  intro win
  have := (three_iff (prefix_selects 3)).mp win
  exact (by decide : ¬ (3 + 3*1 + 0 ≤ 3 + 2*1 + Rounded.envelope (3-2) 1 - 2)) this

end Max.HarmonicLiftRoot
