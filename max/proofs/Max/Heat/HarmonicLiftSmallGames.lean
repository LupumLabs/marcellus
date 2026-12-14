import Max.Heat.HarmonicLiftOutsideTree

/-! # Uniform prefix games at heights six through eight

Use adjacent capacity tests for one and two lies. At eight digits
and three lies the optimal price is strictly below the root-two bound.
Every higher allowance is covered by the outside tree bound. -/

namespace Max.HarmonicLiftRoot

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftRolling TreeLies

set_option autoImplicit false

variable {n t k u : ℕ} {Q : Type*} {ask : Q → Word → Prop}

/-- For a three-lie start, certify all ways the initial block can be
popped. At two remaining lies a rolling schedule can beat the stack. -/
theorem restart_three {d : ℕ} (model : Represented ask n) (sel : Selects ask n)
    (size : d ≤ n) (clean : n+1 ≤ Rounded.price (n-d) 1)
    (one : 2*n ≤ (Rounded.price (n-d) 2-1-n)*(Rounded.price (n-d) 2-2-n))
    (two : Fits n n (Rounded.price (n-d) 3-1)) :
    Sequential ask {x | x.length = n} (Rounded.price (n-d) 3 + d) 0 3 := by
  refine HarmonicLiftBacktrack.root_block (t := 3) sel Rounded.budget size ?_
  intro i ip le
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl
  · apply (HarmonicLiftBacktrack.fixed sel (by decide : 0 < 1) 0 0).pad
    simp [Rounded.budget, HarmonicLiftBacktrack.fixedCost]
    omega
  · apply (HarmonicLiftOneLie.exact_budget model sel _ 0).mpr
    change 2*n ≤ (Rounded.price (n-d) 2-1-n)*(Rounded.price (n-d) 2-1-n-1)
    rwa [show Rounded.price (n-d) 2-1-n-1 = Rounded.price (n-d) 2-2-n by omega]
  exact HarmonicLiftRolling.sufficient sel two 0

theorem eight_three (model : Represented ask 8) (sel : Selects ask 8) :
    Sequential ask {x | x.length = 8} k u 3 ↔ 21+u ≤ k := by
  have upper : Sequential ask {x | x.length = 8} 21 0 3 :=
    restart_three (d := 3) model sel (by decide) (by decide) (by decide)
      ((synthesize_iff (h := 8) (g := 0) (q := 9)).mp
        (Option.isSome_iff_exists.mp (by decide)))
  exact Wins.price (k := 20) upper (fun win => by
    have := HarmonicLiftOutsideTree.necessary model (by decide) (by decide : 0 < 3) win
    omega) k u

private theorem small {a b : ℕ} (model : Represented ask n) (sel : Selects ask n)
    (large : 2 ≤ n) (few : t ≤ 2)
    (one : (a-n)*(a-n-1) < 2*n ∧ 2*n ≤ (a+1-n)*(a+1-n-1))
    (two : synthesize n 0 b = none ∧ (synthesize n 0 (b+1)).isSome = true) :
    Sequential ask {x | x.length = n} k u t ↔
      (if t = 0 then n else if t = 1 then a+1 else n+b+1) + u ≤ k := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
  · exact truthful sel large
  · exact Wins.price (k := a) ((HarmonicLiftOneLie.exact_budget model sel (a+1) 0).mpr one.2)
      (fun win => one.1.not_ge ((HarmonicLiftOneLie.exact_budget model sel a 0).mp win)) k u
  have win := (HarmonicLiftMinimax.synthesize_iff_win model sel (b+1) 0).mp
    (Option.isSome_iff_exists.mp two.2)
  exact Wins.price (k := n+b) win (fun h => (synthesize_none_iff.mp two.1)
    (HarmonicLiftMinimax.necessary model (k := n+b) (u := 0) h)) k u

theorem six_iff (model : Represented ask 6) (sel : Selects ask 6) :
    Sequential ask {x | x.length = 6} k u t ↔
      (if t = 0 then 6 else if t = 1 then 10 else if t = 2 then 14 else 3*t+9) + u ≤ k := by
  by_cases few : t ≤ 2
  · rw [small (a := 9) (b := 7) model sel (by decide) few (by decide) (by decide)]
    split_ifs <;> omega
  rw [HarmonicLiftSaturation.exact_budget model sel (by decide) (by omega)]
  split_ifs <;> omega

theorem seven_iff (model : Represented ask 7) (sel : Selects ask 7) :
    Sequential ask {x | x.length = 7} k u t ↔
      (if t = 0 then 7 else if t = 1 then 12 else if t = 2 then 16 else 3*t+11) + u ≤ k := by
  by_cases few : t ≤ 2
  · rw [small (a := 11) (b := 8) model sel (by decide) few (by decide) (by decide)]
    split_ifs <;> omega
  rw [HarmonicLiftOutsideTree.exact_budget model sel (by decide) (by omega)]
  split_ifs <;> omega

theorem eight_iff (model : Represented ask 8) (sel : Selects ask 8) :
    Sequential ask {x | x.length = 8} k u t ↔
      (if t = 0 then 8 else if t = 1 then 13 else if t = 2 then 17
        else if t = 3 then 21 else 3*t+13) + u ≤ k := by
  by_cases few : t ≤ 2
  · rw [small (a := 12) (b := 8) model sel (by decide) few (by decide) (by decide)]
    split_ifs <;> omega
  by_cases three : t = 3
  · subst t
    exact eight_three model sel
  rw [HarmonicLiftOutsideTree.exact_budget model sel (by decide) (by omega)]
  split_ifs <;> omega

end Max.HarmonicLiftRoot
