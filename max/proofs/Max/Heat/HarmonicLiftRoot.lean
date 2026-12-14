import Max.Heat.HarmonicLiftBacktrack
import Max.Heat.TreeBacktrackRounded

/-!
# Taking one more digit at the root

Run a stack budget for height h on a word of length h+1. At the root
spend its check on the extra digit instead. Restoring the root with
positive credit can use the same construction recursively. With no
credit, however, truthful completion needs h+1 questions. The last
pop therefore needs one unit of slack in the old budget.
-/

namespace Max.HarmonicLiftRoot

open AdaptiveProbes HarmonicLiftBatches HarmonicLiftBacktrack TreeLies

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {h n t u : ℕ}

/-- Lift a budget by one digit if the cheapest restart can still
pay for the entire word. The first width may depend on credit. -/
theorem shift (sel : Selects ask (h+1)) (b : BacktrackBudget) (hp : 0 < h)
    (tp : 0 < t) (last : ∀ a, 0 < a → a ≤ t → h + 2 ≤ b.price (h-b.width h a) 1) :
    Sequential ask {x | x.length = h+1} (b.price h t + u) u t := by
  apply Wins.retry
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have push := b.push h t hp tp
    have fits := (b.size h t hp tp).2
    apply Wins.pad (k := b.price (h+1-(b.width h t+1)) t + (b.width h t+1)) _
      (by rw [Nat.succ_sub_succ_eq_sub]; omega)
    apply root_block sel b (by omega)
    intro i ip le
    rw [Nat.succ_sub_succ_eq_sub]
    by_cases low : i = 1
    · subst i
      have := last t tp le_rfl
      exact (fixed sel (d := 1) (by decide) 0 0).pad (by simp [fixedCost]; omega)
    have := b.pop h i t hp ip le
    exact (ih (i-1) (by omega) (by omega) (fun a ap al => last a ap (by omega))).pad
      (by omega)

/-- At height two a first block of two can be popped all the way
back to a truthful root. Keep the last unit of the leaf price. -/
theorem two (sel : Selects ask 2) (t u : ℕ) :
    Sequential ask {x | x.length = 2} (2 + 3*t + u) u t := by
  apply Wins.retry
  induction t using Nat.strong_induction_on with
  | h t ih =>
    let b := fixedBudget 1 (by decide)
    apply Wins.pad (k := b.price (2-2) t + 2) _ (by simp [b, fixedBudget]; omega)
    apply root_block sel b le_rfl
    intro i ip le
    exact (ih (i-1) (by omega)).pad (by simp [b, fixedBudget]; omega)

/-- Guess two digits at every root visit and one at every later
extension. A truthful suffix needs no checks. -/
theorem root_two (sel : Selects ask n) (large : 3 ≤ n) (tp : 0 < t) (u : ℕ) :
    Sequential ask {x | x.length = n} (2*n + 3*t - 3 + u) u t := by
  obtain _ | h := n
  · omega
  let b := discountedFixed 1 (by decide)
  have last (a : ℕ) (_ : 0 < a) (_ : a ≤ t) : h + 2 ≤ b.price (h-b.width h a) 1 := by
    simp [b, discountedFixed, fixedBudget]
    omega
  have win := shift (u := 0) sel b (by omega) tp last
  apply Wins.retry
  exact win.pad (by simp [b, discountedFixed, fixedBudget, tp.ne']; omega)

/-- At height at least two the first minimizing width for one lie
leaves a nonempty suffix. Unit width is no dearer than full
width and wins any tie between them. -/
private theorem narrow (large : 2 ≤ h) : Rounded.width h 1 < h := by
  by_contra! wide
  have eq := le_antisymm (Rounded.width_le (by omega : 0 < h) 1) wide
  have small := (Rounded.minimum h (by decide : 0 < 1) (by decide : 0 < 1)).2
  have one : 1 ≤ (h+h-1) / h := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have bound : Rounded.width h 1 ≤ 1 := small (by
    simp [Rounded.envelope, Rounded.cost, eq]
    omega)
  omega

private theorem last_rounded (large : 2 ≤ h) {a : ℕ} (ap : 0 < a) :
    h + 2 ≤ Rounded.price (h-Rounded.width h a) 1 := by
  have small := Rounded.historical h (by decide : 0 < 1) ap
  have lt := narrow large
  have dp := Rounded.width_pos h 1
  have blocks : 2 ≤ (h + Rounded.width h 1 - 1) / Rounded.width h 1 :=
    (Nat.le_div_iff_mul_le dp).mpr (by omega)
  have extra : 2 + Rounded.width h 1 ≤ Rounded.envelope h 1 := by
    unfold Rounded.envelope Rounded.cost
    omega
  have drop := Rounded.decrement (show 0 < h by omega) (by decide : 0 < 1)
  have mono := Rounded.mono (by decide : 0 < 1) (Nat.sub_le_sub_left small h)
  simp only [Rounded.price, if_neg (by decide : ¬(1 = 0))]
  omega

/-- The rounded envelope can be evaluated on one fewer digit. The
saving is one question precisely when the envelope increases at n. -/
theorem rounded (sel : Selects ask n) (large : 3 ≤ n) (tp : 0 < t) (u : ℕ) :
    Sequential ask {x | x.length = n} (n + 2*t + Rounded.envelope (n-1) t - 2 + u) u t := by
  obtain _ | h := n
  · omega
  have win := shift (u := 0) sel Rounded.budget (by omega) tp
    (fun _ ap _ => last_rounded (by omega) ap)
  apply Wins.retry
  exact win.pad (by simp [Rounded.budget, Rounded.price, tp.ne']; omega)

end Max.HarmonicLiftRoot
