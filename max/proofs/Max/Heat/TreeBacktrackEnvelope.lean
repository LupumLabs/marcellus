import Mathlib.Tactic.Linarith
import Max.Heat.TreeBacktrackBudget

/-! # The limitation of local stack budgets

At any positive lie density, a fixed width matches the best price
satisfying the local push and pop inequalities to first order. This
compares certificates. It imposes no lower bound on unrestricted play. -/

namespace Max.TreeLies.BacktrackBudget

set_option autoImplicit false

variable {h a d j N : ℕ} (b : BacktrackBudget)

/-- Compare h/i + i*a without rounding or division. -/
private def Covers (h a w i : ℕ) : Prop := h + i*i*a ≤ i*w

/-- An improving width has to lie strictly between the two successor
widths. In that case the two required height intervals are disjoint. -/
private theorem combine {x y w : ℕ} (hp : h ≤ N^3) (large : N < a)
    (dp : 0 < d) (le : d ≤ h)
    (np : 0 < N) (jp : 0 < j)
    (hor : d < h → ∃ i > 0, Covers (h-d) a x i) (ver : Covers h (a-1) y j)
    (move : x+1 ≤ w) (undo : y+d ≤ w) :
    ∃ z > 0, Covers h a w z := by
  unfold Covers at *
  have sub : h-d+d = h := Nat.sub_add_cancel le
  have pred : a-1+1 = a := by omega
  have right := Nat.mul_le_mul_left j undo
  by_cases short : j ≤ d
  · exact ⟨j, jp, by linarith [congrArg (fun z => j*j*z) pred, Nat.mul_le_mul_left j short]⟩
  by_cases fits : h+d*d*a ≤ d*w
  · exact ⟨d, dp, fits⟩
  have hit : d*w < h+d*d*a := by omega
  -- Beating d via the smaller credit forces h above this crossing.
  have low : d*j*(a-1) < h := by
    by_contra! small
    have cross := Nat.mul_le_mul_left (j-d) small
    have eq : j-d+d = j := by omega
    have gap : j*h + d*d*j*(a-1) ≤ d*j*j*(a-1) + d*h := by
      linarith only [cross, congrArg (fun z => z*h) eq,
        congrArg (fun z => z*(d*j*(a-1))) eq]
    linarith only [gap, Nat.mul_le_mul_left d ver, Nat.mul_le_mul_left d right,
      Nat.mul_lt_mul_of_pos_left hit jp, congrArg (fun z => d*d*j*z) pred]
  have small : d < N := by
    by_contra! big
    have many := Nat.mul_le_mul (Nat.mul_le_mul big (show N ≤ j by omega))
      (show N ≤ a-1 by omega)
    linarith only [many, hp, low]
  have full : d < h := by
    have many := Nat.mul_le_mul (Nat.mul_le_mul_left d jp) (show 1 ≤ a-1 by omega)
    simpa using lt_of_le_of_lt many low
  obtain ⟨i, ip, prev⟩ := hor full
  have left := Nat.mul_le_mul_left i move
  by_cases wide : d ≤ i
  · exact ⟨i, ip, by linarith⟩
  exfalso
  -- The push would need h below d*(i*a+1). Since i < d < j and
  -- d < N < a, the two requirements cannot hold together.
  have sep : i*a+1 ≤ j*(a-1) := by
    have far := Nat.mul_le_mul_right (a-1) (show i+2 ≤ j by omega)
    linarith [congrArg (fun z => i*z) pred]
  have enough : d*(i*a+1) ≤ h := by
    linarith only [low, Nat.mul_le_mul_left d sep]
  have cross := Nat.mul_le_mul_left (d-i) enough
  have eq : d-i+i = d := by omega
  have gap : d*d*(i*a+1) + i*h ≤ d*h + i*d*(i*a+1) := by
    linarith only [cross, congrArg (fun z => z*h) eq,
      congrArg (fun z => z*(d*(i*a+1))) eq]
  linarith only [gap, Nat.mul_le_mul_left d prev, Nat.mul_le_mul_left d left,
    Nat.mul_lt_mul_of_pos_left hit ip, congrArg (fun z => d*z) sub]

private def excess (h a N : ℕ) : ℕ := b.price h a - (h+2*a) + 2*N^2

private theorem cover (hp : 0 < h) (cap : h ≤ N^3) (a : ℕ) :
    ∃ i > 0, Covers h a (b.excess h a N) i := by
  have np : 0 < N := by
    by_contra! bad
    rw [show N = 0 by omega] at cap
    simp at cap
    omega
  induction h using Nat.strong_induction_on generalizing a with
  | h h ih =>
    induction a using Nat.strong_induction_on with
    | h a lower =>
      by_cases tiny : a ≤ N
      · refine ⟨N, np, ?_⟩
        have bound : 2*N^2 ≤ b.excess h a N := by unfold excess; omega
        unfold Covers
        linarith only [cap, Nat.mul_le_mul_left (N*N) tiny, Nat.mul_le_mul_left N bound]
      let d := b.width h a
      have ap : 0 < a := by omega
      obtain ⟨dp, le⟩ := b.size h a hp ap
      have move := b.push h a hp ap
      have undo := b.pop h a a hp ap le_rfl
      obtain ⟨j, jp, prev⟩ := lower (a-1) (by omega)
      refine combine (x := b.excess (h-d) a N) cap (by omega) dp le np jp ?_ prev ?_ ?_
      · intro lt
        exact ih (h-d) (by omega) (by omega) (by omega) a
      · have after := b.floor (h-d) a
        have before := b.floor h a
        dsimp only [excess, d] at *
        omega
      · have after := b.floor h (a-1)
        have before := b.floor h a
        dsimp only [excess, d] at *
        omega

/-- At any positive height through N³ some fixed width costs at most
2N² more than this certificate. Take N the ceiling cube root of h. -/
theorem fixed_comparison (hp : 0 < h) (cap : h ≤ N^3) (a : ℕ) :
    ∃ d > 0, h + (h+d-1)/d + (d+2)*a ≤ b.price h a + 2*N^2 := by
  obtain ⟨d, dp, bound⟩ := b.cover hp cap a
  unfold Covers at bound
  have cost : d*a ≤ b.excess h a N := by
    apply Nat.le_of_mul_le_mul_left _ dp
    linarith only [bound, hp]
  have div : (h+d-1)/d ≤ b.excess h a N - d*a := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul dp).mpr
    have add := congrArg (fun z => d*z) (Nat.sub_add_cancel cost)
    have eq : h+d-1+1 = h+d := by omega
    linarith only [bound, add, eq]
  refine ⟨d, dp, ?_⟩
  have := b.floor h a
  unfold excess at div cost
  rw [Nat.add_mul]
  omega

end Max.TreeLies.BacktrackBudget
