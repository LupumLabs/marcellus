import Mathlib.Data.Nat.Basic

/-! Accounting for backtracking through tentative prefix checks. -/

namespace Max.TreeLies

set_option autoImplicit false

/-- Price at a check with h digits left and credit for a further pops.
At a leaf each extra copy offsets one unit of this price. A popped block
may have been chosen earlier with more credit than is available now. -/
structure BacktrackBudget where
  price : ℕ → ℕ → ℕ
  width : ℕ → ℕ → ℕ
  size (h a : ℕ) (hp : 0 < h) (ap : 0 < a) : 1 ≤ width h a ∧ width h a ≤ h
  push (h a : ℕ) (hp : 0 < h) (ap : 0 < a) :
    1 + width h a + price (h - width h a) a ≤ price h a
  pop (h a A : ℕ) (hp : 0 < h) (ap : 0 < a) (le : a ≤ A) :
    1 + price h (a-1) ≤ price (h - width h A) a
  dummy (a : ℕ) (ap : 0 < a) : 2 + price 0 (a-1) ≤ price 0 a
  clean (h : ℕ) : h ≤ price h 0

/-- Each unit of credit costs at least two checks, even at a leaf. -/
theorem BacktrackBudget.floor (b : BacktrackBudget) (h a : ℕ) : h + 2*a ≤ b.price h a := by
  induction a with
  | zero => simpa using b.clean h
  | succ a ih =>
    by_cases hp : h = 0
    · subst h
      have := b.dummy (a+1) (by omega)
      rw [Nat.add_sub_cancel] at this
      omega
    have up := b.push h (a+1) (by omega) (by omega)
    have down := b.pop h (a+1) (a+1) (by omega) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at down
    omega

private theorem one_block {h d : ℕ} (hp : 0 < h) (dp : 0 < d) :
    (h+d-1)/d = (h-min h d+d-1)/d + 1 := by
  by_cases full : d ≤ h
  · rw [show h+d-1 = h-min h d+d-1+d by omega, Nat.add_div_right _ dp]
  rw [show h+d-1 = h-1+d by omega, Nat.add_div_right _ dp,
    Nat.div_eq_of_lt (show h-1 < d by omega),
    Nat.div_eq_of_lt (show h-min h d+d-1 < d by omega)]

/-- Fixed maximum width needs only integer arithmetic. Each pop can
restore at most d digits and one check, besides paying for its own test. -/
def fixedBudget (d : ℕ) (dp : 0 < d) : BacktrackBudget where
  price h a := h + (h+d-1)/d + (d+2)*a
  width h _ := min h d
  size := by intros; omega
  push := by
    intro h a hp _
    rw [one_block hp dp]
    omega
  pop := by
    intro h a A hp ap _
    have cost : (d+2)*a = (d+2)*(a-1) + (d+2) := by
      rw [← Nat.mul_succ, show (a-1).succ = a by omega]
    rw [one_block hp dp, cost]
    omega
  dummy := by
    intro a ap
    rw [show (d+2)*a = (d+2)*(a-1)+(d+2) by rw [← Nat.mul_succ, show (a-1).succ = a by omega]]
    omega
  clean := by intro h; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

/-- A truthful suffix needs no checks. Removing its first check
lets us subtract one throughout the positive-credit region. -/
def discountedFixed (d : ℕ) (dp : 0 < d) : BacktrackBudget :=
  let b := fixedBudget d dp
  { width := b.width
    price := fun h a => if a = 0 then h else b.price h a - 1
    size := b.size
    push := by
      intro h a hp ap
      have := b.push h a hp ap
      have := b.floor (h-b.width h a) a
      rw [if_neg (Nat.ne_of_gt ap), if_neg (Nat.ne_of_gt ap)]
      omega
    pop := by
      intro h a A hp ap le
      have cost := b.pop h a A hp ap le
      rw [if_neg (Nat.ne_of_gt ap)]
      split
      · next last =>
        rw [last] at cost
        have slack : h + 1 ≤ b.price h 0 := by
          simp only [b, fixedBudget, one_block hp dp, Nat.mul_zero, Nat.add_zero]
          exact Nat.add_le_add_left (Nat.le_add_left 1 _) _
        omega
      · have := b.floor h (a-1)
        omega
    dummy := by
      intro a ap
      rw [if_neg (Nat.ne_of_gt ap)]
      split
      · have eq : a = 1 := by omega
        simp only [eq, b, fixedBudget, Nat.mul_one, Nat.div_eq_of_lt (show 0+d-1 < d by omega)]
        omega
      · have := b.dummy a ap
        have := b.floor 0 (a-1)
        omega
    clean := by simp }

end Max.TreeLies
