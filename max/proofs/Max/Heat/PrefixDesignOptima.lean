import Max.Heat.PrefixDesignCount

/-! Optimal prefix multiplicities with an optional lower bound on
the number of positive readings at every leaf. -/

namespace Max.PrefixDesign

open Design

set_option autoImplicit false

variable {n d r m : ℕ}

/-- Pairwise distance d and distance at least r from the empty pool. -/
def feasible (n d r : ℕ) : Set (Design n) :=
  {t | t.Separated d ∧ r ≤ t.near}

def optima (n d r : ℕ) : Set (Design n) :=
  {t ∈ feasible n d r | ∀ s ∈ feasible n d r, t.cost ≤ s.cost}

def budget (n d r : ℕ) :=
  if n = 0 then r else (2^n - 1) * halfUp d + max r (d/2)

private theorem price_bound (n d : ℕ) (hm : r ≤ m) :
    budget n d r ≤ price n d m := by
  cases n with
  | zero => simpa [budget, price]
  | succ n =>
    rw [budget, if_neg (by omega), price, Nat.succ_mul n]
    omega

theorem budget_le {t : Design n} (ht : t ∈ feasible n d r) : budget n d r ≤ t.cost :=
  (price_bound n d ht.2).trans (lower ht.1)

private def target (n d r : ℕ) := if n = 0 then r else max r (d/2)

private theorem target_ge (n d r : ℕ) : r ≤ target n d r := by
  unfold target
  split <;> omega

private theorem price_target (n d r : ℕ) : price n d (target n d r) = budget n d r := by
  cases n with
  | zero => simp [target, price, budget]
  | succ n =>
    have h : d/2 - max r (d/2) = 0 := by omega
    simp [target, price, budget, h]

theorem attained (n d r : ℕ) : ∃ t ∈ feasible n d r, t.cost = budget n d r := by
  obtain ⟨t, sep, near, cost⟩ := tight_nonempty n d (target n d r)
  exact ⟨t, ⟨sep, near.symm ▸ target_ge n d r⟩, cost.trans (price_target ..)⟩

theorem mem_optima {t : Design n} :
    t ∈ optima n d r ↔ t ∈ feasible n d r ∧ t.cost = budget n d r := by
  constructor
  · rintro ⟨ht, best⟩
    obtain ⟨s, hs, eq⟩ := attained n d r
    exact ⟨ht, le_antisymm ((best s hs).trans_eq eq) (budget_le ht)⟩
  exact fun ⟨ht, eq⟩ => ⟨ht, fun _ hs => eq.trans_le (budget_le hs)⟩

private theorem unique_target (regular : ¬(n = 1 ∧ r ≤ d/2)) (hm : r ≤ m)
    (eq : price n d m ≤ budget n d r) : m = target n d r := by
  cases n with
  | zero => simp [budget, price] at eq; exact le_antisymm eq hm
  | succ n =>
    rw [budget, if_neg (by omega), price, Nat.succ_mul n] at eq
    rw [target, if_neg (by omega)]
    by_cases small : m < d/2
    · have := Nat.mul_pos (show 0 < n by omega) (show 0 < d/2 - m by omega)
      omega
    omega

private theorem regular_optima (regular : ¬(n = 1 ∧ r ≤ d/2)) :
    optima n d r = tight n d (target n d r) := by
  ext t
  rw [mem_optima, tight, Set.mem_setOf_eq, price_target]
  constructor
  · rintro ⟨⟨sep, bound⟩, eq⟩
    exact ⟨sep, unique_target regular bound ((lower sep).trans_eq eq), eq⟩
  rintro ⟨sep, he, eq⟩
  exact ⟨⟨sep, (target_ge ..).trans_eq he.symm⟩, eq⟩

/-- For one digit, any split of d between the leaves works provided
both get at least r. The root gets nothing. -/
theorem one_count (hr : r ≤ d/2) :
    (optima 1 d r).encard = ↑(d - 2*r + 1) := by
  let f := fun i : Fin (d - 2*r + 1) => fork 0 (leaf (r+i.val)) (leaf (d-(r+i.val)))
  have inj : Function.Injective f := by
    intro i j he
    exact Fin.ext (Nat.add_left_cancel (leaf.inj (fork.inj he).2.1))
  have bd : budget 1 d r = d := by
    simp [budget, halfUp, max_eq_right hr]
    omega
  have eq : optima 1 d r = f '' Set.univ := by
    ext t
    rw [mem_optima, bd]
    constructor
    · cases t with
      | fork w l s =>
        cases l with
        | leaf a =>
          cases s with
          | leaf b =>
            simp only [feasible, Set.mem_setOf_eq, Separated, near, cost, true_and]
            rintro ⟨⟨sep, bound⟩, eq⟩
            refine ⟨⟨a-r, by omega⟩, trivial, ?_⟩
            simp only [f, fork.injEq, leaf.injEq]
            omega
    rintro ⟨i, _, rfl⟩
    simp only [f, feasible, Set.mem_setOf_eq, Separated, near, cost, true_and]
    omega
  rw [eq, inj.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-- The minimum is over all designs. At height at least two the count
depends on d only through its parity and the comparison of r with d/2. -/
theorem optima_count (n d r : ℕ) :
    (optima n d r).encard =
      ↑(if n = 1 ∧ r ≤ d/2 then d - 2*r + 1
        else if d % 2 = 0 then 1
        else if r ≤ d/2 then (oddCounts n).1 else (oddCounts n).2) := by
  split
  · next h => obtain ⟨rfl, hr⟩ := h; exact one_count hr
  next h =>
    rw [regular_optima h, tight_count]
    cases n with
    | zero => simp [ways, oddCounts]
    | succ n =>
      simp [ways, target, show ¬max r (d/2) < d/2 by omega]

end Max.PrefixDesign
