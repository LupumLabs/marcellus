import Max.Heat.PrefixDesign
import Mathlib.Data.Set.Card

/-!
# Optimal splits of a prefix design

Fix the nearest leaf distance m as well as the required pair distance d.
The larger child distance has a sharp lower bound independent of height.
Equality there and optimality in both children suffice for optimality.
-/

namespace Max.PrefixDesign

open Design

set_option autoImplicit false

variable {n d m a b w : ℕ}

def halfUp (d : ℕ) := (d+1) / 2

/-- Price at a fixed nearest leaf distance, including the incoming edge.
Below half distance, each remaining level charges the shortfall. -/
def price (n d m : ℕ) := (2^n - 1) * halfUp d + m + n * (d/2 - m)

private theorem price_step (n d m : ℕ) :
    price (n+1) d m = 2 * ((2^n - 1) * halfUp d) + halfUp d + m +
      (n+1) * (d/2 - m) := by
  have pos : 0 < 2^n := Nat.pow_pos (by decide)
  have step : 2^(n+1) - 1 = 2 * (2^n - 1) + 1 := by rw [Nat.pow_succ]; omega
  rw [price, step, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]

private theorem ordered (n : ℕ) (ab : a ≤ b) (cross : d ≤ a + b) (root : m = w + a) :
    price (n+1) d m ≤ w + price n d a + price n d b ∧
    (w + price n d a + price n d b = price (n+1) d m ↔ b = halfUp d + (d/2 - m)) := by
  have he : halfUp d + d/2 = d := by unfold halfUp; omega
  have hb : d/2 - b = 0 := by omega
  have large : halfUp d ≤ b := by unfold halfUp; omega
  have mono := Nat.mul_le_mul_left n (show d/2 - m ≤ d/2 - a by omega)
  rw [price_step, price, price, hb, Nat.mul_zero, Nat.succ_mul n]
  refine ⟨by omega, fun _ => by omega, fun eq => ?_⟩
  have : d/2 - m = d/2 - a := by omega
  rw [this]
  omega

private theorem step (n : ℕ) (cross : d ≤ a + b) (root : m = w + min a b) :
    price (n+1) d m ≤ w + price n d a + price n d b ∧
    (w + price n d a + price n d b = price (n+1) d m ↔ max a b = halfUp d + (d/2 - m)) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h] at root
    rw [max_eq_right h]
    exact ordered n h cross root
  rw [min_eq_right h] at root
  rw [max_eq_left h, Nat.add_right_comm w]
  exact ordered n h (by omega) root

theorem lower {t : Design n} (sep : t.Separated d) : price n d t.near ≤ t.cost := by
  induction t with
  | leaf w => simp [price, near, cost]
  | @fork n w l r ihl ihr =>
    obtain ⟨sl, sr, cross⟩ := sep
    exact (step n cross (w := w) rfl).1.trans
      (Nat.add_le_add (Nat.add_le_add_left (ihl sl) w) (ihr sr))

def tight (n d m : ℕ) : Set (Design n) :=
  {t | t.Separated d ∧ t.near = m ∧ t.cost = price n d m}

theorem tight_fork {l r : Design n} :
    fork w l r ∈ tight (n+1) d m ↔
      l ∈ tight n d l.near ∧ r ∈ tight n d r.near ∧ d ≤ l.near + r.near ∧
      m = w + min l.near r.near ∧ max l.near r.near = halfUp d + (d/2 - m) := by
  simp only [tight, Set.mem_setOf_eq, Separated, near, cost, true_and]
  constructor
  · rintro ⟨⟨sl, sr, cross⟩, root, eq⟩
    have ⟨lo, hit⟩ := step n cross root.symm
    have := lower sl
    have := lower sr
    exact ⟨⟨sl, by omega⟩, ⟨sr, by omega⟩, cross, root.symm, hit.mp (by omega)⟩
  rintro ⟨⟨sl, el⟩, ⟨sr, er⟩, cross, root, hit⟩
  refine ⟨⟨sl, sr, cross⟩, root.symm, ?_⟩
  rw [el, er]
  exact (step n cross root).2.mpr hit

/-- Two shapes suffice. Either the children sum to d and the smaller
distance is as large as possible up to d/2, or both round up. -/
private theorem shapes :
    (d ≤ a+b ∧ m = w + min a b ∧ max a b = halfUp d + (d/2 - m)) ↔
      let i := min m (d/2)
      let j := d - i
      (w = m-i ∧ a = i ∧ b = j) ∨ (w = m-i ∧ a = j ∧ b = i) ∨
        (i < j ∧ j ≤ m ∧ w = m-j ∧ a = j ∧ b = j) := by
  unfold halfUp
  omega

private def branch (n d w a b : ℕ) : Set (Design (n+1)) :=
  (fun p : Design n × Design n => fork w p.1 p.2) '' (tight n d a ×ˢ tight n d b)

private theorem branch_iff {l r : Design n} {v : ℕ} :
    fork v l r ∈ branch n d w a b ↔
      l ∈ tight n d l.near ∧ r ∈ tight n d r.near ∧ v = w ∧ l.near = a ∧ r.near = b := by
  constructor
  · rintro ⟨⟨x,y⟩, ⟨hx, hy⟩, eq⟩
    obtain ⟨rfl, rfl, rfl⟩ := fork.inj eq
    exact ⟨hx.2.1.symm ▸ hx, hy.2.1.symm ▸ hy, rfl, hx.2.1, hy.2.1⟩
  rintro ⟨hl, hr, rfl, rfl, rfl⟩
  exact ⟨(l,r), ⟨hl, hr⟩, rfl⟩

private theorem branch_card :
    (branch n d w a b).encard = (tight n d a).encard * (tight n d b).encard := by
  have inj : Function.Injective (fun p : Design n × Design n => fork w p.1 p.2) :=
    fun _ _ e => Prod.ext (fork.inj e).2.1 (fork.inj e).2.2
  rw [branch, inj.encard_image, Set.encard_prod]

private theorem separate {v x y : ℕ} (diff : a ≠ x ∨ b ≠ y) :
    Disjoint (branch n d w a b) (branch n d v x y) := by
  rw [Set.disjoint_left]
  rintro t ht hu
  cases t with
  | fork _ _ _ =>
    rw [branch_iff] at ht hu
    exact diff.elim (fun h => h (ht.2.2.2.1.symm.trans hu.2.2.2.1))
      (fun h => h (ht.2.2.2.2.symm.trans hu.2.2.2.2))

/-- Each distinct ordered pair of child distances gives a disjoint product.
The incoming weight is forced by the smaller distance. -/
theorem tight_step {i j : ℕ} (hi : i = min m (d/2)) (hj : j = d-i) :
    (tight (n+1) d m).encard =
      if i = j then (tight n d i).encard * (tight n d i).encard
      else 2 * (tight n d i).encard * (tight n d j).encard +
        if j ≤ m then (tight n d j).encard * (tight n d j).encard else 0 := by
  have split : tight (n+1) d m =
      (branch n d (m-i) i j ∪ branch n d (m-i) j i) ∪
        (if i < j ∧ j ≤ m then branch n d (m-j) j j else ∅) := by
    ext t
    cases t with
    | fork w l r =>
      rw [tight_fork, shapes]
      simp only [← hi, ← hj, Set.mem_union, branch_iff]
      split <;> simp only [branch_iff, Set.notMem_empty] <;> tauto
  rw [split]
  by_cases eq : i = j
  · rw [← eq]
    simp [branch_card]
  rw [if_neg eq, Set.encard_union_eq (Set.disjoint_union_left.mpr ?_),
    Set.encard_union_eq (separate (.inl eq)), branch_card, branch_card,
    mul_comm (tight n d j).encard, ← two_mul, mul_assoc]
  · simp only [and_iff_right (show i < j by omega)]
    split <;> simp [branch_card]
  split
  · exact ⟨separate (.inl eq), separate (.inr eq)⟩
  simp

end Max.PrefixDesign
