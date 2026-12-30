import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log

/-! # Counting a finite refinement by the ranks of its children

At a node, list the children by decreasing rank. The first child is free.
The cost of the child in position i, counting from one, is a nondecreasing
function of i. The parent rank is the maximum of the child rank plus the
position cost of that child.

The definition uses the last position occupied by each tied class. This
gives exactly the same maximum for any order within a tie. Empty levels,
dead ends, and branches with no split are allowed. Only nodes at the chosen
terminal depth count toward the bound.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.Tree

open Finset

set_option autoImplicit false

variable {α : Type*} {j d r : ℕ} {x : α}

/-- Possible children of a node at a given level. -/
abbrev Children (α : Type*) := ℕ → α → Finset α

/-- The number of children of rank at least t. -/
def above (s : Finset α) (f : α → ℕ) (t : ℕ) := (s.filter fun y => t ≤ f y).card

/-- Greatest rank plus position cost within a set of children. -/
def score (fee : ℕ → ℕ) (s : Finset α) (f : α → ℕ) :=
  s.sup fun y => f y + fee (above s f (f y))

/-- Rank with d steps left, starting at level j. -/
def rank (fee : ℕ → ℕ) (C : Children α) : ℕ → ℕ → α → ℕ
  | 0, _, _ => 0
  | d+1, j, x => score fee (C j x) (rank fee C d (j+1))

/-- Number of paths to depth d, counting a repeated endpoint once per path. -/
def paths (C : Children α) : ℕ → ℕ → α → ℕ
  | 0, _, _ => 1
  | d+1, j, x => ∑ y ∈ C j x, paths C d (j+1) y

variable {s : Finset α} {f : α → ℕ} {fee : ℕ → ℕ} {C : Children α}

theorem entry (hx : x ∈ s) : f x + fee (above s f (f x)) ≤ score fee s f :=
  le_sup (f := fun y => f y + fee (above s f (f y))) hx

theorem child (hx : x ∈ s) : f x ≤ score fee s f :=
  Nat.le_add_right _ _ |>.trans (entry hx)

/-- Every set of k children of rank at least t forces the corresponding cost. -/
theorem charge (mono : Monotone fee) {t k : ℕ} (hk : 0 < k) (many : k ≤ above s f t) :
    t + fee k ≤ score fee s f := by
  unfold above at many
  obtain ⟨y,hy,low⟩ := exists_min_image (s.filter fun z => t ≤ f z) f
    (card_pos.mp (hk.trans_le many))
  have inc : (s.filter fun z => t ≤ f z) ⊆ s.filter fun z => f y ≤ f z :=
    fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,low z hz⟩
  exact (Nat.add_le_add (mem_filter.mp hy).2
    (mono (many.trans (card_le_card inc)))).trans (entry (mem_filter.mp hy).1)

/-- The sorted-child recurrence expressed without a choice of order. -/
theorem score_le_iff (mono : Monotone fee) :
    score fee s f ≤ r ↔ ∀ t k : ℕ, 0 < k → k ≤ above s f t → t + fee k ≤ r := by
  refine ⟨fun h _ _ hk many => (charge mono hk many).trans h,
    fun h => Finset.sup_le_iff.mpr fun y hy => ?_⟩
  exact h (f y) _ (card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,le_rfl⟩⟩) le_rfl

/-- Single-child chains have zero extra cost at every depth. -/
theorem unary (free : fee 1 = 0) {y : α} (one : C j x = {y}) :
    rank fee C (d+1) j x = rank fee C d (j+1) y := by
  classical
  simp [rank,score,above,one,free,filter_singleton]

/-- Every node of the next level is reached from some node of this level. -/
def Covers (A : ℕ → Finset α) (C : Children α) : Prop :=
  ∀ j, ∀ y ∈ A (j+1), ∃ x ∈ A j, y ∈ C j x

private theorem push {A : ℕ → Finset α} (h : Covers A C) (j : ℕ) (w : α → ℕ) :
    ∑ y ∈ A (j+1), w y ≤ ∑ x ∈ A j, ∑ y ∈ C j x, w y := by
  classical
  calc
    _ ≤ ∑ y ∈ A (j+1), ∑ x ∈ A j, if y ∈ C j x then w y else 0 := by
      apply sum_le_sum
      intro y hy
      obtain ⟨x,hx,mem⟩ := h j y hy
      exact (if_pos mem).symm.le.trans (single_le_sum (f := fun z =>
        if y ∈ C j z then w y else 0) (fun _ _ => Nat.zero_le _) hx)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro x _
      rw [← sum_filter]
      exact sum_le_sum_of_subset (fun _ hy => (mem_filter.mp hy).2)

/-- Coverage suffices. No separation or unique parent is needed for this upper bound. -/
theorem last {A : ℕ → Finset α} (h : Covers A C) (j d : ℕ) :
    (A (j+d)).card ≤ ∑ x ∈ A j, paths C d j x := by
  induction d generalizing j with
  | zero => simp [paths]
  | succ d ih =>
    rw [show j+(d+1) = j+1+d by omega]
    exact (ih (j+1)).trans (push h j (paths C d (j+1)))

end Max.Hypotheses.PolyMax.Scratch.Resolution.Tree
