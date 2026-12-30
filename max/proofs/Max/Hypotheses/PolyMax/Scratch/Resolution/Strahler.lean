import Max.Hypotheses.PolyMax.Scratch.Resolution.Tree
import Mathlib.Data.Nat.Choose.Sum

/-! # Counting paths by the number of nonpreferred choices

Give one child of maximum downstream rank free passage. Every other
child costs one unit. This is the Strahler recurrence with a leaf of
rank zero. When all nodes have at most k children, full-depth paths
of rank at most r are bounded by the first r+1 terms of the binomial
expansion of (1 + (k−1))^d.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.Strahler

open Finset Tree

set_option autoImplicit false

/-- Only the first child in decreasing order of rank is free. -/
def fee (i : ℕ) := if i ≤ 1 then 0 else 1

theorem monotone : Monotone fee := by
  intro a b le
  unfold fee
  split_ifs <;> omega

/-- Number of words of length d with at most r nonpreferred choices. -/
def volume (k d r : ℕ) := ∑ t ∈ range (r+1), d.choose t * (k-1)^t

theorem depth_zero (k r : ℕ) : volume k 0 r = 1 := by
  rw [volume,sum_range_succ']
  simp [Nat.choose_zero_succ]

theorem rank_zero (k d : ℕ) : volume k d 0 = 1 := by simp [volume]

theorem pascal (k d r : ℕ) :
    volume k (d+1) (r+1) = volume k d (r+1) + (k-1) * volume k d r := by
  unfold volume
  rw [sum_range_succ',sum_range_succ' (fun t => d.choose t * (k-1)^t) (r+1),
    add_right_comm,mul_sum,← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [Nat.choose_succ_succ']
    ring
  · simp

variable {α : Type*} {s : Finset α} {f : α → ℕ} {x y : α} {r k j d J : ℕ}
variable {C : Children α} {A : ℕ → Finset α}

/-- A second child of comparable or greater rank forces one unit of cost. -/
theorem second (h : score fee s f ≤ r) (hx : x ∈ s) (hy : y ∈ s) (ne : y ≠ x)
    (le : f y ≤ f x) : f y < r := by
  classical
  have sub : ({y,x} : Finset α) ⊆ s.filter fun z => f y ≤ f z := by
    intro z hz
    rcases mem_insert.mp hz with rfl | h'
    · exact mem_filter.mpr ⟨hy,le_rfl⟩
    rw [mem_singleton.mp h']
    exact mem_filter.mpr ⟨hx,le⟩
  have b : 2 ≤ above s f (f y) := by simpa [ne,above] using card_le_card sub
  exact (charge monotone (by decide : 0 < 2) b).trans h

/-- Every child reached along the way is a node of the next level. -/
def Closed (A : ℕ → Finset α) (C : Children α) : Prop :=
  ∀ j, ∀ x ∈ A j, ∀ y ∈ C j x, y ∈ A (j+1)

/-- Arity bound restricted to occupied nodes before the requested depth. -/
def Arity (A : ℕ → Finset α) (C : Children α) (J k : ℕ) : Prop :=
  ∀ i < J, ∀ x ∈ A i, (C i x).card ≤ k

theorem budget (closed : Closed A C) (cap : Arity A C J k) (within : j+d ≤ J)
    (mem : x ∈ A j) (h : rank fee C d j x ≤ r) : paths C d j x ≤ volume k d r := by
  classical
  induction d generalizing j x r with
  | zero => simp [paths,depth_zero]
  | succ d ih =>
    rw [paths]
    rw [rank] at h
    rcases (C j x).eq_empty_or_nonempty with empty | nonempty
    · rw [empty,sum_empty]
      exact Nat.zero_le _
    obtain ⟨y,hy,hi⟩ := exists_max_image (C j x) (rank fee C d (j+1)) nonempty
    have top := ih (by omega : j+1+d ≤ J) (closed j x mem y hy) ((child hy).trans h)
    have rest (z) (hz : z ∈ (C j x).erase y) : rank fee C d (j+1) z < r :=
      second h hy (mem_erase.mp hz).2 (mem_erase.mp hz).1 (hi _ (mem_erase.mp hz).2)
    rw [← add_sum_erase _ _ hy]
    cases r with
    | zero =>
      have no : (C j x).erase y = ∅ := eq_empty_iff_forall_notMem.mpr
        fun z hz => (Nat.not_lt_zero _) (rest z hz)
      rw [no,sum_empty,add_zero,rank_zero]
      rw [rank_zero] at top
      exact top
    | succ r =>
      rw [pascal]
      refine Nat.add_le_add top ?_
      have num : ((C j x).erase y).card ≤ k-1 := by
        rw [card_erase_of_mem hy]
        exact Nat.sub_le_sub_right (cap j (by omega) x mem) _
      have b := sum_le_card_nsmul ((C j x).erase y) (paths C d (j+1)) (volume k d r)
        fun z hz => ih (by omega) (closed j x mem z (mem_erase.mp hz).2)
          (Nat.le_of_lt_succ (rest z hz))
      rw [nsmul_eq_mul,Nat.cast_id] at b
      exact b.trans (Nat.mul_le_mul_right _ num)

theorem forest (h : Covers A C) (closed : Closed A C) (cap : Arity A C J k)
    (bd : ∀ x ∈ A 0, rank fee C J 0 x ≤ r) :
    (A J).card ≤ (A 0).card * volume k J r := by
  have b := last h 0 J
  rw [Nat.zero_add] at b
  simpa only [nsmul_eq_mul,Nat.cast_id] using b.trans
    (sum_le_card_nsmul _ _ _ fun x hx => budget closed cap (by omega) hx (bd x hx))

end Max.Hypotheses.PolyMax.Scratch.Resolution.Strahler
