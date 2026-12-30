import Max.Hypotheses.PolyMax.Scratch.Resolution.Tree
import Mathlib.Data.Nat.Choose.Sum

/-! # A weighted branching bound with unrestricted fanout

Charge the child in one-based position i a fee of ⌈log_B i⌉. The first
child is free and ties are counted at their final position. If the parent
has rank r, at most B^(r−t) children have rank at least t. Summing over
the rank classes gives the bound (1+dB)^r at depth d. In particular,
choosing B = d+2 gives (d+1)^(2r) without any uniform bound on the number
of children.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.Rank

open Finset Tree

set_option autoImplicit false

variable {α : Type*} {s : Finset α} {f : α → ℕ} {B r t j d : ℕ}
variable {C : Children α} {x : α}

/-- A high-rank child uses more of the available budget for its descendants. -/
theorem population (base : 1 < B) (h : score (Nat.clog B) s f ≤ r) :
    above s f t ≤ B^(r-t) := by
  rcases Nat.eq_zero_or_pos (above s f t) with hz | hp
  · exact hz.le.trans (Nat.zero_le _)
  have b := (charge (s := s) (f := f) (t := t) (Nat.clog_monotone B) hp le_rfl).trans h
  exact (Nat.clog_le_iff_le_pow base).mp (by omega)

/-- The binomial expansion absorbs all the child populations at once. -/
theorem powers (base : 1 < B) (h : score (Nat.clog B) s f ≤ r) (X : ℕ) :
    ∑ y ∈ s, X ^ f y ≤ (X+B)^r := by
  have mem : ∀ i ∈ s, f i ∈ range (r+1) :=
    fun _ hi => mem_range.mpr (Nat.lt_succ_of_le ((child hi).trans h))
  rw [← sum_fiberwise_of_maps_to mem,add_pow]
  apply sum_le_sum
  intro i hi
  have sub : (s.filter fun y => f y = i) ⊆ s.filter fun y => i ≤ f y :=
    fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.ge⟩
  calc
    _ ≤ (s.filter fun y => f y = i).card • X^i :=
      sum_le_card_nsmul _ _ _ fun _ hy => by rw [(mem_filter.mp hy).2]
    _ ≤ X^i * B^(r-i) := by
      rw [nsmul_eq_mul,Nat.cast_id,mul_comm]
      exact Nat.mul_le_mul_left _ ((card_le_card sub).trans (population base h))
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hi)))

/-- The number of full-depth paths in a tree of bounded weighted rank. -/
theorem budget (base : 1 < B) (h : rank (Nat.clog B) C d j x ≤ r) :
    paths C d j x ≤ (1+d*B)^r := by
  induction d generalizing j x r with
  | zero => simp [paths]
  | succ d ih =>
    rw [rank] at h
    rw [paths,Nat.succ_mul,← Nat.add_assoc]
    exact (sum_le_sum fun y _ => ih (x := y) (j := j+1) le_rfl).trans (powers base h _)

/-- Specialization to B = d+2 for an entire forest. -/
theorem forest {A : ℕ → Finset α} (h : Covers A C) (d : ℕ)
    (bd : ∀ x ∈ A 0, rank (Nat.clog (d+2)) C d 0 x ≤ r) :
    (A d).card ≤ (A 0).card * ((d+1)^2)^r := by
  have b := last h 0 d
  rw [Nat.zero_add] at b
  rw [show (d+1)^2 = 1+d*(d+2) by ring]
  simpa only [nsmul_eq_mul,Nat.cast_id] using
    b.trans (sum_le_card_nsmul _ _ _ fun x hx => budget (by omega) (bd x hx))

end Max.Hypotheses.PolyMax.Scratch.Resolution.Rank
