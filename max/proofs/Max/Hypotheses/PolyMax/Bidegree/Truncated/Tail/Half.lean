import Max.Hypotheses.PolyMax.Bidegree.Truncated.Cost
import Mathlib.Data.Nat.Choose.Sum

/-! # A reflected half of the binomial expansion -/

namespace Max.Hypotheses.PolyMax.Bidegree.Truncated

open Finset

set_option autoImplicit false

theorem partialSum_le (r h : ℕ) : partialSum r h ≤ 2^r := by
  rw [← Nat.sum_range_choose]
  rcases le_total h r with le|le
  · exact sum_le_sum_of_subset (range_mono (Nat.succ_le_succ le))
  refine (sum_subset (range_mono (Nat.succ_le_succ le)) ?_).symm.le
  intro i _ hi
  rw [mem_range,not_lt] at hi
  exact Nat.choose_eq_zero_of_lt hi

private theorem half (r b : ℕ) (size : 2*b ≤ r+1) :
    2 * (∑ j ∈ range b, r.choose j) ≤ 2^r := by
  let f (j : ℕ) := r-j
  have mirror : (∑ j ∈ (range b).image f, r.choose j) = ∑ j ∈ range b, r.choose j := by
    rw [sum_image]
    · exact sum_congr rfl fun i hi => Nat.choose_symm (by rw [mem_range] at hi; omega)
    intro i hi j hj eq
    simp only [f,mem_coe,mem_range] at hi hj eq
    omega
  have dis : Disjoint (range b) ((range b).image f) := by
    rw [disjoint_left]
    intro i hi h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    simp only [f,mem_range] at hi hj
    omega
  have sub : range b ∪ (range b).image f ⊆ range (r+1) := by
    intro i hi
    rcases mem_union.mp hi with l|u
    · rw [mem_range] at l ⊢
      omega
    obtain ⟨j,_,rfl⟩ := mem_image.mp u
    rw [mem_range]
    dsimp [f]
    omega
  have le := sum_le_sum_of_subset (f := fun j => r.choose j) sub
  rwa [sum_union dis,mirror,← two_mul,Nat.sum_range_choose] at le

/-- The cutoff for r=m−3 is at most fourteen steps past a half. -/
theorem partialSum_half (r : ℕ) :
    2 * partialSum r ((r+27)/2) ≤ 2^r + 28 * r.choose (r/2) := by
  let b := (r+1)/2
  let c := (r+27)/2 + 1 - b
  have small : c ≤ 14 := by dsimp [c,b]; omega
  have top : (∑ i ∈ range c, r.choose (b+i)) ≤ 14 * r.choose (r/2) := by
    calc
      _ ≤ ∑ _i ∈ range c, r.choose (r/2) :=
        sum_le_sum fun _ _ => Nat.choose_le_middle _ _
      _ = c * r.choose (r/2) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ small
  have lower := half r b (by dsimp [b]; omega)
  unfold partialSum
  rw [show (r+27)/2 + 1 = b+c by dsimp [c,b]; omega,sum_range_add]
  omega

end Max.Hypotheses.PolyMax.Bidegree.Truncated
