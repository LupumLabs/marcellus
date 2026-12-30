import Max.Hypotheses.PolyMax.Scratch.Diagonal.InertiaIndex
import Mathlib.Topology.Instances.Real.Lemmas

/-! # A strict-sign test stable under entrywise limits

The test takes both row and column errors and also works without
symmetry. Strictly positive diagonal matrices pass it, so entrywise
convergence to one on a fixed finite sample suffices.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.GramSign

open Finset Filter Topology InertiaIndex
set_option autoImplicit false
noncomputable section

variable {J : Type*} [Fintype J] {A : J → J → ℝ}

def Strong (A : J → J → ℝ) :=
  ∀ i, (∑ j, |A i j|) + (∑ j, |A j i|) < 2*(A i i + |A i i|)

theorem diagonal (pos : ∀ i, 0 < A i i) (off : ∀ i j, i ≠ j → A i j = 0) :
    Strong A := by
  intro i
  have row : ∑ j, |A i j| = |A i i| :=
    sum_eq_single_of_mem i (mem_univ i) fun j _ h => by rw [off i j (Ne.symm h),abs_zero]
  have col : ∑ j, |A j i| = |A i i| :=
    sum_eq_single_of_mem i (mem_univ i) fun j _ h => by rw [off j i h,abs_zero]
  rw [row,col]
  linarith [pos i]

theorem stable {α : Type*} {L : Filter α} {M : α → J → J → ℝ}
    (strict : Strong A) (lim : ∀ i j, Tendsto (fun t => M t i j) L (𝓝 (A i j))) :
    ∀ᶠ t in L, Strong (M t) := by
  apply eventually_all.mpr
  intro i
  have row := tendsto_finsetSum univ (fun j _ => (lim i j).abs)
  have col := tendsto_finsetSum univ (fun j _ => (lim j i).abs)
  have right := ((lim i i).add (lim i i).abs).const_mul 2
  exact (row.add col).eventually_lt right (strict i)

private theorem entry (u v a : ℝ) :
    0 ≤ 2*(u*v*a) + u^2*|a| + v^2*|a| := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
    nlinarith only [mul_nonneg (sq_nonneg (u+v)) h]
  rw [abs_of_nonpos h]
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (u-v)) h]

theorem strict (h : Strong A) (v : J → ℝ) (nz : v ≠ 0) : 0 < form A v := by
  classical
  have low :
      (∑ i, v i^2 * (2*(A i i + |A i i|))) ≤
        2*form A v + ∑ i, v i^2 * ((∑ j, |A i j|) + (∑ j, |A j i|)) := by
    simp only [form,mul_add,mul_sum]
    rw [sum_add_distrib (f := fun i => ∑ j, v i ^ 2 * |A i j|)]
    rw [sum_comm (f := fun i j => v i ^ 2 * |A j i|)]
    simp only [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have e : v i^2 * (2*(A i i + |A i i|)) =
        ∑ j, if j = i then v i^2 * (2*(A i i + |A i i|)) else 0 := by simp
    rw [← mul_add,← mul_add,e]
    refine sum_le_sum fun j _ => ?_
    split
    · next eq => subst j; exact le_of_eq (by ring)
    exact (entry (v i) (v j) (A i j)).trans_eq (by ring)
  obtain ⟨l,hl⟩ : ∃ l, v l ≠ 0 := by
    by_contra! vanish
    exact nz (funext vanish)
  have lt := sum_lt_sum (s := univ)
    (fun i _ => mul_le_mul_of_nonneg_left (h i).le (sq_nonneg (v i)))
    ⟨l,mem_univ _,mul_lt_mul_of_pos_left (h l) (sq_pos_of_ne_zero hl)⟩
  linarith only [low,lt]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.GramSign
