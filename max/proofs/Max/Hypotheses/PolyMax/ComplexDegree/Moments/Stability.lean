import Max.Hypotheses.PolyMax.ComplexDegree.Moments.Characters

/-! # Positive tests on perturbations of the edge signs -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Moments

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

namespace PathTest

open Finset Sheet

variable {n : ℕ} {e : Equiv.Perm (Fin n)} {s v : Finset (Fin n)}

def value (e : Equiv.Perm (Fin n)) (s : Finset (Fin n))
    (b : Finset (Fin n) → ℝ) (u : Signs n) :=
  ∑ w ∈ s.powerset, b w * character e w u

private theorem extract (e : Equiv.Perm (Fin n)) (cut : s ≠ univ)
    (b : Finset (Fin n) → ℝ) (sub : v ⊆ s) :
    ∑ u, value e s b u * character e v u = (Fintype.card (Signs n) : ℝ) * b v := by
  simp only [value,sum_mul,mul_assoc]
  rw [sum_comm,sum_eq_single_of_mem v (mem_powerset.mpr sub)]
  · rw [← mul_sum,orthogonal e cut sub sub,if_pos rfl,mul_comm]
  intro w hw ne
  rw [← mul_sum,orthogonal e cut (mem_powerset.mp hw) sub,if_neg ne,mul_zero]

private theorem mean (e : Equiv.Perm (Fin n)) (cut : s ≠ univ) (b : Finset (Fin n) → ℝ) :
    ∑ u, value e s b u = (Fintype.card (Signs n) : ℝ) * b ∅ := by
  simpa [character] using extract e cut b (empty_subset s)

private theorem lower (s : Finset (Fin n)) (e : Equiv.Perm (Fin n))
    {b : Finset (Fin n) → ℝ} {M : ℝ} (nn : 0 ≤ M)
    (cap : ∀ w ∈ s.powerset, |b w| ≤ M) (u : Signs n)
    {a : Finset (Fin n) → ℝ} (positive : 0 ≤ ∑ w ∈ s.powerset, b w * a w)
    (close : ∑ w ∈ s.powerset, |a w - character e w u| ≤ 1/4) :
    -M / 4 ≤ value e s b u := by
  have le : (∑ w ∈ s.powerset, b w * a w) - value e s b u ≤ M * (1/4) := by
    rw [value,← sum_sub_distrib]
    apply le_trans _ (mul_le_mul_of_nonneg_left close nn)
    rw [mul_sum]
    refine sum_le_sum fun w hw => ?_
    rw [← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (cap w hw) (abs_nonneg _)
  linarith

/-- The coefficients of a multiaffine test stay controlled when the signs are
perturbed. The perturbation may depend on both the signing and the monomial. -/
theorem stable (cut : s ≠ univ) {b : Finset (Fin n) → ℝ}
    {a : Signs n → Finset (Fin n) → ℝ}
    (positive : ∀ u, 0 ≤ ∑ w ∈ s.powerset, b w * a u w)
    (close : ∀ u, ∑ w ∈ s.powerset, |a u w - character e w u| ≤ 1/4)
    (sub : v ⊆ s) : |b v| ≤ 2 * b ∅ := by
  obtain ⟨w,hw,max⟩ := exists_max_image s.powerset (fun w => |b w|)
    ⟨∅,mem_powerset.mpr (empty_subset s)⟩
  apply (max v (mem_powerset.mpr sub)).trans
  have bound (u) : |value e s b u * character e w u| ≤ value e s b u + |b w| / 2 := by
    have low := lower s e (abs_nonneg _) max u (positive u) (close u)
    rw [abs_mul,abs_char,mul_one]
    exact abs_le.mpr ⟨by linarith,le_add_of_nonneg_right (by positivity)⟩
  have le := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u (_ : u ∈ univ) => bound u)
  rw [extract e cut b (mem_powerset.mp hw),abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
    sum_add_distrib,mean e cut b,sum_const,card_univ,nsmul_eq_mul] at le
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (Signs n) : ℝ) by positivity)
  linarith

private theorem average_edge (e : Equiv.Perm (Fin n)) (cut : s ≠ univ)
    (b : Finset (Fin n) → ℝ) (u : Signs n) (i : Fin n) :
    ∃ v, value e s b u + value e s b v = 2 * value e (s.erase i) b u := by
  by_cases hi : i ∈ s
  case neg => exact ⟨u,by rw [erase_eq_of_notMem hi,two_mul]⟩
  obtain ⟨j,hj⟩ := not_forall.mp (mt eq_univ_iff_forall.mpr cut)
  have ne := ne_of_mem_of_not_mem hi hj
  refine ⟨reverseArc e i j u,?_⟩
  unfold value
  rw [← sum_add_distrib,mul_sum]
  have filter : (s.erase i).powerset = s.powerset.filter fun w => i ∉ w := by
    ext w
    simp [subset_iff,mem_erase]
    grind
  rw [filter,sum_filter]
  refine sum_congr rfl fun w hw => ?_
  rw [reverse e ne (show j ∉ w from fun h => hj (mem_powerset.mp hw h))]
  by_cases h : i ∈ w <;> simp [h,two_mul]

/-- Averaging a single edge preserves a uniform lower bound.
At most a factor of two is lost in the pointwise upper bound. -/
theorem erase (cut : s ≠ univ) {b : Finset (Fin n) → ℝ} {δ : ℝ}
    (low : ∀ u, -δ ≤ value e s b u) (i : Fin n) :
    (∀ u, -δ ≤ value e (s.erase i) b u) ∧
    ∀ u, value e s b u ≤ 2 * value e (s.erase i) b u + δ := by
  constructor <;> intro u <;> obtain ⟨w,eq⟩ := average_edge e cut b u i <;>
    linarith only [low u,low w,eq]

end PathTest

end
end Max.Hypotheses.PolyMax.ComplexDegree.Moments
