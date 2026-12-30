import Max.Hypotheses.PolyMax.ComplexRoots.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Compressing a linear combination without a conditioning assumption -/

namespace Max.Hypotheses.PolyMax.Annulus.WeakCore

open Filter Topology ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Nonempty ι]

private theorem pivot (g : ι → ℂ) :
    ∃ i, ∃ r : ι → ℂ, (∀ j, ‖r j‖ ≤ 1) ∧ ∀ j, g j = r j * g i := by
  obtain ⟨i,_,maximal⟩ := exists_max_image univ (fun j => ‖g j‖) univ_nonempty
  have bound (j) := maximal j (mem_univ j)
  by_cases hi : g i = 0
  · refine ⟨i,fun _ => 0,fun _ => by simp,fun j => ?_⟩
    simpa [hi] using bound j
  refine ⟨i,fun j => g j / g i,fun j => ?_,fun j => (div_mul_cancel₀ _ hi).symm⟩
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hi),one_mul]
  exact bound _

omit [Nonempty ι] in
private theorem cost (a b r : ι → ℂ) (i : ι) (hr : ∀ j, ‖r j‖ ≤ 1) :
    (∑ j, ‖b j + if j = i then ∑ k, (a k - b k) * r k else 0‖) ≤
      (∑ j, ‖a j‖) + 2 * ∑ j, ‖b j‖ := by
  let c := ∑ k, (a k - b k) * r k
  have step : ‖c‖ ≤ (∑ j, ‖a j‖) + ∑ j, ‖b j‖ := by
    rw [← sum_add_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hr j)).trans (norm_sub_le _ _)
  have triangle (j) : ‖b j + if j = i then c else 0‖ ≤
      ‖b j‖ + if j = i then ‖c‖ else 0 := by
    simpa only [apply_ite norm,norm_zero] using norm_add_le (b j) (if j = i then c else 0)
  refine (sum_le_sum (s := univ) fun j _ => triangle j).trans ?_
  rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ i)]
  linarith only [step]

/-- In r coordinates one needs at most r columns. Eliminate with a maximal
pivot at each step, choosing the labels before the coefficients. -/
theorem pivots (s : Finset κ) (v : ι → κ → ℂ) :
    ∃ K : Finset ι, K.card ≤ s.card ∧ ∀ a : ι → ℂ, ∃ b : ι → ℂ,
      (∀ j, j ∉ K → b j = 0) ∧
      (∀ k ∈ s, ∑ j, b j * v j k = ∑ j, a j * v j k) ∧
      (∑ j, ‖b j‖) ≤ 3^s.card * ∑ j, ‖a j‖ := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty =>
    refine ⟨∅,by simp,fun a => ⟨fun _ => 0,by simp,by simp,?_⟩⟩
    simp only [norm_zero,sum_const_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun i _ => norm_nonneg _)
  | @insert k s hk ih =>
    obtain ⟨i,r,hr,hit⟩ := pivot fun j => v j k
    let w := fun j l => v j l - r j * v i l
    obtain ⟨K,small,reduce⟩ := ih w
    rw [card_insert_of_notMem hk]
    refine ⟨insert i K,(card_insert_le ..).trans (Nat.add_le_add_right small _),fun a => ?_⟩
    obtain ⟨b,supp,same,cheap⟩ := reduce a
    let c := ∑ j, (a j - b j) * r j
    let d := fun j => b j + if j = i then c else 0
    refine ⟨d,?_,?_,?_⟩
    · intro j hj
      simp only [mem_insert,not_or] at hj
      simp [d,hj.1,supp _ hj.2]
    · intro l hl
      have eq : ∑ j, b j * w j l = ∑ j, a j * w j l := by
        rcases mem_insert.mp hl with rfl|hl
        · simp [w,fun j => sub_eq_zero.mpr (hit j)]
        exact same l hl
      simp only [w,mul_sub,← mul_assoc,sum_sub_distrib,← sum_mul] at eq
      simp only [d,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
      unfold c
      simp only [sub_mul,sum_sub_distrib]
      linear_combination eq
    · refine (cost a b r i hr).trans ?_
      rw [pow_succ]
      have add := le_mul_of_one_le_left (sum_nonneg (s := univ) fun j _ => norm_nonneg (a j))
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := s.card))
      linarith only [add,cheap]

theorem sparse (s : Finset κ) (v : ι → κ → ℂ) (a : ι → ℂ) :
    ∃ b : ι → ℂ, (univ.filter fun i => b i ≠ 0).card ≤ s.card ∧
      (∀ k ∈ s, ∑ j, b j * v j k = ∑ j, a j * v j k) ∧
      (∑ j, ‖b j‖) ≤ 3^s.card * ∑ j, ‖a j‖ := by
  obtain ⟨K,bound,reduce⟩ := pivots s v
  obtain ⟨b,supp,same,cost⟩ := reduce a
  refine ⟨b,le_trans (card_le_card ?_) bound,same,cost⟩
  exact fun i hi => by_contra fun h => (mem_filter.mp hi).2 (supp i h)

end
end Max.Hypotheses.PolyMax.Annulus.WeakCore
