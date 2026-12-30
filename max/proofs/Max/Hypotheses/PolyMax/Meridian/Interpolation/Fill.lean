import Max.Hypotheses.PolyMax.Meridian.Interpolation.Parity

/-! # One simple axial root in each same-sign gap

A circle family of cost equal to the number of changes in a prescribed
sign string uses the entire off-axis allowance. The remaining rows can
be placed independently in the intervening same-sign gaps.
-/

namespace Max.Hypotheses.PolyMax.Meridian.Interpolation.Family

open Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} (F : Family ι) {n : ℕ} {a : Fin (n+1) → ℝ} (s : Fin (n+1) → ℝ)
  {u : Fin n → ℝ}

/-- Gaps without a sign change, for templates with no zero entries. -/
def same : Finset (Fin n) := univ.filter fun i => ¬s i.castSucc * s i.succ < 0

def changes : ℕ := (univ.filter fun i : Fin n => s i.castSucc * s i.succ < 0).card

theorem changes_add_same : changes s + (same s).card = n := by
  rw [changes,same,card_filter_add_card_filter_not,card_univ,Fintype.card_fin]

private theorem gap_index (mono : StrictMono a) {i j : Fin n} {x : ℝ}
    (hi : x ∈ Set.Ioo (a i.castSucc) (a i.succ))
    (hj : x ∈ Set.Ioo (a j.castSucc) (a j.succ)) : i = j := by
  have lt : i.val < j.val+1 := mono.lt_iff_lt.mp (hi.1.trans hj.2)
  have gt : j.val < i.val+1 := mono.lt_iff_lt.mp (hj.1.trans hi.2)
  exact Fin.ext (by omega)

variable (off : ∀ i, 0 < (F.target i).z.im) (mono : StrictMono a)
  (gap : ∀ i, u i ∈ Set.Ioo (a i.castSucc) (a i.succ))

/-- Add a first-order axial target at the selected position of every
same-sign gap. Positions in sign-changing gaps have no effect. -/
def fill : Family (ι ⊕ ↥(same s)) where
  target := Sum.elim F.target (fun j => ⟨(u j.val : ℂ),le_rfl,1,by decide⟩)
  distinct := by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (F.distinct eq)
    · exact ((off i).ne' (congrArg Complex.im eq)).elim
    · exact ((off j).ne' (congrArg Complex.im eq.symm)).elim
    · have e : u i.val = u j.val := congrArg Complex.re eq
      exact congrArg Sum.inr (Subtype.ext (gap_index mono (gap i.val) (e.symm ▸ gap j.val)))
  infinity := F.infinity

theorem fill_inside (j : Fin (n+1)) : a j ∈ (F.fill s off mono gap).domain := by
  rintro (i|i) eq
  · exact (off i).ne' (congrArg Complex.im eq)
  · have e : u i.val = a j := congrArg Complex.re eq
    obtain ⟨lo,hi⟩ := gap i.val
    rw [e] at lo hi
    have lt : i.val.val < j.val := mono.lt_iff_lt.mp lo
    have gt : j.val < i.val.val+1 := mono.lt_iff_lt.mp hi
    omega

variable [Fintype ι]

theorem fill_gapOrder (i : Fin n) :
    (F.fill s off mono gap).gapOrder (a i.castSucc) (a i.succ) =
      if i ∈ same s then 1 else 0 := by
  rw [gapOrder,Fintype.sum_sum_type]
  have hit (j : Fin n) : u j ∈ Set.Ioo (a i.castSucc) (a i.succ) ↔ j = i :=
    ⟨fun h => gap_index mono (gap j) h,fun eq => eq ▸ gap j⟩
  have ne (k) := (off k).ne'
  simp only [fill,Sum.elim_inl,Sum.elim_inr,ne,false_and,if_false,sum_const_zero,zero_add,
    Complex.ofReal_im,Complex.ofReal_re,true_and,hit]
  exact (sum_finset_coe (fun j : Fin n => if j = i then (1 : ℕ) else 0) (same s)).trans
    (by simp)

theorem fill_cost : (F.fill s off mono gap).cost = F.cost + (same s).card := by
  rw [cost,Fintype.sum_sum_type]
  have simple (j : ↥(same s)) : ((F.fill s off mono gap).target (.inr j)).width = 1 := by
    simp [fill,Target.width,Target.copies]
  simp only [simple,sum_const,card_univ,Fintype.card_coe,smul_eq_mul,mul_one]
  change (∑ i, (F.target i).width) + _ + F.infinity = _ + _
  rw [add_right_comm,cost]

/-- Attain the full sign-change allowance on the given sites. Both the
circle targets and the inserted axial positions are arbitrary. -/
theorem solve_filled (nz : ∀ j, s j ≠ 0) (use : F.cost = changes s) :
    ∃ q : Fin (n+1) → ℝ, q 0 = s 0 ∧ (∀ j, 0 < q j * s j) ∧
      (F.fill s off mono gap).Realizes a q ∧
      ∀ p, (F.fill s off mono gap).Prescribed a p → p 0 = s 0 → p = q := by
  have size : n = (F.fill s off mono gap).cost := by
    rw [fill_cost,use,changes_add_same]
  apply (F.fill s off mono gap).solve_signs size mono (F.fill_inside s off mono gap) nz
  intro i
  rw [fill_gapOrder]
  by_cases lt : s i.castSucc * s i.succ < 0
  · rw [if_neg (show i ∉ same s from fun h => (mem_filter.mp h).2 lt),pow_zero,mul_one]
    exact lt
  have pos : 0 < s i.castSucc * s i.succ :=
    lt_of_le_of_ne (not_lt.mp lt) (mul_ne_zero (nz _) (nz _)).symm
  rw [if_pos (show i ∈ same s from mem_filter.mpr ⟨mem_univ _,lt⟩),pow_one,mul_neg_one]
  exact neg_neg_of_pos pos

end
end Max.Hypotheses.PolyMax.Meridian.Interpolation.Family
