import Navier.Semantics.RadauPrefixFunding.Fibre

/-! At fixed moments, a full-work band cuts out at most two shape intervals.
Bounds above the work vertex clip at the vertex. A strict left branch is
applied after taking the preimage and excludes that point. -/

namespace Navier.Semantics.RadauPrefixFunding.Fibre

open Set

set_option autoImplicit false

private theorem work_eq_parabola {h : ℝ} (positive : 0 < h) (l r a b t : ℝ) :
    fullWork h l r a b t = fullWork h l r a b (workVertex h b) -
      workCurvature h * (t - workVertex h b) ^ 2 := by
  have shifted := centered_fullWork positive l r a b (t - workVertex h b)
  have shape : workVertex h b + (t - workVertex h b) = t := by ring
  rw [shape] at shifted
  linarith only [shifted]

theorem work_le_peak {h : ℝ} (positive : 0 < h) (l r a b t : ℝ) :
    fullWork h l r a b t ≤ fullWork h l r a b (workVertex h b) := by
  rw [work_eq_parabola positive]
  exact sub_le_self _ (mul_nonneg (workCurvature_pos positive).le (sq_nonneg _))

private theorem parabola_workBand {κ v M lo hi t : ℝ} (positive : 0 < κ) (lo_le : lo ≤ M) :
    let inner := Real.sqrt (max 0 ((M - hi) / κ))
    let outer := Real.sqrt ((M - lo) / κ)
    (lo ≤ M - κ * (t - v) ^ 2 ∧ M - κ * (t - v) ^ 2 ≤ hi) ↔
      t ∈ Icc (v - outer) (v - inner) ∪ Icc (v + inner) (v + outer) := by
  dsimp only
  set inner := Real.sqrt (max 0 ((M - hi) / κ))
  set outer := Real.sqrt ((M - lo) / κ)
  have inner_nonneg : 0 ≤ inner := Real.sqrt_nonneg _
  have outer_nonneg : 0 ≤ outer := Real.sqrt_nonneg _
  have inner_sq : inner ^ 2 = max 0 ((M - hi) / κ) :=
    Real.sq_sqrt (le_max_left _ _)
  have outer_sq : outer ^ 2 = (M - lo) / κ :=
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr lo_le) positive.le)
  have inner_iff : inner ≤ |t - v| ↔ M - κ * (t - v) ^ 2 ≤ hi := by
    rw [← sq_le_sq₀ inner_nonneg (abs_nonneg _), inner_sq, sq_abs, max_le_iff]
    simp only [sq_nonneg, true_and, div_le_iff₀ positive]
    constructor <;> intro inequality <;> linarith only [inequality]
  have outer_iff : |t - v| ≤ outer ↔ lo ≤ M - κ * (t - v) ^ 2 := by
    rw [← sq_le_sq₀ (abs_nonneg _) outer_nonneg, sq_abs, outer_sq, le_div_iff₀ positive]
    constructor <;> intro inequality <;> linarith only [inequality]
  rw [← inner_iff, ← outer_iff]
  rcases le_total t v with left | right
  · rw [abs_of_nonpos (sub_nonpos.mpr left)]
    constructor
    · rintro ⟨upper, lower⟩
      exact Or.inl ⟨by linarith, by linarith⟩
    · rintro (⟨lower, upper⟩ | ⟨lower, upper⟩)
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr right)]
    constructor
    · rintro ⟨upper, lower⟩
      exact Or.inr ⟨by linarith, by linarith⟩
    · rintro (⟨lower, upper⟩ | ⟨lower, upper⟩)
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩

theorem workBand_preimage {h : ℝ} (positive : 0 < h) (l r a b lo hi t : ℝ)
    (lo_le : lo ≤ fullWork h l r a b (workVertex h b)) :
    let v := workVertex h b
    let M := fullWork h l r a b v
    let inner := Real.sqrt (max 0 ((M - hi) / workCurvature h))
    let outer := Real.sqrt ((M - lo) / workCurvature h)
    (lo ≤ fullWork h l r a b t ∧ fullWork h l r a b t ≤ hi) ↔
      t ∈ Icc (v - outer) (v - inner) ∪ Icc (v + inner) (v + outer) := by
  dsimp only
  rw [work_eq_parabola positive]
  exact parabola_workBand (workCurvature_pos positive) lo_le

/-- A vertex-only work observation cannot authorize the strict left branch. -/
theorem vertex_work_excludes_left {h : ℝ} (positive : 0 < h) (l r a b t : ℝ)
    (left : t < workVertex h b) :
    fullWork h l r a b t < fullWork h l r a b (workVertex h b) := by
  rw [work_eq_parabola positive]
  exact sub_lt_self _ (mul_pos (workCurvature_pos positive)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr left.ne)))

end Navier.Semantics.RadauPrefixFunding.Fibre
