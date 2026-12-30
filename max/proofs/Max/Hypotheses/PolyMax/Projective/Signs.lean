import Max.Hypotheses.PolyMax.Projective.Mixed
import Max.Hypotheses.PolyMax.Index.Basic
import Max.Hypotheses.PolyMax.SignedBranch

/-! # Signed count contributed by a regular mixed solution -/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Index

private def sign : ℝ →* ℝ where
  toFun := orientation
  map_one' := by norm_num [orientation]
  map_mul' := by
    intro x y
    rcases lt_trichotomy x 0 with hx|hx|hx <;>
      rcases lt_trichotomy y 0 with hy|hy|hy
    · have h := mul_pos_of_neg_of_neg hx hy
      simp [orientation,h,h.not_gt,hx,hx.not_gt,hy,hy.not_gt]
    · simp [hy,orientation]
    · have h := mul_neg_of_neg_of_pos hx hy
      simp [orientation,h,h.not_gt,hx,hx.not_gt,hy,hy.not_gt]
    · simp [hx,orientation]
    · simp [hx,orientation]
    · simp [hx,orientation]
    · have h := mul_neg_of_pos_of_neg hx hy
      simp [orientation,h,h.not_gt,hx,hx.not_gt,hy,hy.not_gt]
    · simp [hy,orientation]
    have h := mul_pos hx hy
    simp [orientation,h,h.not_gt,hx,hx.not_gt,hy,hy.not_gt]

variable {n b : ℕ} {d c : Fin n → ℝ} {r : Fin b → ℝ}
  {y : Fin b → ℂ} {s : Finset (Fin b)}

theorem mixed_regular_iff (pos : ∀ i, 0 ≤ r i) (hn : NoPole d y)
    (root : mixed d c r s y = 0) :
    Function.Bijective (fderiv ℝ (mixed d c r s) y) ↔
      ∀ i, slope d (weights d c r y) y i ≠ 0 := by
  rw [← det_ne_iff_bijective,mixed_det hn root]
  let a := slope d (weights d c r y) y
  have nz (i) (hi : i ∈ s) : (a i).re ≠ 0 ↔ a i ≠ 0 := by
    rw [← Complex.ofReal_ne_zero,show ((a i).re : ℂ) = a i from
      real_slope (mixed_zero.mp root).1 hi _]
  rw [mul_ne_zero_iff,mul_ne_zero_iff,prod_ne_zero_iff,prod_ne_zero_iff]
  constructor
  · rintro ⟨⟨xs,ys⟩,_⟩ i
    by_cases h : i ∈ s
    · exact (nz i h).mp (xs i h)
    intro zero
    exact ys i (mem_compl.mpr h) (by rw [zero]; norm_num)
  intro active
  exact ⟨⟨fun i hi => (nz i hi).mpr (active i),
    fun i _ => pow_ne_zero _ (norm_ne_zero_iff.mpr (active i))⟩,(along_positive pos y).ne'⟩

/-- Only a restriction to the real axis can produce a negative local sign. -/
theorem mixed_orientation (pos : ∀ i, 0 ≤ r i) (hn : NoPole d y)
    (root : mixed d c r s y = 0) (active : ∀ i, slope d (weights d c r y) y i ≠ 0) :
    orientation (fderiv ℝ (mixed d c r s) y).det =
      ∏ i ∈ s, orientation (slope d (weights d c r y) y i).re := by
  let a := slope d (weights d c r y) y
  have positive : 0 < (∏ i ∈ sᶜ, ‖a i‖^2) * (along r y 1).det :=
    mul_pos (prod_pos fun i _ => pow_pos (norm_pos_iff.mpr (active i)) _)
      (along_positive pos y)
  have keep : sign ((∏ i ∈ sᶜ, ‖a i‖^2) * (along r y 1).det) = 1 := by
    simp [sign,orientation,positive,positive.not_gt]
  rw [mixed_det hn root,mul_assoc]
  change sign ((∏ i ∈ s, (a i).re) * _) = ∏ i ∈ s, sign (a i).re
  rw [map_mul,keep,mul_one,map_prod]

end
end Max.Hypotheses.PolyMax.Projective
