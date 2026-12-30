import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldResponse

/-! # From three small rows to alignment with the critical axis

A unit direction invisible to the adjusted force derivative is
nearly parallel to the field kernel if the radial angle and
transverse response have a common lower bound.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldForce

open Electrostatics Challenge Folds FoldSection FoldScale FoldControl FoldResponse

set_option autoImplicit false
noncomputable section

open EventModel EventPhysical Resolution.SplitScale
open scoped RealInnerProductSpace

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x v u : Space} {δ ε : ℝ}

def Cross (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (x v : Space) (δ : ℝ) :=
  ∀ w, ⟪v,w⟫ = 0 → δ * massAt p q i x * ‖w‖ ≤
    gap p x * dist x (p i) * ‖jacobian p (adjusted p q i x) x w‖

theorem box {x : Space} {R : ℝ} (h : ∀ a, |x a| ≤ R) : ‖x‖ ≤ 3*R := by
  have pos := (abs_nonneg _).trans (h 0)
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  simp only [Fin.sum_univ_three,Real.norm_eq_abs]
  nlinarith only [sq_nonneg R,pow_le_pow_left₀ (abs_nonneg _) (h 0) 2,
    pow_le_pow_left₀ (abs_nonneg _) (h 1) 2,pow_le_pow_left₀ (abs_nonneg _) (h 2) 2]

theorem close (crit : Critical (height p q i x) x v) (live : q i ≠ 0)
    (pos : 0 < δ) (small : δ ≤ 1) (angle : δ ≤ |⟪v,direction p i x⟫|)
    (strong : Cross p q i x v δ)
    (low : ∀ j, |fderiv ℝ (value p q i x j) 0 u| ≤ ε * first p q i x) :
    δ^2 * ‖u - ⟪v,u⟫ • v‖ ≤ 6*ε := by
  let J := jacobian p (adjusted p q i x) x
  let D := dist x (p i)
  let w := u - ⟪v,u⟫ • v
  let X := r2 x (p i) • J (gap p x • u)
  let a := fderiv ℝ (Polar.increment p q i) x (gap p x • u)
  have off : ∀ j, x ≠ p j := by simpa only [FoldSection.shifted] using crit.root.1
  have d : 0 < D := dist_pos.mpr (off i)
  have g := gap_pos off
  have m : 0 < massAt p q i x := EventModel.positive p q i x off live
  have ker : J v = 0 := by simpa only [J,FoldSection.shifted] using crit.ker
  have un : ‖v‖ = 1 := by nlinarith [crit.unit,norm_nonneg v]
  have orth : ⟪v,w⟫ = 0 := by
    rw [show w = u - ⟪v,u⟫ • v from rfl,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,crit.unit,mul_one,sub_self]
  have same : J w = J u := by
    unfold w
    rw [map_sub,map_smul,ker,smul_zero,sub_zero]
  refine FoldAngle.transverse (M := first p q i x) (a := a) (X := X)
    pos small (mul_pos d m) un (unit (off i)) angle ?_ ?_ ?_
  · have sy (y) : ⟪v,J y⟫ = ⟪J v,y⟫ :=
      (jacobian_symm (p,adjusted p q i x) x off v y).symm
    unfold X
    rw [real_inner_smul_right,sy,ker,inner_zero_left,mul_zero]
  · have le := mul_le_mul_of_nonneg_left (strong w orth) d.le
    change D * _ ≤ D * (_ * ‖J w‖) at le
    rw [same] at le
    unfold X first r2
    rw [map_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _),abs_of_pos g]
    unfold D at le
    linarith only [le]
  rw [mul_assoc]
  apply box
  intro j
  have h := low j
  rw [row crit,(derivative crit).2] at h
  change |(r2 x (p i) • J (gap p x • u) + a • (r2 x (p i) • Polar.ray p i x)) j| ≤ _
  rw [smul_comm,← smul_add,PiLp.smul_apply,smul_eq_mul]
  exact h

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldForce
