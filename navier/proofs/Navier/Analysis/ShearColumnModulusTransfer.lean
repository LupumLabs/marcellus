import Navier.Analysis.ShearColumnModulusChord

/-!
# Quadratic interpolation error without parameter derivatives

First compare the endpoints. Their difference forces the error of
their chord at the intermediate velocity. Both comparisons use only
one-sided work on the full lattice.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Detector

open Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {T s : ℝ} {L R W : ℝ → Sector}

private theorem dissipate {a b c t : ℝ} {x v z : Sector}
    (row : ∀ j : ℤ, v j = -((j : ℝ)^2) • x j +
      advection a b c 0 t x j + z j) :
    ⟪x,v⟫_ℝ ≤ ‖x‖ * ‖z‖ := by
  have work := (advection_sum x a b c 0 t).add (lp.hasSum_inner (𝕜 := ℝ) x z)
  rw [zero_add] at work
  refine (hasSum_mono (lp.hasSum_inner (𝕜 := ℝ) x v) work ?_).trans (real_inner_le_norm _ _)
  intro j
  simp only [row,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  linarith only [sq_nonneg ((j:ℝ)*‖x j‖)]

private theorem norm_bound_nonneg {m : ℝ} {M : Sector →ₗ[ℝ] Sector}
    (bound : ∀ v, ‖M v‖ ≤ m * ‖v‖) : 0 ≤ m := by
  have e := bound (lp.single 2 1 1)
  rw [lp.norm_single (by norm_num), norm_one, mul_one] at e
  exact (norm_nonneg _).trans e

/-- M is the difference of the endpoint multipliers, including
the width of the coordinate interval. A integrates its norm bound. -/
theorem transfer {a b c a₀ b₀ c₀ a₁ b₁ c₁ l r : ℝ} {A : ℝ → ℝ}
    (left : Detector a₀ b₀ c₀ T L) (right : Detector a₁ b₁ c₁ T R)
    (mid : Detector a b c T W) (hl : 0 ≤ l) (hr : 0 ≤ r) (sum : l+r = 1)
    (start : A 0 = 0) (cont : ContinuousOn A (Icc 0 T)) (pos : ∀ t ∈ Icc 0 T, 0 ≤ A t)
    (mult : ∀ t ∈ Ioo 0 T, ∃ (m : ℝ) (M : Sector →ₗ[ℝ] Sector), HasDerivAt A m t ∧
      (∀ v, ‖M v‖ ≤ m * ‖v‖) ∧
      ∀ v : Sector, ∀ j : ℤ,
        advection a₁ b₁ c₁ 0 (T-t) v j = advection a₀ b₀ c₀ 0 (T-t) v j + M v j ∧
        advection a b c 0 (T-t) v j = advection a₀ b₀ c₀ 0 (T-t) v j + r • M v j)
    (hs : s ∈ Icc 0 T) :
    ‖W s - (l • L s + r • R s)‖ ≤ l*r*(A s)^2/2 := by
  have gap (s) (hs : s ∈ Icc 0 T) : ‖R s - L s‖ ≤ A s := by
    refine Small.compare (y := fun t => R t - L t) (right.state.sub left.state)
      cont (by simp [start,left.seed,right.seed]) pos ?_ hs
    intro t ht _
    obtain ⟨v,hv,rv⟩ := right.row t ht
    obtain ⟨u,hu,ru⟩ := left.row t ht
    obtain ⟨m,M,hm,bound,eq⟩ := mult t ht
    have mpos := norm_bound_nonneg bound
    refine ⟨_,_,hv.sub hu,hm,?_⟩
    apply le_trans (dissipate (a := a₀) (b := b₀) (c := c₀) (t := T-t) (z := M (R t)) ?_)
    · exact mul_le_mul_of_nonneg_left ((bound _).trans
        (mul_le_of_le_one_right mpos (right.contract (Ioo_subset_Icc_self ht)))) (norm_nonneg _)
    intro j
    simp only [lp.coeFn_sub, Pi.sub_apply,rv,ru,(eq (R t) j).1]
    simp only [advection,Pi.sub_apply,Complex.real_smul]
    ring
  refine Small.compare (y := fun t => W t - (l • L t + r • R t))
    (g := fun t => l*r*(A t)^2/2)
    (mid.state.sub ((continuousOn_const.smul left.state).add (continuousOn_const.smul right.state)))
    (by fun_prop) ?_ (fun _ _ => by positivity) ?_ hs
  · simp [mid.seed,left.seed,right.seed,← add_smul,sum,start]
  intro t ht _
  obtain ⟨u,hu,ru⟩ := left.row t ht
  obtain ⟨v,hv,rv⟩ := right.row t ht
  obtain ⟨w,hw,rw⟩ := mid.row t ht
  obtain ⟨m,M,hm,bound,eq⟩ := mult t ht
  have mpos := norm_bound_nonneg bound
  refine ⟨_,_,hw.sub ((hu.const_smul l).add (hv.const_smul r)),
    (((hm.fun_pow 2).const_mul (l*r)).div_const 2),?_⟩
  apply le_trans (dissipate (a := a) (b := b) (c := c) (t := T-t)
    (z := (l*r) • M (L t - R t)) ?_)
  · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg hl hr)]
    have h := bound (L t-R t)
    rw [norm_sub_rev] at h
    have g := h.trans (mul_le_mul_of_nonneg_left (gap t (Ioo_subset_Icc_self ht)) mpos)
    rw [map_sub] at g
    norm_num
    linarith only [mul_le_mul_of_nonneg_left g (mul_nonneg hl hr)]
  intro j
  have midrow (x : Sector) : advection a b c 0 (T-t) x j =
      advection a₀ b₀ c₀ 0 (T-t) x j + r • M x j := (eq x j).2
  simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul,
    Pi.smul_apply, ru,rv,rw]
  have add (x y : Sector) (k : ℝ) :
      advection a b c 0 (T-t) (fun i => W t i - (l • x i + k • y i)) j =
      advection a b c 0 (T-t) (W t) j -
        (l • advection a b c 0 (T-t) x j + k • advection a b c 0 (T-t) y j) := by
    simp only [advection,Complex.real_smul]
    ring
  have h := add (L t) (R t) r
  rw [show (↑(W t) - (l • (↑(L t) : ℤ → ℂ) + r • (↑(R t) : ℤ → ℂ))) =
    (fun i => W t i - (l • L t i + r • R t i)) from rfl, h, midrow (L t), midrow (R t),
    (eq (R t) j).1, map_sub]
  simp only [lp.coeFn_sub, Pi.sub_apply,Complex.real_smul]
  rw [show l = 1-r by linarith only [sum]]
  push_cast
  ring

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Detector

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Detector.transfer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Detector.transfer