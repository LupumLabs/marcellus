import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentScalar

/-! # Applying the three-envelope estimate to the physical kernel

The actual critical Jacobian annihilates a unit vector e. Both
interior approximants use that same e. Signed net strength and
vector first moment are summed before the null test, so no
agreement among the contributing directions is required.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentComparison

open RayEquatorMixed RayMomentActual RayMomentModes RayMomentScalar RayMomentBase
open RayMomentInner RaySplit RaySignedPlan RaySignedCloud RayNormal
open Resolution.BranchCuspImplicit Resolution.BranchCuspTensor
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n l : ℕ} {p : Fin n → Space} {x e c : Space} {s : Finset (Fin n)}
  {q : Fin n → ℝ} {a : Plan n l} {C ε : ℝ}

theorem components (b : Constants C) (h : Quiet p x c s ε)
    (ax : Axis p (add q a) x e) :
    Data (load q s / dist x c^3) (carry p a s / dist x c^4)
      (exterior p q a c s) C ε (dist x c * RayFoldSignal.cubic p (add q a) x e) := by
  let r := dist x c
  let z := x-c
  let u := RayDipoleInside.net q s
  let v := vector p a s
  let m := u • L z
  let d := B z v
  let g := u • B z
  let f := D z v
  let j := J p (add q a) x
  let k := H p (add q a) x
  have cp := zero_le_one.trans b.first.one
  have rp : 0 < r := h.1.pos
  have off := sub_ne_zero.mpr (dist_pos.mp h.1.pos)
  have lo : C * (|u|/r^3) ≤ C * (load q s/r^3) :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (RayMomentError.signed q s) (by positivity)) cp
  have m₀ : ‖m‖ ≤ C * (load q s/r^3) := by
    have le := RayMomentError.mono (k := 0) b.first h.1.pos u
    rw [pow_zero,one_mul] at le
    exact le.trans lo
  have m₁ : r * ‖g‖ ≤ C * (load q s/r^3) := by
    have le := RayMomentError.mono (k := 1) b.second h.1.pos u
    rw [pow_one] at le
    exact le.trans lo
  have d₀ : ‖d‖ ≤ C * (carry p a s/r^4) := by
    simpa only [pow_zero,one_mul] using
      (RayMomentError.dipole (k := 0) b.first h.1.pos a p s)
  have d₁ : r * ‖f‖ ≤ C * (carry p a s/r^4) := by
    simpa only [pow_one] using
      (RayMomentError.dipole (k := 1) b.second h.1.pos a p s)
  obtain ⟨i₁,i₂⟩ := RayMomentModes.null (A := j) (M := m) (N := d) ax.1 ax.2
  refine ⟨⟨r*|⟪e,g e e⟫|,r*|⟪e,f e e⟫|,‖j-m-d‖,r*‖k-g-f‖,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact (mul_le_mul_of_nonneg_left (cubic ax.1 k g f) rp.le).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left (eval ax.1 g) rp.le).trans m₁
  · exact (mul_le_mul_of_nonneg_left (eval ax.1 f) rp.le).trans d₁
  · have t := RayMomentModes.mono b off ax.1 u
    rw [← dist_eq_norm] at t
    exact t.trans (mul_le_mul_of_nonneg_left (i₁.trans (add_le_add le_rfl d₀)) cp)
  · have t := RayEquator.physical off ax.1 v
    rw [← dist_eq_norm] at t
    exact t.trans (mul_le_mul_of_nonneg_left (i₂.trans (add_le_add le_rfl m₀)) (by norm_num))
  · have cost := RayMomentError.bound (k := 0) b.first h (first p (add q a))
    norm_num only [pow_zero,one_mul,mul_one,Nat.reduceAdd,show (2:ℝ)^4 = 16 by norm_num] at cost
    exact cost
  have cost := RayMomentError.bound (k := 1) b.second h (second p (add q a))
  norm_num only [pow_one,Nat.reduceAdd,show (2:ℝ)^5 = 32 by norm_num] at cost
  exact cost

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentComparison
