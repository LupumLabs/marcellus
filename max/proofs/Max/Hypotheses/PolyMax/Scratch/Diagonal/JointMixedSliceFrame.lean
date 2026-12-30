import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSlicePrice
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedThreshold

/-! # The three time minors at a singular equilibrium

In any spectral frame their vector is the kernel direction multiplied
by the signed transfer along the kernel and the square of the transverse
stretch. This test does not use curvature of the fold.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceFrame

open Electrostatics SignSpread FoldSpectral EventModel EventPhysical JointMixedSliceMap
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

theorem update (k : Axis) (D : Space →L[ℝ] Space) (V : Space) :
    (D + (coord k).smulRight V).det = D.det + (sectionMap k D V).det := by
  let A := LinearMap.toMatrix basis basis D.toLinearMap
  have eq : LinearMap.toMatrix basis basis (D + (coord k).smulRight V).toLinearMap =
      A.updateCol k ((fun i => A i k) + (fun i => V i)) := by
    ext i j
    rw [Matrix.updateCol_apply]
    by_cases h : j = k
    · subst j
      simp [A,coord,basis,LinearMap.toMatrix_apply]
    simp [A,coord,basis,LinearMap.toMatrix_apply,h,Ne.symm h]
  have main := congrArg Matrix.det eq
  rw [LinearMap.det_toMatrix,Matrix.det_updateCol_add,Matrix.updateCol_eq_self] at main
  rw [JointMixedSliceMap.determinant,replace]
  change _ = LinearMap.det D.toLinearMap + _
  rw [← LinearMap.det_toMatrix basis]
  exact main

private theorem diagonal (r : ℝ) (a b : Axis → ℝ) (A : Mat)
    (h : ∀ i j, A i j = (if i = j then ![r,0,-r] i else 0) + a i * b j) :
    A.det = -(r^2) * a 1 * b 1 := by
  rw [Matrix.det_fin_three]
  simp [h]
  ring

theorem at_fold {D : Space →L[ℝ] Space} {E : Axes} (f : Frame D E)
    (zero : D.det = 0) (k : Axis) (V : Space) :
    (sectionMap k D V).det = -(‖D‖^2) * ⟪E 1,V⟫ * E 1 k := by
  let B := D + (coord k).smulRight V
  let A := LinearMap.toMatrix E.toBasis E.toBasis B.toLinearMap
  have entry (i j : Axis) : A i j = ⟪E i,D (E j)⟫ + ⟪E i,V⟫ * E j k := by
    simp only [A,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply,E.repr_apply_apply,ContinuousLinearMap.coe_coe]
    change ⟪E i,D (E j) + E j k • V⟫ = _
    rw [inner_add_right,real_inner_smul_right,mul_comm (E j k)]
  have eq : B.det = -(‖D‖^2) * ⟪E 1,V⟫ * E 1 k := by
    have d := diagonal ‖D‖ (fun i => ⟪E i,V⟫) (fun j => E j k) A (by
      intro i j
      rw [entry]
      fin_cases i <;> fin_cases j <;>
        simp [f.top,f.mid,f.bot,real_inner_smul_right,E.inner_eq_ite])
    rw [show A = LinearMap.toMatrix E.toBasis E.toBasis B.toLinearMap from rfl,
      LinearMap.det_toMatrix] at d
    exact d
  unfold B at eq
  rwa [update,zero,zero_add] at eq

theorem coordinate (E : Axes) : ∃ k : Axis, 1/2 ≤ |E 1 k| := by
  by_contra! low
  have bound (k : Axis) : ‖E 1 k‖^2 ≤ (1/2:ℝ)^2 := by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (low k).le 2
  have le := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [← EuclideanSpace.norm_sq_eq,E.norm_eq_one,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at le
  norm_num at le

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceFrame
