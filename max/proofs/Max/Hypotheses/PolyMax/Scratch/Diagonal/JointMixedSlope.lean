import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDirection
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Orientation of the field in a shifted inverse chart

The scalar height of a regular point on the target line has derivative
equal to the determinant of the physical field divided by the determinant
of the shifted chart. The calculation applies on either side of a singularity.
The rank-one determinant computation follows Discriminant.Pole.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSlope

open Electrostatics Level RayChart RayEnd RayCapacity RayTransverse RayDirection
open Set Filter Topology Metric
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c x : Space}
  {e : OpenPartialHomeomorph Space Space} {L : Space →L[ℝ] ℝ}

def matrix (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (L : Space →L[ℝ] ℝ) (y : Space) :=
  fderiv ℝ (field p q) y + L.smulRight c

def axis (e : OpenPartialHomeomorph Space Space) (x c : Space) (t : ℝ) := e x + t • c

def height (e : OpenPartialHomeomorph Space Space) (x c : Space) (L : Space →L[ℝ] ℝ)
    (t : ℝ) := t - L (e.symm (axis e x c t)) + L x

theorem center (hx : x ∈ e.source) : height e x c L 0 = 0 := by
  simp [height,axis,e.left_inv hx]

private theorem one (u : Space) (f : Space →L[ℝ] ℝ) :
    (ContinuousLinearMap.id ℝ Space + f.smulRight u).det = 1 + f u := by
  let b := PiLp.basisFun 2 ℝ (Fin 3)
  let A := ContinuousLinearMap.id ℝ Space + f.smulRight u
  have eq : LinearMap.toMatrix b b A.toLinearMap =
      1 + Matrix.replicateCol Unit (fun i => b.repr u i) *
        Matrix.replicateRow Unit (fun j => f (b j)) := by
    ext i j
    simp [LinearMap.toMatrix_apply,A,Matrix.one_apply,Matrix.mul_apply,
      Finsupp.single_apply,mul_comm,eq_comm]
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix b,eq,Matrix.det_one_add_replicateCol_mul_replicateRow,
    dotProduct]
  congr 1
  calc
    ∑ j, f (b j) * b.repr u j = f (∑ j, b.repr u j • b j) := by
      rw [map_sum]
      simp [mul_comm]
    _ = f u := by rw [b.sum_repr]

theorem update (D : Space ≃L[ℝ] Space) (A : Space →L[ℝ] Space)
    (eq : (D : Space →L[ℝ] Space) = A + L.smulRight c) :
    A.det = (D : Space →L[ℝ] Space).det * (1 - L (D.symm c)) := by
  let B := ContinuousLinearMap.id ℝ Space + (-L).smulRight (D.symm c)
  have factor : A = (D : Space →L[ℝ] Space).comp B := by
    apply ContinuousLinearMap.ext
    intro y
    change A y = D (y + (-L y) • D.symm c)
    rw [map_add,map_smul,D.apply_symm_apply]
    have act : D y = A y + L y • c := DFunLike.congr_fun eq y
    rw [act,neg_smul,add_neg_cancel_right]
  rw [factor,show ((D : Space →L[ℝ] Space).comp B).det =
    (D : Space →L[ℝ] Space).det * B.det from LinearMap.det_comp _ _]
  simp [B,one,sub_eq_add_neg]

theorem derivative (form : ∀ y, e y = shift p q c L y) (t : ℝ)
    (inside : axis e x c t ∈ e.target) (off : ∀ i, e.symm (axis e x c t) ≠ p i)
    (live : (matrix p q c L (e.symm (axis e x c t))).det ≠ 0) :
    let y := e.symm (axis e x c t)
    HasDerivAt (height e x c L)
      ((fderiv ℝ (field p q) y).det / (matrix p q c L y).det) t := by
  let y := e.symm (axis e x c t)
  let u := ContinuousLinearMap.isUnit_iff_bijective.mpr ((det_ne_iff_bijective _).mp live)
  let D := ContinuousLinearEquiv.ofUnit u.unit
  have eq : (D : Space →L[ℝ] Space) = matrix p q c L y := u.unit_spec
  have diff : HasFDerivAt e (D : Space →L[ℝ] Space) y := by
    rw [eq,matrix,fderiv_field off]
    exact ((hasStrictFDerivAt_field off).add
      (L.hasStrictFDerivAt.smul_const c)).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall form)
  have ax : HasDerivAt (axis e x c) c t := by
    simpa only [axis,one_smul] using! ((hasDerivAt_id' t).smul_const c).const_add (e x)
  have inv := (e.hasFDerivAt_symm inside diff).comp_hasDerivAt t ax
  have step := ((hasDerivAt_id' t).sub
    (L.hasFDerivAt.comp_hasDerivAt t inv)).add_const (L x)
  have iden : (fderiv ℝ (field p q) y).det =
      (matrix p q c L y).det * (1 - L (D.symm c)) :=
    (update D _ (c := c) (L := L) eq).trans (by rw [eq])
  dsimp only
  rw [iden,mul_div_cancel_left₀ _ live]
  exact step

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSlope
