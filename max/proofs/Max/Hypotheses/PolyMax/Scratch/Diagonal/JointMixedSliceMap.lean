import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRegularTest
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedImpulse
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRegions

/-! # A three-dimensional section across a turning transfer

Fix the k-th spatial coordinate. Replace that variable by a scaled
increment in transfer time. The determinant of the section is one
of the other three maximal minors of the moving field.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceMap

open Electrostatics Conditioned SignSpread EventModel EventPhysical
open JointWeakDeleteSpine JointMixedLinear

set_option autoImplicit false
noncomputable section

abbrev Point := ℝ × Space
abbrev View := Point × ℝ

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x : Space}
  {u : Space} {v : View}

def coord (k : Axis) : Space →L[ℝ] ℝ := EuclideanSpace.proj k

def plane (k : Axis) : Space →L[ℝ] Space :=
  ContinuousLinearMap.id ℝ Space - (coord k).smulRight (EuclideanSpace.single k (1:ℝ))

theorem apply_coord (k : Axis) (u : Space) : coord k u = u k := rfl

theorem coord_le (k : Axis) (u : Space) : |u k| ≤ ‖u‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le ..

theorem plane_le (k : Axis) (u : Space) : ‖plane k u‖ ≤ 2 * ‖u‖ := by
  change ‖u - u k • EuclideanSpace.single k (1:ℝ)‖ ≤ _
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,show ‖EuclideanSpace.single k (1:ℝ)‖ = ‖(1:ℝ)‖ by simp,norm_one,mul_one,Real.norm_eq_abs,two_mul]
  exact add_le_add le_rfl (coord_le ..)

def atPoint (k : Axis) (v : View) (u : Space) : Point :=
  (v.1.1 + v.2 * u k, v.1.2 + plane k u)

def model (p : Fin n → Space) (q Q : Fin n → ℝ) (k : Axis) (v : View) (u : Space) :=
  field p (load q Q (atPoint k v u).1) (atPoint k v u).2

def sectionMap (k : Axis) (D : Space →L[ℝ] Space) (V : Space) : Space →L[ℝ] Space :=
  D.comp (plane k) + (coord k).smulRight V

def replace (k : Axis) (A : Mat) (V : Space) := A.updateCol k (fun i => V i)

theorem determinant (k : Axis) (D : Space →L[ℝ] Space) (V : Space) :
    (sectionMap k D V).det =
      (replace k (LinearMap.toMatrix basis basis D.toLinearMap) V).det := by
  have eq : LinearMap.toMatrix basis basis (sectionMap k D V).toLinearMap =
      replace k (LinearMap.toMatrix basis basis D.toLinearMap) V := by
    ext i j
    rw [replace,Matrix.updateCol_apply,LinearMap.toMatrix_apply,LinearMap.toMatrix_apply]
    by_cases h : j = k
    · subst j
      simp [sectionMap,plane,coord,basis]
    simp [sectionMap,plane,coord,basis,h,Ne.symm h]
  rw [← eq,LinearMap.det_toMatrix]

theorem scaled (k : Axis) (A : Mat) (s : ℝ) (V : Space) :
    (replace k A (s • V)).det = s * (replace k A V).det :=
  Matrix.det_updateCol_smul A k s (fun i => V i)

def sectionAt (p : Fin n → Space) (q b : Fin n → ℝ) (x : Space) (k : Axis) (s : ℝ) :=
  sectionMap k (fderiv ℝ (field p q) x) (s • field p b x)

theorem physical (off : ∀ i, x ≠ p i) (q b : Fin n → ℝ) (k : Axis) (s : ℝ) :
    (sectionAt p q b x k s).det = (replace k (J p q x) (s • field p b x)).det := by
  have eq : J p q x = coeff p q x := by
    ext i j
    exact (EventPhysical.entries off q i j).symm
  rw [eq,sectionAt,determinant]
  rfl

theorem smooth (k : Axis) (off : ∀ i, (atPoint k v u).2 ≠ p i) (q Q : Fin n → ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry (model p q Q k)) (v,u) := by
  let H := fun z : View × Space => (load q Q (atPoint k z.1 z.2).1,(atPoint k z.1 z.2).2)
  have ch : ContDiff ℝ 1 H := by
    unfold H atPoint load
    fun_prop
  change ContDiffAt ℝ 1 (Function.uncurry (field p) ∘ H) (v,u)
  exact (Transport.smooth _ off).comp (v,u) ch.contDiffAt

theorem derivative (k : Axis) (off : ∀ i, (atPoint k v u).2 ≠ p i) (q Q : Fin n → ℝ) :
    HasFDerivAt (model p q Q k v)
      (sectionAt p (load q Q (atPoint k v u).1) (Q-q) (atPoint k v u).2 k v.2) u := by
  let z := atPoint k v u
  let a := load q Q z.1
  let b := Q-q
  let f := fun y => v.1.2 + plane k y
  have df : HasFDerivAt f (plane k) u := (plane k).hasFDerivAt.const_add _
  have da := (analyticAt_field off a).differentiableAt.hasFDerivAt.comp u df
  have db := (analyticAt_field off b).differentiableAt.hasFDerivAt.comp u df
  have dc : HasFDerivAt (fun y => coord k y - u k) (coord k) u :=
    (coord k).hasFDerivAt.sub_const _
  have lin := da.add (dc.smul (db.const_smul v.2))
  have eq : model p q Q k v = fun y => field p a (f y) + (coord k y - u k) •
      v.2 • field p b (f y) := by
    funext y
    have h : load q Q (atPoint k v y).1 = a + ((coord k y - u k)*v.2) • b := by
      unfold a b z load atPoint
      simp only [apply_coord,add_smul,sub_smul,mul_comm _ v.2,mul_smul,smul_sub]
      abel
    rw [model,h,JointMixedImpulse.affine,mul_smul]
    rfl
  rw [eq]
  simp only [apply_coord,sub_self,zero_smul,zero_add] at lin
  exact lin

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedSliceMap
