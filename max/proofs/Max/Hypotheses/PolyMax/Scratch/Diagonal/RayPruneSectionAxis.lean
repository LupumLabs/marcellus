import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionTrace

/-! # Two axial points exhaust each comparison sphere

Suppose the field on the chosen axis is parallel to the bearing.
Both ends of every axial diameter are on the projected graph. The
two-position cap excludes any third point without imposing symmetry
elsewhere or any lower bound on the field.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionAxis

open Electrostatics RayAngle RayPruneSectionGraph RayPruneSectionTrace
open JointTailSection Set Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {f : Frame p q}
  {r R t u : ℝ} {y : Space}

def axis (f : Frame p q) (t : ℝ) := f.c + t • f.e

def Straight (f : Frame p q) (r R : ℝ) :=
  ∀ t : ℝ, |t| ∈ Icc r R → ∃ a : ℝ, field p q (axis f t) = a • dir f.a

theorem distance (f : Frame p q) (t : ℝ) : dist (axis f t) f.c = |t| := by
  rw [axis,dist_eq_norm,add_sub_cancel_left,norm_smul,f.test.weak.1,mul_one,Real.norm_eq_abs]

theorem coordinate (f : Frame p q) (t : ℝ) : axial f (axis f t) = axial f f.c + t := by
  rw [axis,axial,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    f.test.weak.1,one_pow,mul_one]
  rfl

theorem ends (h : Complete f r R) (straight : Straight f r R)
    (hy : y ∈ strip f r R ∩ line f) : ∃ t : ℝ, y = axis f t := by
  let d := dist y f.c
  have hd : d ∈ Icc r R := hy.1
  have dp := (h d hd).rp
  let A := fiber p q (sphere f.c d) f.a
  have cap : A.encard ≤ 2 := RayPruneSectionExteriorCap.two f.lay f.here (h d hd) f.test
  have hit (t : ℝ) (eq : |t| = d) : axis f t ∈ A := by
    obtain ⟨a,e⟩ := straight t (eq.symm ▸ hd)
    exact ⟨mem_sphere.mpr ((distance f t).trans eq),a,e.symm⟩
  have ne : axis f d ≠ axis f (-d) := by
    intro eq
    have same := congrArg (axial f) eq
    rw [coordinate,coordinate] at same
    linarith
  by_contra! no
  have sub : insert y {axis f d,axis f (-d)} ⊆ A :=
    insert_subset ⟨mem_sphere.mpr rfl,hy.2.2⟩
      (insert_subset (hit d (abs_of_pos dp)) (singleton_subset_iff.mpr
        (hit (-d) (by rw [abs_neg,abs_of_pos dp]))))
  have bad := (encard_mono sub).trans cap
  have out : y ∉ ({axis f d,axis f (-d)} : Set Space) := by simp [no]
  rw [encard_insert_of_notMem out,encard_pair ne] at bad
  norm_num at bad

theorem chart (h : Complete f r R) (straight : Straight f r R) (hu : u ∈ patch f r R) :
    location f u = axis f (u - axial f f.c) ∧ |u - axial f f.c| ∈ Icc r R := by
  obtain ⟨z,hz,rfl⟩ := hu
  obtain ⟨t,rfl⟩ := ends h straight hz
  rw [recover f hz.2,coordinate,add_sub_cancel_left]
  exact ⟨rfl,(distance f t) ▸ hz.1⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionAxis
