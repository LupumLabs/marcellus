import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldSpectral

/-! # Determinant derivative at a singular Coulomb field

Use a fixed orthonormal eigenbasis at the event. Only the middle diagonal
entry contributes to the first variation. This calculation also applies
at zero derivative, where both sides vanish.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldDetRate

open Electrostatics FoldSpectral EventModel

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

variable {x : Space}

private theorem derivative {A : Space → Mat} {r : ℝ}
    (d : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x)
    (c : ∀ i j, A x i j = if i = j then ![r,0,-r] i else 0) (v : Space) :
    fderiv ℝ (fun y => (A y).det) x v =
      -(r^2) * fderiv ℝ (fun y => A y 1 1) x v := by
  have t (i j k l m u : Axis) :=
    ((d i j).hasFDerivAt.fun_mul (d k l).hasFDerivAt).fun_mul (d m u).hasFDerivAt
  have h := (((((t 0 0 1 1 2 2).fun_sub (t 0 0 1 2 2 1)).fun_sub
    (t 0 1 1 0 2 2)).fun_add (t 0 1 1 2 2 0)).fun_add (t 0 2 1 0 2 1)).fun_sub
    (t 0 2 1 1 2 0)
  simp only [Matrix.det_fin_three]
  rw [h.fderiv]
  simp [c]
  ring

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

theorem smooth (off : ∀ j, x ≠ p j) (q : Fin n → ℝ) :
    DifferentiableAt ℝ (fderiv ℝ (field p q)) x := by
  have h : ContDiffAt ℝ 2 (field p q) x := by
    apply ContDiffAt.sum
    intro i _
    exact (contDiffAt_const.div ((contDiffAt_id.dist ℝ contDiffAt_const (off i)).pow 3)
      (pow_ne_zero 3 (dist_ne_zero.mpr (off i)))).smul (contDiffAt_id.sub contDiffAt_const)
  exact (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

def cubic (p : Fin n → Space) (q : Fin n → ℝ) (x v : Space) :=
  ⟪v,fderiv ℝ (fderiv ℝ (field p q)) x v v⟫

theorem axial {E : Axes} (off : ∀ j, x ≠ p j)
    (h : Frame (fderiv ℝ (field p q) x) E) :
    fderiv ℝ (FoldDemand.det p q) x (E 1) =
      -(‖fderiv ℝ (field p q) x‖^2) * cubic p q x (E 1) := by
  let D := fderiv ℝ (field p q)
  let A : Space → Mat := fun y => LinearMap.toMatrix E.toBasis E.toBasis (D y).toLinearMap
  have entry (i j : Axis) : (fun y => A y i j) = fun y => ⟪E i,D y (E j)⟫ := by
    funext y
    simp only [A,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply,E.repr_apply_apply,ContinuousLinearMap.coe_coe]
  have sm (i j : Axis) := (hasFDerivAt_const (𝕜 := ℝ) (E i) x).inner ℝ
    ((smooth off q).hasFDerivAt.clm_apply (hasFDerivAt_const (E j) x))
  have d (i j : Axis) : DifferentiableAt ℝ (fun y => A y i j) x := by
    rw [entry]
    exact (sm i j).differentiableAt
  have diag (i j : Axis) : A x i j = if i = j then ![‖D x‖,0,-‖D x‖] i else 0 := by
    rw [congrFun (entry i j) x]
    fin_cases i <;> fin_cases j <;>
      simp [D,h.top,h.mid,h.bot,real_inner_smul_right,E.inner_eq_ite]
  have det : FoldDemand.det p q = fun y => (A y).det := by
    funext y
    rw [FoldDemand.physical,show A y = _ from rfl]
    exact (LinearMap.det_toMatrix E.toBasis (D y).toLinearMap).symm
  rw [det,derivative d diag,entry]
  congr 1
  unfold D
  rw [(sm 1 1).fderiv]
  simp [cubic,fderivInnerCLM_apply]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldDetRate
