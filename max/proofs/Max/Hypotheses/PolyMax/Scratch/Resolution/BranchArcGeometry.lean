import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcFrame

/-! # Realizing the rational coordinates away from the source circle

For a circle with center c and radius R, the denominator is
(‖x−c‖²−R²)² + 4R²⟨w,x−c⟩². It vanishes exactly on the source
circle. It can be small on either side of the source plane, so
the resulting choice is local and carries no uniform radius claim.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcGeometry

open BranchArcFrame
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {c w x : Space} {R : ℝ}

def disc (c w x : Space) (R : ℝ) :=
  (‖x-c‖^2-R^2)^2 + 4*R^2*⟪w,x-c⟫^2

def Node (c w x : Space) (R : ℝ) := ‖x-c‖ = R ∧ ⟪w,x-c⟫ = 0

theorem positive (rp : 0 < R) (h : ¬Node c w x R) : 0 < disc c w x R := by
  by_cases eq : ‖x-c‖ = R
  · have ne : ⟪w,x-c⟫ ≠ 0 := fun e => h ⟨eq,e⟩
    unfold disc
    positivity
  have ne : ‖x-c‖^2-R^2 ≠ 0 := fun e =>
    eq ((sq_eq_sq₀ (norm_nonneg _) rp.le).mp (sub_eq_zero.mp e))
  unfold disc
  positivity

theorem geometry (h : BranchCircleSites.Ring p c w R) (i : Fin n) (x : Space) :
    ⟪w,x-p i⟫ = ⟪w,x-c⟫ ∧
    2*⟪x-c,x-p i⟫ = dist x (p i)^2 + (‖x-c‖^2-R^2) := by
  constructor
  · rw [← sub_sub_sub_cancel_right x (p i) c,inner_sub_right,h.plane,sub_zero]
  have eq := norm_sub_sq_real (x-c) (x-p i)
  rw [sub_sub_sub_cancel_left,h.radius,← dist_eq_norm x (p i)] at eq
  linarith only [eq]

theorem frame (h : BranchCircleSites.Ring p c w R) (rp : 0 < R)
    (clean : ¬ Node c w x R) :
    ∃ (e v : Space) (a b : ℝ), Frame p x e v a b ∧
      a = 2*⟪w,x-c⟫ / Real.sqrt (disc c w x R) ∧
      b = (2*⟪w,x-c⟫^2-(‖x-c‖^2-R^2)) / disc c w x R := by
  let y := x-c
  let z := ⟪w,y⟫
  let d := ‖y‖^2-R^2
  let s := 2*z^2-d
  let t := ‖y‖^2+R^2
  let g := disc c w x R
  have gp : 0 < g := positive rp clean
  have sq := Real.sq_sqrt gp.le
  have root := Real.sqrt_pos.mpr gp
  have eq : g = d^2+4*R^2*z^2 := rfl
  let U := (2*z) • y - d • w
  let V := s • y - (z*t) • w
  have uu : ‖U‖^2 = g := by
    rw [eq]
    simp only [U,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      real_inner_smul_left,real_inner_smul_right,real_inner_comm w y,h.unit]
    unfold d z
    ring
  have uv : ⟪U,V⟫ = 0 := by
    simp only [U,V,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,h.unit,real_inner_comm w y]
    unfold s t d z
    ring
  have vv : ‖V‖^2 = (‖y‖^2-z^2)*g := by
    rw [eq]
    simp only [V,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      real_inner_smul_left,real_inner_smul_right,real_inner_comm w y,h.unit]
    unfold s t d z
    ring
  refine ⟨(Real.sqrt g)⁻¹ • U,g⁻¹ • V,2*z / Real.sqrt g,s/g,?_,rfl,rfl⟩
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      (sq_eq_sq₀ (norm_nonneg _) root.le).mp (uu.trans sq.symm),inv_mul_cancel₀ root.ne']
  · rw [real_inner_smul_left,real_inner_smul_right,uv,mul_zero,mul_zero]
  · intro i
    obtain ⟨one,two⟩ := geometry h i x
    change ⟪w,_⟫ = z at one
    change 2*⟪y,_⟫ = _+d at two
    simp only [U,real_inner_smul_left,inner_sub_left,one]
    field_simp
    linear_combination z*two
  · intro i
    obtain ⟨one,two⟩ := geometry h i x
    change ⟪w,_⟫ = z at one
    change 2*⟪y,_⟫ = _+d at two
    simp only [V,real_inner_smul_left,inner_sub_left,one]
    field_simp
    rw [eq]
    unfold t s d at *
    linear_combination (2*z^2-(‖y‖^2-R^2))*two
  rw [div_pow,sq,norm_smul,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,vv]
  field_simp
  unfold s d
  nlinarith only [sq_pos_of_pos rp]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcGeometry
