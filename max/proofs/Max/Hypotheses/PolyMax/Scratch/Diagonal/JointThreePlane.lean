import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeAngle
import Max.Hypotheses.PolyMax.Offplane.Twin.Form

/-! # A plane estimate without an angular denominator

Take f perpendicular to the weak direction e and to the
estimated normal N. The residual of each ray is controlled
by its N-coordinate plus twice the N-coordinate of e.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreePlane

open Electrostatics Conditioned Resolution Resolution.SplitScale
open BranchMoment BranchCuspKernel BranchCuspImplicit BranchCuspQuartic
open JointThreeKernel JointThreeAngle
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x y e f v w N : Space}
  {R s δ : ℝ}

theorem perp (v w : Space) : ∃ z : Space, ‖z‖ = 1 ∧ ⟪v,z⟫ = 0 ∧ ⟪w,z⟫ = 0 := by
  obtain ⟨z,nz,a,b⟩ := Offplane.Twin.exists_perp v w
  exact ⟨NormedSpace.normalize z,NormedSpace.norm_normalize_eq_one_iff.mpr nz,
    by simp [NormedSpace.normalize,real_inner_smul_right,a],
    by simp [NormedSpace.normalize,real_inner_smul_right,b]⟩

private theorem complete {u : Space} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hu : ‖u‖ = 1)
    (ef : ⟪e,f⟫ = 0) (eu : ⟪e,u⟫ = 0) (fu : ⟪f,u⟫ = 0) (v w : Space) :
    ⟪v,e⟫*⟪e,w⟫ + ⟪v,f⟫*⟪f,w⟫ + ⟪v,u⟫*⟪u,w⟫ = ⟪v,w⟫ := by
  have ortho : Orthonormal ℝ ![e,f,u] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [he,hf,hu,ef,eu,fu,
      (real_inner_comm e f).trans ef,(real_inner_comm e u).trans eu,
      (real_inner_comm f u).trans fu]
  have full := ortho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [Space])
  have eq := (OrthonormalBasis.mk ortho full.ge).sum_inner_mul_inner v w
  rw [OrthonormalBasis.coe_mk,Fin.sum_univ_three] at eq
  exact eq

private theorem residual {a b c d u z : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hu : |u| ≤ 1)
    (norm : a*a+b*b = 1) (proj : c*a+u*b = d)
    (bd : |d| + 2*|a| ≤ z) : |u| ≤ z := by
  have id : u = u*a*a + d*b - c*b*a := by
    linear_combination -u*norm + b*proj
  have one : |u*a*a| ≤ |a| := by
    rw [abs_mul,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ hu (abs_nonneg _) ha)
  have two : |d*b| ≤ |d| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hb
  have three : |c*b*a| ≤ |a| := by
    rw [abs_mul,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ hc (abs_nonneg _) hb)
  rw [id]
  exact (abs_sub ..).trans ((add_le_add_left (abs_add_le ..) _).trans
    (by linarith only [bd,one,two,three]))

theorem plane (he : ‖e‖ = 1) (hN : ‖N‖ = 1) :
    ∃ f : Space, ‖f‖ = 1 ∧ ⟪e,f⟫ = 0 ∧ ∀ v : Space, ‖v‖ = 1 →
      let err := |⟪v,N⟫| + 2*|⟪e,N⟫|
      |⟪v,e⟫^2+⟪v,f⟫^2-1| ≤ err ∧ ∀ w : Space, ⟪e,w⟫ = 0 →
        |⟪v,w⟫ - ⟪f,w⟫*⟪v,f⟫| ≤ err*‖w‖ := by
  obtain ⟨f,hf,ef,Nf⟩ := perp e N
  obtain ⟨u,hu,eu,fu⟩ := perp e f
  have id := complete he hf hu ef eu fu
  have fN := (real_inner_comm N f).trans Nf
  have h := id N N
  rw [real_inner_comm e N,real_inner_comm u N,fN,mul_zero,add_zero,
    real_inner_self_eq_norm_sq,hN,one_pow] at h
  refine ⟨f,hf,ef,?_⟩
  intro v hv
  have h' := id v N
  rw [fN,mul_zero,add_zero] at h'
  have low := residual (cosine he hN) (cosine hu hN) (cosine hv he) (cosine hv hu)
    h h' le_rfl
  constructor
  · have z := id v v
    rw [real_inner_comm v e,real_inner_comm v f,real_inner_comm v u,
      real_inner_self_eq_norm_sq,hv,one_pow] at z
    rw [show ⟪v,e⟫^2+⟪v,f⟫^2-1 = -(⟪v,u⟫*⟪v,u⟫) by linarith only [z],abs_neg,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cosine hv hu)).trans low
  intro w ew
  rw [← id v w,ew,mul_zero,zero_add,mul_comm ⟪f,w⟫,add_sub_cancel_left,abs_mul]
  exact mul_le_mul low (dot hu w) (abs_nonneg _) ((abs_nonneg _).trans low)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreePlane
