import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcFrame
import Max.Hypotheses.PolyMax.Offplane.Dependence

/-! # The kernel at a four-site circle germ

At an equilibrium of zero signed inverse-cube sum the spatial
derivative kills every direction giving the same logarithmic rate
of all four source distances. The converse follows from uniqueness
of the affine dependence, using the bending identity to recover the
missing zero-sum equation. This converse is specific to four sites.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcKernel

open Electrostatics BranchArcFrame Finset
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e v z : Space} {a b : ℝ}

def rate (p : Fin n → Space) (x z : Space) (i : Fin n) :=
  ⟪z,x-p i⟫ / dist x (p i)^2

theorem formula (root : Equilibrium p q x) (zero : ∑ i, weight p q x i = 0) (z : Space) :
    fderiv ℝ (field p q) x z =
      (-3 : ℝ) • ∑ i, (weight p q x i * rate p x z i) • (x-p i) := by
  rw [fderiv_field root.1,jacobian_apply,sum_sub_distrib,← sum_smul]
  change (∑ i, weight p q x i) • z - _ = _
  rw [zero,zero_smul,zero_sub,neg_smul,smul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [weight,rate,smul_smul,real_inner_comm z (x-p i)]
  have nz := dist_ne_zero.mpr (root.1 i)
  congr 1
  field_simp

theorem kernel (root : Equilibrium p q x) (zero : ∑ i, weight p q x i = 0)
    (eq : ∀ i, rate p x z i = a) : fderiv ℝ (field p q) x z = 0 := by
  rw [formula root zero]
  simp only [eq,mul_comm _ a,mul_smul,← smul_sum]
  change (-3:ℝ) • a • field p q x = _
  rw [root.2,smul_zero,smul_zero]

theorem tangent (h : Frame p x e v a b) (root : Equilibrium p q x)
    (zero : ∑ i, weight p q x i = 0) : fderiv ℝ (field p q) x e = 0 := by
  apply kernel root zero (a := a/2)
  intro i
  have pos := dist_pos.mpr (root.1 i)
  rw [rate,div_eq_div_iff (by positivity) (by norm_num),mul_comm _ 2]
  exact h.tangent i

theorem total (h : Frame p x e v a b) (root : Equilibrium p q x)
    (zero : ∑ i, weight p q x i = 0) (kill : fderiv ℝ (field p q) x z = 0) :
    ∑ i, weight p q x i * rate p x z i = 0 := by
  rw [formula root zero,smul_eq_zero] at kill
  have vec := kill.resolve_left (by norm_num)
  have eq : ∑ i, weight p q x i * rate p x z i =
      b * ⟪z,field p q x⟫ - 2 * ⟪v,∑ i, (weight p q x i * rate p x z i) • (x-p i)⟫ := by
    rw [field,inner_sum,inner_sum,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [real_inner_smul_right,real_inner_smul_right,rate]
    have pos := dist_pos.mpr (root.1 i)
    field_simp
    linear_combination weight p q x i * ⟪z,x-p i⟫ * h.bend i
  rw [eq,root.2,vec,inner_zero_right,inner_zero_right]
  ring

theorem moment {r : Fin n → ℝ} (sum : ∑ i, r i = 0)
    (vec : ∑ i, r i • (x-p i) = 0) : ∑ i, r i • p i = 0 := by
  simp only [smul_sub,sum_sub_distrib,← sum_smul,sum,zero_smul,zero_sub,neg_eq_zero] at vec
  exact vec

theorem shared {p : Fin 4 → Space} {q : Fin 4 → ℝ}
    (h : Frame p x e v a b) (root : Equilibrium p q x) (zero : ∑ i, weight p q x i = 0)
    (line : ¬Collinear ℝ (Set.range p)) (live : ∀ i, q i ≠ 0)
    (kill : fderiv ℝ (field p q) x z = 0) (i j : Fin 4) :
    rate p x z i = rate p x z j := by
  have ne (l) : weight p q x l ≠ 0 :=
    div_ne_zero (live l) (pow_ne_zero _ (dist_ne_zero.mpr (root.1 l)))
  have sum := total h root zero kill
  rw [formula root zero,smul_eq_zero] at kill
  obtain ⟨m,eq⟩ := Offplane.proportional line zero (moment zero (x := x) root.2)
    sum (moment sum (kill.resolve_left (by norm_num)))
  have every (l) : rate p x z m = rate p x z l := by
    have same := eq l
    apply mul_left_cancel₀ (mul_ne_zero (ne m) (ne l))
    linear_combination same
  exact (every i).symm.trans (every j)

theorem nonzero {p : Fin 4 → Space} {q : Fin 4 → ℝ}
    (h : Frame p x e v a b) (root : Equilibrium p q x) (zero : ∑ i, weight p q x i = 0)
    (line : ¬Collinear ℝ (Set.range p)) (live : ∀ i, q i ≠ 0) :
    fderiv ℝ (field p q) x ≠ 0 := by
  intro flat
  have test (i j : Fin 4) : ⟪x-p i,x-p j⟫ = ‖x-p j‖^2 := by
    have same := shared h root zero line live (z := x-p i) (by rw [flat]; rfl) i j
    rw [rate,rate,real_inner_self_eq_norm_sq,← dist_eq_norm,div_self
      (pow_ne_zero _ (dist_ne_zero.mpr (root.1 i))),
      eq_div_iff (pow_ne_zero _ (dist_ne_zero.mpr (root.1 j))),one_mul] at same
    rw [← same,dist_eq_norm]
  apply line
  apply Collinear.subset _ (collinear_singleton ℝ (p 0))
  rintro _ ⟨i,rfl⟩
  have a := test i 0
  have b := test 0 i
  rw [real_inner_comm] at b
  have eq : ‖x-p i-(x-p 0)‖^2 = 0 := by rw [norm_sub_sq_real]; linarith only [a,b]
  rw [sub_sub_sub_cancel_left,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero] at eq
  exact eq.symm

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcKernel
