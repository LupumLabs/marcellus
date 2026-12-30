import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeTest
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeBalance
import Max.Hypotheses.PolyMax.Resolution.BranchCuspPopulation

/-! # The normal contraction reads the signed slope

Use a normal perpendicular to two source rays. The force
estimate bounds the weighted contribution of the third even
when its own signed weight is very small.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeNormal

open Electrostatics Conditioned Resolution Resolution.SplitScale
open BranchMoment BranchCuspKernel BranchCuspImplicit BranchCuspQuartic
open JointThreeKernel JointThreeAngle JointThreeSource JointThreeTest JointThreeBalance
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x y e f v w N : Space}
  {R s δ : ℝ}
  {ι : Fin 3 ↪ Fin n}

variable [NeZero n] {L W : ℕ} {B : Space →L[ℝ] Space}

variable (h : Model ι p q Q x δ)
include h

theorem response {k : Fin 3} (hN : ‖N‖ = 1)
    (z : ∀ i, i ≠ k → ⟪ray p x (ι i),N⟫ = 0) (v : Space) :
    |total ι p q Q x * ⟪N,v⟫ - ⟪N,J p q x v⟫ / slope p q x| ≤ 7*δ*‖v‖ := by
  have err := first_error h v N
  rw [hN,mul_one] at err
  let t (i) := coeff ι p q Q x i
  let d (i) := ray p x (ι i)
  have id : (∑ i, t i * tilt (d i) v N) =
      total ι p q Q x * ⟪N,v⟫ - 3*(t k*⟪d k,N⟫)*⟪d k,v⟫ := by
    simp only [tilt,mul_sub,Finset.sum_sub_distrib,total,Finset.sum_mul]
    rw [Fintype.sum_eq_single (f := fun i => t i * (3*⟪d i,v⟫*⟪d i,N⟫)) k
      (fun i hi => by simp [d,z i hi])]
    unfold t
    ring
  rw [id] at err
  have small : |3*(t k*⟪d k,N⟫)*⟪d k,v⟫| ≤ 3*δ*‖v‖ := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (transverse h hN z) (by norm_num))
      (dot (unit h.root.1 _) v) (abs_nonneg _) (mul_nonneg (by norm_num) h.nonneg)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp err,abs_le.mp small]

theorem resolved (large : 16 ≤ (2:ℝ)^L * |total ι p q Q x|)
    (fine : (2:ℝ)^L*δ ≤ 1) : ¬ BranchSpectrum.Flat p q x L := by
  intro flat
  obtain ⟨N,hN,z⟩ := normal ι p x 0
  have le := response h hN z N
  rw [real_inner_self_eq_norm_sq,hN,one_pow,mul_one,mul_one] at le
  have close := (abs_sub_abs_le_abs_sub _ _).trans le
  have a : (2:ℝ)^L * |⟪N,J p q x N⟫ / slope p q x| ≤ 2 := by
    rw [abs_div,abs_of_pos h.sp,← mul_div_assoc,div_le_iff₀ h.sp]
    exact (mul_le_mul_of_nonneg_left ((dot hN _).trans
      (((J p q x).le_opNorm N).trans_eq (by rw [hN,mul_one,J]))) (by positivity)).trans flat
  linarith only [mul_le_mul_of_nonneg_left close (show 0 ≤ (2:ℝ)^L by positivity),
    large,fine,a]

theorem weak_normal {k : Fin 3} (hN : ‖N‖ = 1)
    (z : ∀ i, i ≠ k → ⟪ray p x (ι i),N⟫ = 0) (hr : 0 ≤ R)
    (high : 1 ≤ R * |total ι p q Q x|) (he : ‖e‖ = 1)
    (weak : ‖J p q x e‖ ≤ δ*slope p q x) : |⟪e,N⟫| ≤ 8*R*δ := by
  have le := response h hN z e
  rw [he,mul_one] at le
  have d : |⟪N,J p q x e⟫ / slope p q x| ≤ δ := by
    rw [abs_div,abs_of_pos h.sp,div_le_iff₀ h.sp]
    exact (dot hN _).trans weak
  have bound := (abs_sub_abs_le_abs_sub _ _).trans le
  rw [abs_mul,real_inner_comm e N] at bound
  exact (le_mul_of_one_le_left (abs_nonneg _) high).trans (by
    rw [mul_assoc]
    linarith only [mul_le_mul_of_nonneg_left (by linarith only [bound,d] :
      |total ι p q Q x| * |⟪e,N⟫| ≤ 8*δ) hr])

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeNormal
