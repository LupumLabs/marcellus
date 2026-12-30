import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeNormal
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeBend

/-! # Separate the error of the core from the physical defects

The axial cubic and the corrected quartic are tested on the
same weak direction. Their residuals are independent inputs.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeDefects

open Electrostatics Conditioned Resolution Resolution.SplitScale
open BranchMoment BranchCuspKernel BranchCuspImplicit BranchCuspQuartic
open JointThreeKernel JointThreeAngle JointThreeSource JointThreeTest JointThreeBalance
open JointThreeNormal JointThreeBend
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x y e f v w N : Space}
  {R s δ : ℝ}
  {ι : Fin 3 ↪ Fin n}

variable [NeZero n] {L W : ℕ} {B : Space →L[ℝ] Space}

variable (h : Model ι p q Q x δ) {μ : ℝ}
include h

theorem weak (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (ef : ⟪e,f⟫ = 0)
    (lo : ‖J p q x e‖ ≤ μ*slope p q x) :
    let t := coeff ι p q Q x
    let X (i) := ⟪ray p x (ι i),e⟫
    let Y (i) := ⟪ray p x (ι i),f⟫
    |∑ i, t i * (1-3*X i^2)| ≤ 4*δ+μ ∧
      3 * |∑ i, t i * (X i*Y i)| ≤ 4*δ+μ := by
  have one (v : Space) (hv : ‖v‖ = 1) :
      |∑ i, coeff ι p q Q x i * tilt (ray p x (ι i)) e v| ≤ 4*δ+μ := by
    have err := first_error h e v
    rw [he,hv] at err
    have small : |⟪v,J p q x e⟫ / slope p q x| ≤ μ := by
      rw [abs_div,abs_of_pos h.sp,div_le_iff₀ h.sp]
      exact (dot hv _).trans lo
    linarith only [(abs_sub_abs_le_abs_sub _ _).trans err,small]
  have a := one e he
  have b := one f hf
  simp only [tilt,real_inner_self_eq_norm_sq,he,one_pow,mul_assoc,← sq] at a
  have id (v : Space) : tilt v e f = -3*(⟪v,e⟫*⟪v,f⟫) := by
    rw [tilt,real_inner_comm e f,ef]
    ring
  simp only [id,mul_left_comm (coeff ι p q Q x _) (-3)] at b
  rw [← Finset.mul_sum,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 3)] at b
  exact ⟨a,b⟩

theorem third (he : ‖e‖ = 1) (low : gap p x * |moment p q x e e| ≤ μ*slope p q x) :
    let X (i) := ⟪ray p x (ι i),e⟫
    |∑ i, coeff ι p q Q x i * (short p x (ι i) * (15*X i^3-9*X i))| ≤ 24*δ+μ := by
  have err := second_error h he e
  have id (v : Space) : angular v e e = 15*⟪v,e⟫^3-9*⟪v,e⟫ := by
    rw [angular,real_inner_self_eq_norm_sq,he,real_inner_comm v e]
    ring
  simp_rw [id,he] at err
  have bound : |gap p x * ⟪e,H p q x e e⟫ / slope p q x| ≤ μ := by
    rw [abs_div,abs_of_pos h.sp,abs_mul,abs_of_pos (gap_pos h.root.1),div_le_iff₀ h.sp,
      second h.root.1]
    exact low
  dsimp only
  linarith only [(abs_sub_abs_le_abs_sub _ _).trans err,bound]

theorem fourth (inv : BranchChartPlane.Inverse p q x e L B)
    (low : gap p x^2 * |effective p q x e B| ≤ μ*slope p q x) :
    let a := accel p q x e B
    let d (i) := ray p x (ι i)
    let X (i) := ⟪d i,e⟫
    let t := coeff ι p q Q x
    |(∑ i, t i * (short p x (ι i)^2 * line (X i))) -
      3 * ∑ i, t i * (short p x (ι i)*(15*X i^2-3)*⟪d i,a⟫)| ≤
        δ*(204+72*‖a‖)+μ := by
  have err := second_error h inv.unit (accel p q x e B)
  have id (i) : short p x (ι i) * angular (ray p x (ι i)) e (accel p q x e B) =
      short p x (ι i) * (15*⟪ray p x (ι i),e⟫^2-3)*⟪ray p x (ι i),accel p q x e B⟫ := by
    rw [angular,inv.unit,real_inner_comm e (accel p q x e B),ortho inv,
      real_inner_comm (ray p x (ι i)) (accel p q x e B)]
    ring
  simp_rw [id] at err
  have small : |gap p x^2 * effective p q x e B / slope p q x| ≤ μ := by
    rw [abs_div,abs_of_pos h.sp,abs_mul,abs_of_nonneg (sq_nonneg _),div_le_iff₀ h.sp]
    exact low
  rw [value] at small
  dsimp only
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp err,abs_le.mp small,abs_le.mp (third_error h inv.unit)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeDefects
