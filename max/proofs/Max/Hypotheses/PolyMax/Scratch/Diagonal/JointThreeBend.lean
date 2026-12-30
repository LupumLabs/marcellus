import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeTest
import Max.Hypotheses.PolyMax.Resolution.BranchCuspPopulation

/-! # Transport the full transverse correction

The inverse is applied before truncating the charges. Its
norm enters the two residuals explicitly.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeBend

open Electrostatics Conditioned Resolution Resolution.SplitScale
open BranchMoment BranchCuspKernel BranchCuspImplicit BranchCuspQuartic
open JointThreeKernel JointThreeAngle JointThreeSource JointThreeTest
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x y e f v w N : Space}
  {R s δ : ℝ}
  {ι : Fin 3 ↪ Fin n}

variable [NeZero n] {L W : ℕ} {B : Space →L[ℝ] Space}

def accel (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (B : Space →L[ℝ] Space) :=
  gap p x • B (H p q x e e)

variable (inv : BranchChartPlane.Inverse p q x e L B)
include inv

theorem ortho : ⟪e,accel p q x e B⟫ = 0 := by
  rw [accel,real_inner_smul_right,inv.ortho,mul_zero]

theorem size (off : ∀ i, x ≠ p i) (sp : 0 < slope p q x) :
    ‖accel p q x e B‖ ≤ 24*2^L := by
  let w := H p q x e e
  have h := estimate sp p q x (angular_bound off inv.unit w)
  rw [quadratic off,div_self sp.ne',one_mul] at h
  have hp := gap_pos off
  have norm : gap p x * ‖w‖ ≤ 24 * slope p q x := by
    rcases eq_or_ne w 0 with hw|hw
    · rw [hw,norm_zero,mul_zero]
      positivity
    change |gap p x * ⟪w,w⟫ / slope p q x| ≤ _ at h
    rw [real_inner_self_eq_norm_sq,abs_of_nonneg (by positivity),div_le_iff₀ sp] at h
    exact le_of_mul_le_mul_right (by linarith only [h] :
      gap p x * ‖w‖ * ‖w‖ ≤ 24*slope p q x * ‖w‖) (norm_pos_iff.mpr hw)
  rw [accel,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
  apply le_of_mul_le_mul_left _ sp
  change slope p q x * (gap p x * ‖B w‖) ≤ _
  linarith only [mul_le_mul_of_nonneg_left (inv.bound w) hp.le,
    mul_le_mul_of_nonneg_left norm (show 0 ≤ (2:ℝ)^L by positivity)]

theorem correction (ef : ⟪e,f⟫ = 0) :
    ⟪f,J p q x (accel p q x e B)⟫ = gap p x * ⟪f,H p q x e e⟫ := by
  rw [accel,map_smul,real_inner_smul_right,J,inv.right,BranchCone.perp,inner_sub_right,
    real_inner_smul_right,real_inner_comm e f,ef,mul_zero,sub_zero]

omit inv in
theorem value (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (B : Space →L[ℝ] Space) :
    gap p x^2 * effective p q x e B / slope p q x =
      gap p x^2 * ⟪e,T p q x e e e⟫ / slope p q x -
        3*(gap p x * ⟪accel p q x e B,H p q x e e⟫ / slope p q x) := by
  rw [effective,accel,real_inner_smul_left]
  ring

variable (h : Model ι p q Q x δ)
include h

theorem bend (hf : ‖f‖ = 1) (ef : ⟪e,f⟫ = 0) :
    let a := accel p q x e B
    let t := coeff ι p q Q x
    let d (i) := ray p x (ι i)
    |(∑ i, t i * (⟪f,a⟫-3*⟪d i,a⟫*⟪d i,f⟫)) -
      ∑ i, t i * (short p x (ι i) * (15*⟪d i,e⟫^2-3)*⟪d i,f⟫)| ≤
        δ*(4*‖a‖+24) := by
  have g := first_error h (accel p q x e B) f
  have b := second_error h inv.unit f
  rw [correction inv ef,hf] at g
  rw [hf] at b
  have u (i) : short p x (ι i) * angular (ray p x (ι i)) e f =
      short p x (ι i) * (15*⟪ray p x (ι i),e⟫^2-3)*⟪ray p x (ι i),f⟫ := by
    rw [angular,inv.unit,real_inner_comm e f,ef,real_inner_comm (ray p x (ι i)) f]
    ring
  simp_rw [u] at b
  unfold tilt at g
  dsimp only
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp g,abs_le.mp b]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeBend
