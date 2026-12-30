import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeProjection
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeGap

/-! # The three-label test at an actual exceptional root

The moment, the full transverse inverse and the effective
quartic all use the same physical axis. The three approximating
charges enter only through the source estimates.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreePhysical

open Electrostatics Conditioned Resolution Resolution.SplitScale
open BranchMoment BranchCuspKernel BranchCuspImplicit BranchCuspQuartic
open JointThreeKernel JointThreeAngle JointThreeSource JointThreeTest JointThreeBalance
open JointThreeNormal JointThreeBend
open JointThreeProjection JointThreeError JointThreeGap
open scoped RealInnerProductSpace Classical
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x y e f v w N : Space}
  {R s δ : ℝ}
  {ι : Fin 3 ↪ Fin n}

variable [NeZero n] {L W : ℕ} {B : Space →L[ℝ] Space}

private theorem fees {a : ℝ} (lo : 2 ≤ R) (nn : 0 ≤ δ) (small : a ≤ R) :
    let b := δ*R^4*512
    19*R*δ ≤ b ∧ δ ≤ b ∧ 25*δ ≤ b ∧ 19*R*δ*a ≤ b ∧
      δ*(4*a+24) ≤ b ∧ δ*(204+72*a)+δ ≤ b := by
  have r : 1 ≤ R := by linarith
  have rp : 0 ≤ R := by linarith
  have hi1 : R ≤ R^4 := by simpa using pow_le_pow_right₀ r (by decide : 1 ≤ 4)
  have hi2 : R^2 ≤ R^4 := pow_le_pow_right₀ r (by decide : 2 ≤ 4)
  have hi3 : R*a ≤ R^4 := (mul_le_mul_of_nonneg_left small rp).trans
    (by rwa [← sq])
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [nn,mul_le_mul_of_nonneg_left hi1 nn,mul_le_mul_of_nonneg_left hi3 nn,
      mul_le_mul_of_nonneg_left small nn,mul_le_mul_of_nonneg_left r nn]

theorem fit (h : Model ι p q Q x δ) (inv : BranchChartPlane.Inverse p q x e L B)
    (low : ‖J p q x e‖ ≤ δ*slope p q x)
    (m : gap p x * |moment p q x e e| ≤ δ*slope p q x)
    (q4 : gap p x^2 * |effective p q x e B| ≤ δ*slope p q x)
    (big : 2 ≤ R) (room : 24*(2:ℝ)^L ≤ R)
    (high : 1 ≤ R * |total ι p q Q x|) (near : ∃ i, dist x (p (ι i)) ≤ R*gap p x) :
    ∃ r W X Y b Z ρ c, JointThreeGap.Box R r W X Y b Z ρ c ∧
      JointThreeError.Near R (δ*R^4*512) r W X Y b Z ρ c := by
  have he := inv.unit
  have hr : 0 ≤ R := by linarith
  have one : 1 ≤ R := by linarith
  let d (i : Fin 3) := ray p x (ι i)
  let a := accel p q x e B
  have ha : ‖a‖ ≤ R := (JointThreeBend.size inv h.root.1 h.sp).trans room
  obtain ⟨f,hf,ef,test⟩ := JointThreeProjection.choose h hr high he low
  obtain ⟨V,ρ,large,bd,small,scale,force⟩ := lengths h
  refine ⟨coeff ι p q Q x,V,fun i => ⟪d i,e⟫,fun i => ⟪d i,f⟫,fun i => short p x (ι i),
    fun i => ⟪d i,a⟫,ρ,⟪f,a⟫,?_,?_⟩
  · exact ⟨fun i => (h.size i).trans big,fun i => (bd i).trans one,
      fun i => (cosine (unit h.root.1 _) he).trans one,
      fun i => (cosine (unit h.root.1 _) hf).trans one,
      fun i => (radius h.root.1 _).trans one,fun i => (dot (unit h.root.1 _) _).trans ha,
      small.trans one,(dot hf _).trans ha⟩
  obtain ⟨flat,fee,third,along,bend,last⟩ := fees big h.nonneg ha
  have test1 := JointThreeDefects.weak h he hf ef low
  have test2 := JointThreeDefects.third h he m
  have test3 := JointThreeDefects.fourth h inv q4
  have mass := one_le_pow₀ high (n := 2)
  rw [mul_pow,sq_abs] at mass
  refine ⟨mass,large,local_site h.root.1 near,fun i => (test i).1.trans flat,
    fun i => ?_,(force e he).trans fee,(force f hf).trans fee,?_,?_,?_,
    fun i => ((test i).2 a (ortho inv)).trans along,
    (JointThreeBend.bend inv h hf ef).trans bend,test3.trans last⟩
  · rw [scale i,sub_self,abs_zero]
    exact h.nonneg.trans fee
  · exact test1.1.trans (by linarith only [h.nonneg,third])
  · exact (le_mul_of_one_le_left (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 3)).trans
      (test1.2.trans (by linarith only [h.nonneg,third]))
  exact test2.trans (by linarith only [third])

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreePhysical
