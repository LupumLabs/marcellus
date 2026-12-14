import Navier.Analysis.ShearFourierTransport
import Mathlib.Analysis.Complex.Circle

/-!
# Translation in the second spatial coordinate

The character of a signed wave is the corresponding integer power of a
unit complex number. Vertical neighbors have identical characters and the
two inputs of a convolution have characters multiplying to the output one.
-/

namespace Navier.Shear.Nonlinear.Fourier

open scoped InnerProductSpace ComplexConjugate

set_option autoImplicit false
noncomputable section

def phase (q : Circle) (l : Wave) : ℂ := ↑(q ^ l.2.1)

theorem phase_add (q : Circle) (l m : Wave) :
    phase q (l + m) = phase q l * phase q m := by
  unfold phase
  rw [Prod.snd_add, Prod.fst_add, zpow_add, Circle.coe_mul]

theorem phase_neg (q : Circle) (l : Wave) : phase q (-l) = star (phase q l) := by
  unfold phase
  rw [Prod.snd_neg, Prod.fst_neg, zpow_neg, Circle.coe_inv_eq_conj, Complex.star_def]

private theorem phase_cancel (q : Circle) (l : Wave) : phase q l * phase q⁻¹ l = 1 := by
  unfold phase
  rw [inv_zpow, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]

private theorem phase_norm (q : Circle) (l : Wave) (v : Vec) :
    ‖phase q l • v‖ = ‖v‖ := by
  rw [norm_smul, phase, Circle.norm_coe, one_mul]

private theorem phase_inner (q : Circle) (l : Wave) (u v : Vec) :
    ⟪phase q l • u, phase q l • v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [inner_smul_right, inner_smul_left, ← mul_assoc, phase, ← Circle.coe_inv_eq_conj,
    ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]

theorem phase_real_inner (q : Circle) (l : Wave) (u v : Vec) :
    ⟪phase q l • u, phase q l • v⟫_ℝ = ⟪u, v⟫_ℝ := by
  exact congrArg Complex.re (phase_inner q l u v)

def translateForm (q : Circle) (x : Form) : Form :=
  fromModes (fun l => phase q l • x.val l)
    (fun l => by rw [reflect_smul, form_real, phase_neg])
    (by rw [form_mean, smul_zero])
    (fun l => by rw [inner_smul_right, form_div, mul_zero])
    (by simp_rw [phase_norm]; exact form_energy x)
    (by simp_rw [phase_norm]; exact form_diss x)

theorem translateForm_apply (q : Circle) (x : Form) (l : Wave) :
    (translateForm q x).val l = phase q l • x.val l := rfl

theorem translateForm_cancel (q : Circle) (x : Form) :
    translateForm q (translateForm q⁻¹ x) = x := by
  apply Subtype.ext
  funext l
  rw [translateForm_apply, translateForm_apply, smul_smul, phase_cancel, one_smul]

def translateEnergy (q : Circle) (x : FullEnergy) : FullEnergy :=
  ⟨fun l => phase q l • x l, (lp.memℓp x).mono' (fun l => (phase_norm q l (x l)).le)⟩

theorem translateEnergy_apply (q : Circle) (x : FullEnergy) (l : Wave) :
    translateEnergy q x l = phase q l • x l := rfl

theorem translateEnergy_cancel (q : Circle) (x : FullEnergy) :
    translateEnergy q (translateEnergy q⁻¹ x) = x := by
  apply lp.ext
  funext l
  rw [translateEnergy_apply, translateEnergy_apply, smul_smul, phase_cancel, one_smul]

theorem translateEnergy_inner (q : Circle) (x y : FullEnergy) :
    ⟪translateEnergy q x, translateEnergy q y⟫_ℝ = ⟪x,y⟫_ℝ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr fun l => phase_real_inner q l _ _

theorem translateEnergy_norm (q : Circle) (x : FullEnergy) :
    ‖translateEnergy q x‖ = ‖x‖ := by
  have h := translateEnergy_inner q x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem translate_lift (q : Circle) (x : Form) :
    lift (translateForm q x) = translateEnergy q (lift x) := by
  apply lp.ext
  funext l
  rw [translateEnergy_apply, lift_apply, lift_apply, translateForm_apply, smul_comm]

theorem translate_linearRate (q : Circle) (x : Form) (l : Wave) :
    linearRate (translateForm q x).val l = phase q l • linearRate x.val l := by
  have h (c z : ℂ) : (EuclideanSpace.single 0 (c • z) : Vec) = c • EuclideanSpace.single 0 z := by
    ext i
    by_cases hi : i = 0 <;> simp [hi]
  have hm : phase q (l - (0,0,1)) = phase q l := by simp [phase]
  have hp : phase q (l + (0,0,1)) = phase q l := by simp [phase]
  simp only [linearRate, translateForm_apply, hm, hp, PiLp.smul_apply, ← smul_add, h,
    smul_sub, smul_comm (phase q l)]

theorem translate_transport (q : Circle) (x y z : Form) :
    transport (translateForm q x) (translateForm q y) (translateForm q z) = transport x y z := by
  rw [transport_sum, transport_sum]
  have h (l m : Wave) :
      transportTerm (translateForm q x) (translateForm q y) (translateForm q z) l m =
      transportTerm x y z l m := by
    rw [transportTerm, translateForm_apply, translateForm_apply, translateForm_apply,
      pair_smul_right]
    rw [show (-Complex.I * (phase q l * pair (waveFreq m) (x.val l))) •
        phase q m • y.val m = phase q (l + m) •
          (-Complex.I * pair (waveFreq m) (x.val l)) • y.val m by
      rw [phase_add, smul_smul, smul_smul]; congr 1; ring]
    rw [phase_inner, transportTerm]
  simp_rw [h]

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.translateEnergy_norm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.translateEnergy_norm

/-- info: 'Navier.Shear.Nonlinear.Fourier.translate_lift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.translate_lift

/-- info: 'Navier.Shear.Nonlinear.Fourier.translate_linearRate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.translate_linearRate

/-- info: 'Navier.Shear.Nonlinear.Fourier.translate_transport' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.translate_transport
