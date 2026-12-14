import Navier.Analysis.ShearFourierProduction
import Navier.Analysis.ShearFourierMajorant
import Navier.Analysis.ShearFourierDomain
import Navier.Analysis.ShearFourierTrace

/-!
# The three-dimensional real Fourier form domain

The unscaled velocity coefficients have finite energy and dissipation.
Reality, zero mean and incompressibility are linear constraints over the
reals. Scaling the velocity by the reciprocal square root of two makes
its Hilbert norm squared equal to the kinetic energy.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Real
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

def waveFreq (l : Wave) : Vec := !₂[(l.1 : ℂ), (l.2.1 : ℂ), (l.2.2 : ℂ)]

theorem waveFreq_norm (l : Wave) : ‖waveFreq l‖ = √(weight l) := by
  simp [waveFreq, weight, EuclideanSpace.norm_eq, Fin.sum_univ_three, Matrix.cons_val_two,
    Complex.norm_intCast, sq_abs]

theorem weight_nonneg (l : Wave) : 0 ≤ weight l := by unfold weight; positivity

private theorem weighted_add (w : Wave → ℝ) (hw : ∀ l, 0 ≤ w l) {x y : Wave → Vec}
    (hx : Summable fun l => w l * ‖x l‖^2) (hy : Summable fun l => w l * ‖y l‖^2) :
    Summable fun l => w l * ‖x l + y l‖^2 := by
  refine Summable.of_nonneg_of_le (fun l => mul_nonneg (hw l) (sq_nonneg _))
    (fun l => ?_) ((hx.add hy).mul_left 2)
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (x l) (y l)) 2
  have h' : ‖x l + y l‖^2 ≤ 2 * (‖x l‖^2 + ‖y l‖^2) := by
    linarith only [h, sq_nonneg (‖x l‖ - ‖y l‖)]
  linarith only [mul_le_mul_of_nonneg_left h' (hw l)]

def formSpace : Submodule ℝ (Wave → Vec) where
  carrier := {x | (∀ l, reflect (x l) = x (-l)) ∧ x 0 = 0 ∧
    (∀ l, ⟪waveFreq l, x l⟫_ℂ = 0) ∧ Summable (fun l => ‖x l‖^2) ∧
    Summable (fun l => weight l * ‖x l‖^2)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    obtain ⟨rx, mx, dx, ex, sx⟩ := hx
    obtain ⟨ry, my, dy, ey, sy⟩ := hy
    refine ⟨fun l => by simp [rx, ry], by simp [mx, my],
      fun l => by simp [inner_add_right, dx, dy], ?_, weighted_add weight weight_nonneg sx sy⟩
    simpa using weighted_add (fun _ => 1) (fun _ => zero_le_one)
      (x := x) (y := y) (by simpa) (by simpa)
  smul_mem' c x hx := by
    obtain ⟨rx, mx, dx, ex, sx⟩ := hx
    refine ⟨fun l => by simp [rx], by simp [mx],
      fun l => by simp [inner_smul_right_eq_smul, dx], ?_, ?_⟩
    · simpa only [Pi.smul_apply, norm_smul, mul_pow] using ex.mul_left (‖c‖^2)
    · simpa only [Pi.smul_apply, norm_smul, mul_pow, mul_left_comm (weight _)]
        using sx.mul_left (‖c‖^2)

abbrev Form := ↥formSpace

def fromModes (x : Wave → Vec) (hreal : ∀ l, reflect (x l) = x (-l)) (hmean : x 0 = 0)
    (hdiv : ∀ l, ⟪waveFreq l, x l⟫_ℂ = 0) (he : Summable fun l => ‖x l‖^2)
    (hd : Summable fun l => weight l * ‖x l‖^2) : Form :=
  ⟨x, hreal, hmean, hdiv, he, hd⟩

theorem form_real (x : Form) (l : Wave) : reflect (x.val l) = x.val (-l) := x.property.1 l

theorem form_mean (x : Form) : x.val 0 = 0 := x.property.2.1

theorem form_div (x : Form) (l : Wave) : ⟪waveFreq l, x.val l⟫_ℂ = 0 := x.property.2.2.1 l

theorem form_energy (x : Form) : Summable fun l => ‖x.val l‖^2 := x.property.2.2.2.1

theorem form_diss (x : Form) : Summable fun l => weight l * ‖x.val l‖^2 := x.property.2.2.2.2

abbrev FullEnergy := lp (fun _ : Wave => Vec) 2

private theorem form_mem (x : Form) : Memℓp (E := fun _ : Wave => Vec) x.val 2 :=
  memℓp_gen (by simpa [Real.rpow_two] using form_energy x)

def lift : Form →ₗ[ℝ] FullEnergy where
  toFun x := ⟨(√2)⁻¹ • x.val, (form_mem x).const_smul _⟩
  map_add' x y := lp.ext (funext fun l => smul_add (√2)⁻¹ (x.val l) (y.val l))
  map_smul' c x := lp.ext (funext fun l => smul_comm (√2)⁻¹ c (x.val l))

theorem lift_apply (x : Form) (l : Wave) : lift x l = (√2)⁻¹ • x.val l := rfl

theorem lift_inner (x y : Form) :
    ⟪lift x, lift y⟫_ℝ = (∑' l, ⟪x.val l, y.val l⟫_ℝ) / 2 := by
  rw [lp.inner_eq_tsum, ← tsum_div_const]
  apply tsum_congr
  intro l
  rw [lift_apply, lift_apply, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    ← sq, inv_pow, sq_sqrt (by norm_num)]
  ring

theorem lift_sq (x : Form) : ‖lift x‖ ^ 2 = e3 x.val := by
  rw [← real_inner_self_eq_norm_sq, lift_inner]
  simp only [real_inner_self_eq_norm_sq, e3]

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.waveFreq_norm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.waveFreq_norm

/-- info: 'Navier.Shear.Nonlinear.Fourier.lift_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.lift_apply

/-- info: 'Navier.Shear.Nonlinear.Fourier.lift_inner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.lift_inner

/-- info: 'Navier.Shear.Nonlinear.Fourier.lift_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.lift_sq
