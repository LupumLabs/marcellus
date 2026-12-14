import Navier.Stokes3Analytic.Local
import Navier.Stokes3Analytic.Observation.HeatWeight
import Navier.Stokes3Analytic.Trace

/-! The heat-damped viscous observation of the nonlinear error source. -/

namespace Navier.Stokes3Analytic.Observation.HeatBilinear

open Bilinear Mild Trace

/-- The peak value of `q^p exp(-ρ*q - a*q²)`. -/
noncomputable def peakWeight (p : ℕ) (ρ a : ℝ) : ℝ :=
  let q := HeatWeight.peak p ρ a
  q ^ p * Real.exp (-ρ * q - a * q ^ 2)

theorem peakWeight_nonneg {p : ℕ} (order : 0 < p) {ρ a : ℝ} (radius : 0 < ρ) :
    0 ≤ peakWeight p ρ a :=
  mul_nonneg (pow_nonneg (HeatWeight.peak_pos (a := a) order radius).le _) (Real.exp_nonneg _)

/-- The physical multiplier divided by the analytic weight used on the inputs. -/
private noncomputable def multiplier (ρ nu lag : ℝ) (L : Lengths) (l : Mode) : ℝ :=
  (‖kappa L l‖ * heat nu lag L l) / weight ρ L l

private theorem multiplier_nonneg (ρ nu lag : ℝ) (L : Lengths) (l : Mode) :
    0 ≤ multiplier ρ nu lag L l :=
  div_nonneg (mul_nonneg (norm_nonneg _) (heat_pos nu lag L l).le) (weight_pos ρ L l).le

private theorem multiplier_eq (ρ nu lag : ℝ) (L : Lengths) (l : Mode) :
    multiplier ρ nu lag L l = ‖kappa L l‖ * Real.exp (-ρ * ‖kappa L l‖ -
      (nu * lag) * ‖kappa L l‖ ^ 2) := by
  rw [multiplier, weight, heat, mul_div_assoc, ← Real.exp_sub]
  congr 2
  ring

private theorem multiplier_le_first {ρ nu lag : ℝ} (radius : 0 < ρ) (viscosity : 0 ≤ nu)
    (time : 0 ≤ lag) (L : Lengths) (l : Mode) :
    multiplier ρ nu lag L l ≤ peakWeight 1 ρ (nu * lag) := by
  rw [multiplier_eq]
  simpa only [peakWeight, pow_one] using
    (HeatWeight.le_peak (by decide : 0 < (1 : ℕ)) radius (mul_nonneg viscosity time)
      (norm_nonneg (kappa L l)))

private theorem multiplier_le_second {ρ nu lag : ℝ} (radius : 0 < ρ) (viscosity : 0 ≤ nu)
    (time : 0 ≤ lag) (L : Lengths) (l : Mode) :
    multiplier ρ nu lag L l * ‖kappa L l‖ ≤ peakWeight 2 ρ (nu * lag) := by
  rw [multiplier_eq, mul_right_comm, ← sq]
  exact HeatWeight.le_peak (by decide : 0 < (2 : ℕ)) radius (mul_nonneg viscosity time)
    (norm_nonneg (kappa L l))

private theorem weighted_multiplier (ρ nu lag : ℝ) (L : Lengths) (z : Coeff) (l : Mode) :
    weight ρ L l * (multiplier ρ nu lag L l * ‖z l‖) =
      weight 0 L l * ‖kappa L l‖ * ‖S nu lag L z l‖ := by
  rw [norm_S, weight_zero, one_mul]
  unfold multiplier
  field_simp [(weight_pos ρ L l).ne']

/-- The derivative in `B` can be charged at the output if the first input is solenoidal. -/
theorem output_derivative {ρ nu lag : ℝ} (radius : 0 < ρ) (viscosity : 0 ≤ nu) (time : 0 ≤ lag)
    {L : Lengths} {a b : Coeff} (solenoidal : Solenoidal L a) (finite_a : InX ρ L a)
    (finite_b : InX ρ L b) :
    InH 0 L (S nu lag L (B L a b)) ∧
      H 0 L (S nu lag L (B L a b)) ≤
        peakWeight 2 ρ (nu * lag) * (normRho ρ L a * normRho ρ L b) := by
  obtain ⟨_, finite, bound⟩ := multiplier_bound radius.le solenoidal finite_a finite_b
    (multiplier_nonneg ρ nu lag L) (multiplier_le_second radius viscosity time L)
  simpa only [weighted_multiplier, InH, H] using And.intro finite bound

/-- With a first moment on the second input, its derivative stays on that input. -/
theorem input_derivative {ρ nu lag : ℝ} (radius : 0 < ρ) (viscosity : 0 ≤ nu) (time : 0 ≤ lag)
    {L : Lengths} {a b : Coeff} (finite_a : InX ρ L a) (moment_b : InH ρ L b) :
    InH 0 L (S nu lag L (B L a b)) ∧
      H 0 L (S nu lag L (B L a b)) ≤ peakWeight 1 ρ (nu * lag) * (normRho ρ L a * H ρ L b) := by
  obtain ⟨_, finite, bound⟩ := bilinear_estimate radius.le finite_a moment_b
  have majorant : Summable (fun l => peakWeight 1 ρ (nu * lag) *
      (weight ρ L l * ‖B L a b l‖)) := finite.mul_left _
  have term (l : Mode) : weight 0 L l * ‖kappa L l‖ * ‖S nu lag L (B L a b) l‖ ≤
      peakWeight 1 ρ (nu * lag) * (weight ρ L l * ‖B L a b l‖) := by
    rw [← weighted_multiplier ρ nu lag L]
    calc
      _ = multiplier ρ nu lag L l * (weight ρ L l * ‖B L a b l‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (multiplier_le_first radius viscosity time L l)
        (term_nonneg ρ L (B L a b) l)
  have member : InH 0 L (S nu lag L (B L a b)) :=
    majorant.of_nonneg_of_le (fun l => by positivity [weight_pos 0 L l]) term
  refine ⟨member, ?_⟩
  calc
    _ ≤ ∑' l, peakWeight 1 ρ (nu * lag) * (weight ρ L l * ‖B L a b l‖) :=
      Summable.tsum_le_tsum term member majorant
    _ = peakWeight 1 ρ (nu * lag) * normRho ρ L (B L a b) := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (peakWeight_nonneg (by decide) radius)

theorem moment_add {L : Lengths} {a b : Coeff} (finite_a : InH 0 L a)
    (finite_b : InH 0 L b) : InH 0 L (a + b) ∧ H 0 L (a + b) ≤ H 0 L a + H 0 L b := by
  have term (l : Mode) : weight 0 L l * ‖kappa L l‖ * ‖(a + b) l‖ ≤
      weight 0 L l * ‖kappa L l‖ * ‖a l‖ + weight 0 L l * ‖kappa L l‖ * ‖b l‖ := by
    rw [Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _)
      (mul_nonneg (weight_pos 0 L l).le (norm_nonneg _))
  have majorant := finite_a.add finite_b
  have finite : InH 0 L (a + b) :=
    majorant.of_nonneg_of_le (fun l => by positivity [weight_pos 0 L l]) term
  refine ⟨finite, ?_⟩
  unfold H
  rw [← Summable.tsum_add finite_a finite_b]
  exact Summable.tsum_le_tsum term finite majorant

private theorem S_add (nu lag : ℝ) (L : Lengths) (a b : Coeff) :
    S nu lag L (a + b) = S nu lag L a + S nu lag L b := by
  funext l
  simp only [S, Pi.add_apply, smul_add]

/-- The three nonlinear error terms after heat evolution. The estimate includes zero lag
and every Fourier output and requires only the analytic mass of the error. -/
theorem nonlinear_moment {ρ nu lag V R D : ℝ} (radius : 0 < ρ) (viscosity : 0 ≤ nu)
    (time : 0 ≤ lag) {L : Lengths} {v e : Coeff} (solenoidal_v : Solenoidal L v)
    (solenoidal_e : Solenoidal L e) (finite_v : InX ρ L v) (finite_e : InX ρ L e)
    (moment_v : InH ρ L v) (velocity : normRho ρ L v ≤ V) (error : normRho ρ L e ≤ R)
    (derivative : H ρ L v ≤ D) :
    let z := S nu lag L (B L e e + B L e v + B L v e)
    InH 0 L z ∧ H 0 L z ≤ (V + R) * R * peakWeight 2 ρ (nu * lag) +
      D * R * peakWeight 1 ρ (nu * lag) := by
  dsimp only
  rw [S_add, S_add]
  obtain ⟨finite_ee, ee⟩ := output_derivative radius viscosity time solenoidal_e finite_e finite_e
  obtain ⟨finite_ev, ev⟩ := input_derivative radius viscosity time finite_e moment_v
  obtain ⟨finite_ve, ve⟩ := output_derivative radius viscosity time solenoidal_v finite_v finite_e
  obtain ⟨finite_left, left⟩ := moment_add finite_ee finite_ev
  obtain ⟨finite_total, total⟩ := moment_add finite_left finite_ve
  refine ⟨finite_total, total.trans ?_⟩
  have error_nonneg := normRho_nonneg ρ L e
  have velocity_nonneg := normRho_nonneg ρ L v
  have moment_nonneg : 0 ≤ H ρ L v :=
    tsum_nonneg fun l => mul_nonneg (mul_nonneg (weight_pos ρ L l).le (norm_nonneg _)) (norm_nonneg _)
  have peak₁ := peakWeight_nonneg (a := nu * lag) (by decide : 0 < (1 : ℕ)) radius
  have peak₂ := peakWeight_nonneg (a := nu * lag) (by decide : 0 < (2 : ℕ)) radius
  have ee_bound := ee.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul error error error_nonneg (error_nonneg.trans error)) peak₂)
  have ev_bound := ev.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul error derivative moment_nonneg (error_nonneg.trans error)) peak₁)
  have ve_bound := ve.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul velocity error error_nonneg (velocity_nonneg.trans velocity)) peak₂)
  calc
    _ ≤ _ := add_le_add left le_rfl
    _ ≤ _ := add_le_add (add_le_add ee_bound ev_bound) ve_bound
    _ = _ := by ring

/-- The viscous observation of a solenoidal field is controlled by its physical first moment. -/
theorem viscous_le_moment {nu : ℝ} {L : Lengths} (P : Patch) {z : Coeff}
    (viscosity : 0 ≤ nu) (finite : InH 0 L z) (solenoidal : Solenoidal L z) :
    ‖viscous nu L P z‖ ≤ P.area * nu * H 0 L z := by
  rw [viscous, norm_smul, P.norm_sign, one_mul, H, ← tsum_mul_left]
  refine tsum_of_norm_bounded (finite.mul_left _).hasSum fun l => ?_
  rw [norm_smul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg viscosity, weight_zero, one_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (patch_integral_norm_le L P l) viscosity)
    (norm_shear_le L P.axis l (solenoidal l)) (norm_nonneg _) (mul_nonneg P.area_nonneg viscosity)

private theorem norm_tangents_le (axis : Fin 3) (z : EuclideanSpace ℂ (Fin 3)) :
    ‖(WithLp.toLp 2 (fun j => z (tangent axis j)) : EuclideanSpace ℂ (Fin 2))‖ ≤ ‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have h₀ := sq_nonneg ‖z 0‖
  have h₁ := sq_nonneg ‖z 1‖
  have h₂ := sq_nonneg ‖z 2‖
  fin_cases axis
  all_goals simp [tangent, Fin.sum_univ_two, Fin.sum_univ_three]
  linarith

/-- The two cyclic tangential coordinates as a contractive Euclidean map. -/
noncomputable def tangentialPart (axis : Fin 3) :
    EuclideanSpace ℂ (Fin 3) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
  ({ toFun := fun z => WithLp.toLp 2 (fun j => z (tangent axis j))
     map_add' := by intro z w; ext j; rfl
     map_smul' := by intro c z; ext j; rfl } :
    EuclideanSpace ℂ (Fin 3) →ₗ[ℝ] EuclideanSpace ℂ (Fin 2)).mkContinuous 1 (by
      intro z
      change ‖(WithLp.toLp 2 (fun j => z (tangent axis j)) : EuclideanSpace ℂ (Fin 2))‖ ≤ 1 * ‖z‖
      rw [one_mul]
      exact norm_tangents_le axis z)

theorem norm_tangentialPart_le (axis : Fin 3) (z : EuclideanSpace ℂ (Fin 3)) :
    ‖tangentialPart axis z‖ ≤ ‖z‖ :=
  norm_tangents_le axis z

/-- The full viscous observation of the heat-damped nonlinear source. -/
theorem nonlinear_viscous {ρ nu lag V R D : ℝ} (radius : 0 < ρ) (viscosity : 0 ≤ nu)
    (time : 0 ≤ lag) {L : Lengths} (P : Patch) {v e : Coeff} (solenoidal_v : Solenoidal L v)
    (solenoidal_e : Solenoidal L e) (finite_v : InX ρ L v) (finite_e : InX ρ L e)
    (moment_v : InH ρ L v) (velocity : normRho ρ L v ≤ V) (error : normRho ρ L e ≤ R)
    (derivative : H ρ L v ≤ D) :
    ‖viscous nu L P (S nu lag L (B L e e + B L e v + B L v e))‖ ≤
      P.area * nu * ((V + R) * R * peakWeight 2 ρ (nu * lag) +
        D * R * peakWeight 1 ρ (nu * lag)) := by
  obtain ⟨finite, moment⟩ := nonlinear_moment radius viscosity time solenoidal_v solenoidal_e
    finite_v finite_e moment_v velocity error derivative
  have solenoidal := S_solenoidal nu lag L
    (Local.Solenoidal.add (Local.Solenoidal.add (B_solenoidal L e e) (B_solenoidal L e v))
      (B_solenoidal L v e))
  exact (viscous_le_moment P viscosity finite solenoidal).trans
    (mul_le_mul_of_nonneg_left moment (mul_nonneg P.area_nonneg viscosity))

/-- A single Euclidean bound for both tangential coordinates of the heat-damped source. -/
theorem nonlinear_tangential {ρ nu lag V R D : ℝ} (radius : 0 < ρ) (viscosity : 0 ≤ nu)
    (time : 0 ≤ lag) {L : Lengths} (P : Patch) {v e : Coeff} (solenoidal_v : Solenoidal L v)
    (solenoidal_e : Solenoidal L e) (finite_v : InX ρ L v) (finite_e : InX ρ L e)
    (moment_v : InH ρ L v) (velocity : normRho ρ L v ≤ V) (error : normRho ρ L e ≤ R)
    (derivative : H ρ L v ≤ D) :
    ‖tangentialPart P.axis (viscous nu L P (S nu lag L (B L e e + B L e v + B L v e)))‖ ≤
      P.area * nu * ((V + R) * R * peakWeight 2 ρ (nu * lag) +
        D * R * peakWeight 1 ρ (nu * lag)) :=
  (norm_tangentialPart_le P.axis _).trans (nonlinear_viscous radius viscosity time P solenoidal_v
    solenoidal_e finite_v finite_e moment_v velocity error derivative)

end Navier.Stokes3Analytic.Observation.HeatBilinear

/-- info: 'Navier.Stokes3Analytic.Observation.HeatBilinear.output_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatBilinear.output_derivative

/-- info: 'Navier.Stokes3Analytic.Observation.HeatBilinear.input_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatBilinear.input_derivative

/-- info: 'Navier.Stokes3Analytic.Observation.HeatBilinear.nonlinear_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatBilinear.nonlinear_moment

/-- info: 'Navier.Stokes3Analytic.Observation.HeatBilinear.viscous_le_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatBilinear.viscous_le_moment

/-- info: 'Navier.Stokes3Analytic.Observation.HeatBilinear.nonlinear_viscous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatBilinear.nonlinear_viscous

/-- info: 'Navier.Stokes3Analytic.Observation.HeatBilinear.nonlinear_tangential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatBilinear.nonlinear_tangential
