import Navier.Stokes3Analytic.Observation.HeatSignedCollarBounds
import Navier.Stokes3Analytic.Momentum

/-! Terminal traction with an explicit first moment and prescribed pressure.
The observed scalar is the signed axial component of `σ n`; reversing the
normal reverses this scalar. It is not the scalar `n · σ n`. -/

namespace Navier.Stokes3Analytic.Observation.HeatSignedCollarTraction

open Set MeasureTheory Bilinear Mild Local Trace Pressure Physical Momentum

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

noncomputable section

theorem inH_sub {L : Lengths} {u v : Coeff} (mu : InH 0 L u) (mv : InH 0 L v) :
    InH 0 L (u - v) := by
  refine (mu.add mv).of_nonneg_of_le (fun l => by positivity [weight_pos 0 L l]) fun l => ?_
  change weight 0 L l * ‖kappa L l‖ * ‖u l - v l‖ ≤
    weight 0 L l * ‖kappa L l‖ * ‖u l‖ + weight 0 L l * ‖kappa L l‖ * ‖v l‖
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity [weight_pos 0 L l])

theorem viscous_summable_moment {nu : ℝ} {L : Lengths} (P : Patch) {z : Coeff}
    (moment : InH 0 L z) (solenoidal : Solenoidal L z) :
    Summable (fun l => (patchIntegral L P l * (Complex.I * nu)) •
      Trace.shear L P.axis l (z l)) := by
  refine Summable.of_norm_bounded (moment.mul_left (P.area * |nu|)) fun l => ?_
  rw [norm_smul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, weight_zero, one_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (patch_integral_norm_le L P l) (abs_nonneg _))
    (norm_shear_le L P.axis l (solenoidal l)) (norm_nonneg _)
    (mul_nonneg P.area_nonneg (abs_nonneg _))

theorem viscous_sub_moment {nu : ℝ} {L : Lengths} (P : Patch) {u v : Coeff}
    (mu : InH 0 L u) (mv : InH 0 L v) (su : Solenoidal L u) (sv : Solenoidal L v) :
    viscous nu L P u - viscous nu L P v = viscous nu L P (u - v) := by
  rw [viscous, viscous, viscous, ← smul_sub,
    ← (viscous_summable_moment P mu su).tsum_sub (viscous_summable_moment P mv sv)]
  congr 1
  exact tsum_congr fun l => by rw [Pi.sub_apply, shear_sub, smul_sub]

/-- The complete viscous/cross-pressure row identity at radius zero.
The first moment supplies the actual stress trace; no positive analytic
radius or finite-support assertion about the unknown field is needed. -/
theorem traction_sub_apply_moment {nu : ℝ} {L : Lengths} (P : Patch)
    {u v : Coeff} {f : Scalar} (fu : InX 0 L u) (fv : InX 0 L v)
    (mu : InH 0 L u) (mv : InH 0 L v) (forcing : InS 0 L f)
    (su : Solenoidal L u) (sv : Solenoidal L v) (i : Fin 3) :
    (traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f)) i =
      Observation.pairing (row nu L P v i) (u - v) +
        pressureTraction L P (pressure L (u - v) (u - v)) i := by
  have fe := fu.sub fv
  have member := fun {a b : Coeff} (ha : InX 0 L a) (hb : InX 0 L b) =>
    (pressure_estimate le_rfl ha hb).2.1
  have split :
      traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f) =
        viscous nu L P (u - v) + (pressureTraction L P (pressure L (u - v) (u - v)) +
          (pressureTraction L P (pressure L (u - v) v) +
            pressureTraction L P (pressure L v (u - v)))) := by
    rw [traction, traction, add_sub_add_comm, viscous_sub_moment P mu mv su sv,
      pressureTraction_sub P ((member fu fu).add forcing) ((member fv fv).add forcing),
      add_sub_add_right_eq_sub, pressure_sub le_rfl fu fv,
      pressureTraction_add P ((member fe fe).add (member fe fv)) (member fv fe),
      pressureTraction_add P (member fe fe) (member fe fv)]
    abel
  have moment_e := inH_sub mu mv
  have visc : HasSum (fun l => ∑ k, rowVisc nu L P i l k * (u - v) l k)
      (viscous nu L P (u - v) i) := by
    simp only [contract_rowVisc]
    rw [viscous, PiLp.smul_apply, smul_eq_mul]
    exact ((EuclideanSpace.proj i).hasSum
      (viscous_summable_moment P moment_e (solenoidal_sub su sv)).hasSum).mul_left P.sign
  have cross : pressureTraction L P (pressure L (u - v) v) i +
      pressureTraction L P (pressure L v (u - v)) i =
        (if i = P.axis then 2 * P.sign else 0) * ∑' x, kernel L P v (u - v) x := by
    rw [pressureTraction_apply, pressureTraction_apply, tsum_patch_pressure P fe fv,
      tsum_patch_pressure P fv fe, tsum_kernel_comm L P v (u - v)]
    split_ifs <;> ring
  have total := visc.add (hasSum_rowPress P fv fe i)
  have pairing_eq : Observation.pairing (row nu L P v i) (u - v) =
      viscous nu L P (u - v) i +
        (if i = P.axis then 2 * P.sign else 0) * ∑' x, kernel L P v (u - v) x := by
    rw [Observation.pairing, ← total.tsum_eq]
    exact tsum_congr fun l => by
      simp only [row, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
  rw [split, PiLp.add_apply, PiLp.add_apply, PiLp.add_apply, cross, pairing_eq]
  ring

/-- The real signed axial traction of the true reconstructed Cauchy stress.
`P.sign` already occurs inside `physicalTrue`; there is no second sign. -/
def axialTraction (nu : ℝ) (L : Lengths) (P : Patch) (u : Coeff) (f : Scalar) : ℝ :=
  (physicalTrue nu L P u (pressure L u u + f) P.axis).re

theorem physical_sub_apply {nu : ℝ} {L : Lengths} (P : Patch) {u v : Coeff} {f : Scalar}
    (fu : InX 0 L u) (fv : InX 0 L v) (mu : InH 0 L u) (mv : InH 0 L v)
    (forcing : InS 0 L f) (su : Solenoidal L u) (sv : Solenoidal L v) :
    axialTraction nu L P u f - axialTraction nu L P v f =
      (Observation.pairing (row nu L P v P.axis) (u - v)).re +
        (pressureTraction L P (pressure L (u - v) (u - v)) P.axis).re := by
  unfold axialTraction
  rw [traction_eq_physicalTrue P fu mu (inS_momentum le_rfl fu forcing),
    traction_eq_physicalTrue P fv mv (inS_momentum le_rfl fv forcing)]
  simpa only [PiLp.sub_apply, Complex.sub_re, Complex.add_re] using
    congrArg Complex.re (traction_sub_apply_moment P fu fv mu mv forcing su sv P.axis)

theorem axial_error_le_of_rowMass {nu R D : ℝ} {L : Lengths} {Λ : AddSubgroup Mode}
    (P : Patch) {u v : Coeff} {f : Scalar}
    (fu : InX 0 L u) (fv : InX 0 L v) (mu : InH 0 L u) (mv : InH 0 L v)
    (forcing : InS 0 L f) (su : Solenoidal L u) (sv : Solenoidal L v)
    (mean_u : MeanZero u) (mean_v : MeanZero v)
    (hu : Lattice.Supported Λ u) (hv : Lattice.Supported Λ v)
    (radius : normRho 0 L (u - v) ≤ R)
    (finite : Summable (fun l => HeatRow.rowWeight Λ L (row nu L P v P.axis) l * ‖(u - v) l‖))
    (bound : HeatRow.rowMass Λ L (row nu L P v P.axis) (u - v) ≤ D) :
    |axialTraction nu L P u f - axialTraction nu L P v f| ≤ D + P.area * (1 / 2 * R ^ 2) := by
  rw [physical_sub_apply P fu fv mu mv forcing su sv]
  have se := solenoidal_sub su sv
  have me := meanZero_sub mean_u mean_v
  have diagonal := pressure_diag_le le_rfl (fu.sub fv) se me
  have quadratic := ((PiLp.norm_apply_le _ P.axis).trans
    (pressure_trace_le_normS P diagonal.1)).trans
      (mul_le_mul_of_nonneg_left diagonal.2 P.area_nonneg)
  have square := pow_le_pow_left₀ (normRho_nonneg 0 L (u - v)) radius 2
  exact (abs_add_le _ _).trans (add_le_add
    ((Complex.abs_re_le_norm _).trans
      ((HeatRow.norm_pairing_le_rowMass finite se me (hu.sub hv)).trans bound))
    ((Complex.abs_re_le_norm _).trans (quadratic.trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left square (by norm_num)) P.area_nonneg))))

/-- A common prescribed pressure cancels only in the difference. -/
theorem axial_difference_pressure {nu : ℝ} {L : Lengths} (P : Patch) {u v : Coeff}
    {f g : Scalar} (fu : InX 0 L u) (fv : InX 0 L v) (mu : InH 0 L u) (mv : InH 0 L v)
    (ff : InS 0 L f) (fg : InS 0 L g) (su : Solenoidal L u) (sv : Solenoidal L v) :
    axialTraction nu L P u f - axialTraction nu L P v f =
      axialTraction nu L P u g - axialTraction nu L P v g := by
  rw [physical_sub_apply P fu fv mu mv ff su sv, physical_sub_apply P fu fv mu mv fg su sv]

/-- Explicit reality contact for the observable. Reality of an unknown
solution or of its prescribed pressure is not inferred from a row bound. -/
theorem axial_stress_real {nu : ℝ} {L : Lengths} (P : Patch) {u : Coeff} {f : Scalar}
    (real_u : IsReal u) (real_f : Reality.IsRealScalar f)
    (finite : InX 0 L u) (moment : InH 0 L u) (forcing : InS 0 L f) :
    (physicalTrue nu L P u (pressure L u u + f) P.axis).im = 0 :=
  Reality.physicalTrue_real P real_u (Reality.momentum_isReal real_u real_f) finite moment
    (inS_momentum le_rfl finite forcing) P.axis

theorem axial_reverse (nu : ℝ) (L : Lengths) (P : Patch) (u : Coeff) (f : Scalar) :
    axialTraction nu L {P with positive := !P.positive} u f = -axialTraction nu L P u f := by
  have sign : ({P with positive := !P.positive} : Patch).sign = -P.sign := by
    cases h : P.positive <;> simp [Patch.sign, h]
  unfold axialTraction physicalTrue
  change ((∫ y in rectangle P, ({P with positive := !P.positive} : Patch).sign •
      stressTrue nu L u (pressure L u u + f) P.axis (embed P y)) P.axis).re = _
  rw [sign]
  simp only [neg_smul, integral_neg, PiLp.neg_apply, Complex.neg_re]

/-- The physical force corresponding to the prescribed pressure `f`.
The projected mild equation alone does not determine this pressure term. -/
def fullForce (nu : ℝ) (L : Lengths) (U : Coeff) (f : Scalar) : ℝ → Coeff :=
  fun t => Reference.Residual.forcing nu L U t + gradCoeff L f

/-- A mean-zero pressure closes the full coefficient momentum balance
exactly when it is the convection pressure plus the explicitly prescribed
pressure. This does not assert existence or smoothing of the mild path. -/
theorem prescribed_pressure_iff {nu δ : ℝ} {L : Lengths} {U : Coeff} {u : ℝ → Coeff}
    (cB : ∀ l, ContinuousOn (fun s => B L (u s) (u s) l) (Icc 0 δ))
    (evolution : ∀ t ∈ Icc 0 δ,
      u t = mild nu L U (Reference.Residual.forcing nu L U) u t)
    {t : ℝ} (inside : t ∈ Ioo 0 δ) (finite : InX 0 L (u t))
    (moment : InH 0 L (u t)) (solenoidal : Solenoidal L (u t))
    {f q : Scalar} (gauge_f : f 0 = 0) (gauge_q : q 0 = 0) :
    (∀ l, HasDerivAt (fun s => u s l)
      (((-(nu * ‖kappa L l‖ ^ 2) : ℝ) : ℂ) • u t l +
        (fullForce nu L U f t l - (convolve L (u t) (u t) l + gradCoeff L q l))) t) ↔
      q = pressure L (u t) (u t) + f := by
  have gradient_sub : gradCoeff L (q - f) = gradCoeff L q - gradCoeff L f := by
    funext l
    simp only [gradCoeff, Pi.sub_apply, mul_sub, sub_smul]
  have rate (l : Mode) :
      fullForce nu L U f t l - (convolve L (u t) (u t) l + gradCoeff L q l) =
        Reference.Residual.forcing nu L U t l -
          (convolve L (u t) (u t) l + gradCoeff L (q - f) l) := by
    rw [gradient_sub]
    simp only [fullForce, Pi.add_apply, Pi.sub_apply]
    abel
  simp_rw [rate]
  have gauge_diff : (q - f) 0 = 0 := by simp only [Pi.sub_apply, gauge_f, gauge_q, sub_self]
  have cg : ∀ l, ContinuousOn (fun s => Reference.Residual.forcing nu L U s l) (Icc 0 δ) :=
    fun _ => continuousOn_const
  have base := Momentum.pressure_is_physical (nu := nu) (δ := δ) (L := L) (u0 := U)
    (g := Reference.Residual.forcing nu L U) (u := u) (t := t) (q := q - f)
    cg cB evolution inside finite moment solenoidal gauge_diff
  exact base.trans sub_eq_iff_eq_add

end
end Navier.Stokes3Analytic.Observation.HeatSignedCollarTraction

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarTraction.traction_sub_apply_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarTraction.traction_sub_apply_moment

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarTraction.physical_sub_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarTraction.physical_sub_apply

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarTraction.axial_error_le_of_rowMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarTraction.axial_error_le_of_rowMass

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarTraction.axial_difference_pressure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarTraction.axial_difference_pressure

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarTraction.axial_stress_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarTraction.axial_stress_real

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarTraction.axial_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarTraction.axial_reverse

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarTraction.prescribed_pressure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarTraction.prescribed_pressure_iff
