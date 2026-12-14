import Navier.Stokes3Analytic.Observation.Lattice
import Navier.Stokes3Analytic.Physical

/-! Exact signed linearization of the sharp normal patch traction in the unweighted class. -/

namespace Navier.Stokes3Analytic.Observation.SharpNormal

open Bilinear Pressure Trace

set_option autoImplicit false

/-- The scalar pressure integral with the patch orientation, before its Cauchy stress sign. -/
noncomputable def orientedPressure (L : Lengths) (P : Patch) (p : Scalar) : ℂ :=
  P.sign * ∑' l, patchIntegral L P l * p l

/-- Viscous traction of the increment and both mixed pressure orders along the reference. -/
noncomputable def linearized (nu : ℝ) (L : Lengths) (P : Patch) (v e : Coeff) : ℂ :=
  viscous nu L P e P.axis - orientedPressure L P (pressure L e v) -
    orientedPressure L P (pressure L v e)

private theorem moment_sub {L : Lengths} {u v : Coeff} (hu : InH 0 L u) (hv : InH 0 L v) :
    InH 0 L (u - v) := by
  show Summable fun l => weight 0 L l * ‖kappa L l‖ * ‖(u - v) l‖
  refine (Summable.add hu hv).of_nonneg_of_le ?_ ?_
  · intro l
    exact mul_nonneg (mul_nonneg (weight_pos 0 L l).le (norm_nonneg _)) (norm_nonneg _)
  · intro l
    rw [← mul_add, Pi.sub_apply]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _)
      (mul_nonneg (weight_pos 0 L l).le (norm_nonneg _))

private theorem viscous_hasSum {nu : ℝ} {L : Lengths} (P : Patch) {e : Coeff}
    (moment : InH 0 L e) :
    HasSum (fun l => ∑ k, rowVisc nu L P P.axis l k * e l k) (viscous nu L P e P.axis) := by
  have zero : InS 0 L (0 : Scalar) := by simp [InS]
  have total : HasSum (fun l => (patchIntegral L P l • Physical.coefficient nu L P e 0 l) P.axis)
      (traction nu L P e 0 P.axis) :=
    (EuclideanSpace.proj P.axis).hasSum (Physical.traction_hasSum P moment zero)
  have identity : traction nu L P e 0 P.axis = viscous nu L P e P.axis := by
    simp [traction, pressureTraction]
  rw [identity] at total
  refine total.congr_fun fun l => ?_
  rw [contract_rowVisc]
  simp only [Physical.coefficient, Pi.zero_apply, zero_smul, sub_zero, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The true signed normal observable on the same patch and with the same prescribed pressure.
For the error `u - v`, the only term beyond the linearization is its diagonal pressure. -/
theorem physical_normal_sub {nu : ℝ} {L : Lengths} (P : Patch) {u v : Coeff} {f : Scalar}
    (fu : InX 0 L u) (fv : InX 0 L v) (hu : InH 0 L u) (hv : InH 0 L v)
    (forcing : InS 0 L f) :
    (Physical.physicalTrue nu L P u (pressure L u u + f) P.axis).re -
      (Physical.physicalTrue nu L P v (pressure L v v + f) P.axis).re =
      (linearized nu L P v (u - v)).re - (orientedPressure L P (pressure L (u - v) (u - v))).re := by
  have member := fun {a b : Coeff} (ha : InX 0 L a) (hb : InX 0 L b) =>
    (pressure_estimate le_rfl ha hb).2.1
  have fe := fu.sub fv
  have visc : (viscous nu L P u - viscous nu L P v) P.axis =
      viscous nu L P (u - v) P.axis := by
    have total : HasSum (fun l => ∑ k, rowVisc nu L P P.axis l k * (u - v) l k)
        ((viscous nu L P u - viscous nu L P v) P.axis) :=
      ((viscous_hasSum P hu).sub (viscous_hasSum P hv)).congr_fun fun l => by
        simp only [Pi.sub_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [← total.tsum_eq, (viscous_hasSum P (moment_sub hu hv)).tsum_eq]
  rw [Physical.traction_eq_physicalTrue P fu hu ((member fu fu).add forcing),
    Physical.traction_eq_physicalTrue P fv hv ((member fv fv).add forcing)]
  have split :
      traction nu L P u (pressure L u u + f) - traction nu L P v (pressure L v v + f) =
        (viscous nu L P u - viscous nu L P v) +
          ((pressureTraction L P (pressure L (u - v) (u - v)) +
            pressureTraction L P (pressure L (u - v) v)) +
            pressureTraction L P (pressure L v (u - v))) := by
    rw [traction, traction, add_sub_add_comm,
      pressureTraction_sub P ((member fu fu).add forcing) ((member fv fv).add forcing),
      add_sub_add_right_eq_sub, pressure_sub le_rfl fu fv,
      pressureTraction_add P ((member fe fe).add (member fe fv)) (member fv fe),
      pressureTraction_add P (member fe fe) (member fe fv)]
  rw [← Complex.sub_re, ← PiLp.sub_apply, split]
  simp only [PiLp.add_apply, visc, pressureTraction_apply, if_true, linearized, orientedPressure,
    Complex.add_re, Complex.neg_re, Complex.sub_re]
  ring

/-- The exact sharp row contracts to the signed linearization in the unweighted class. -/
theorem linearized_eq_pairing {nu : ℝ} {L : Lengths} (P : Patch) {v e : Coeff}
    (fv : InX 0 L v) (fe : InX 0 L e) (he : InH 0 L e) :
    linearized nu L P v e = pairing (row nu L P v P.axis) e := by
  have total := (viscous_hasSum (nu := nu) P he).add (hasSum_rowPress P fv fe P.axis)
  have value : pairing (row nu L P v P.axis) e =
      viscous nu L P e P.axis + (2 * P.sign) * ∑' x, kernel L P v e x := by
    rw [if_pos rfl] at total
    rw [pairing, ← total.tsum_eq]
    exact tsum_congr fun l => by simp only [row, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
  rw [value, linearized, orientedPressure, orientedPressure, tsum_patch_pressure P fe fv,
    tsum_patch_pressure P fv fe, tsum_kernel_comm L P v e]
  ring

/-- Leray-projected normal row in the original bilinear convention. The shifted pressure vector
can be replaced by the projection of the reference wave vector. The zero output gives zero. -/
theorem projected_row_eq {nu : ℝ} {L : Lengths} (P : Patch) {v : Coeff}
    (fv : InX 0 L v) (j : Mode) :
    leray L j (row nu L P v P.axis j) =
      (2 * P.sign * patchIntegral L P j * (Complex.I * nu) * (kappa L j P.axis : ℂ)) •
        leray L j (EuclideanSpace.single P.axis 1) +
      (2 * P.sign) • ∑' m, (patchIntegral L P (m + j) * dot L (m + j) (v m) /
        ((‖kappa L (m + j)‖ ^ 2 : ℝ) : ℂ)) • leray L j (kappaC L m) := by
  rw [row, leray_add, rowVisc, ← add_smul, smul_smul, leray_smul, rowPress, if_pos rfl,
    leray_smul, leray_tsum L j (rowPress_summable L P fv j)]
  simp only [leray_smul, leray_kappaC_add]
  congr 2
  ring

/-- The same linearization in the Hermitian convention of the terminal adjoint. -/
theorem linearized_eq_projected {nu : ℝ} {L : Lengths} (P : Patch) {v e : Coeff}
    (fv : InX 0 L v) (fe : InX 0 L e) (he : InH 0 L e)
    (solenoidal : Solenoidal L e) (mean : MeanZero e) :
    linearized nu L P v e =
      ∑' l, inner ℂ (conjugate (leray L l (row nu L P v P.axis l))) (e l) := by
  rw [linearized_eq_pairing P fv fe he, pairing]
  refine tsum_congr fun l => ?_
  by_cases zero : l = 0
  · simp [zero, show e 0 = 0 from mean]
  simp only [← contract_eq_inner, mul_comm (e l _)]
  exact (contract_leray L zero _ (solenoidal l)).symm

/-- An outward bound for the actual projected row suffices on the nonzero modes of the error
lattice. The coefficient, wave vector, reference and patch agree with `physical_normal_sub`. -/
theorem linearized_le {nu D : ℝ} {L : Lengths} {Λ : AddSubgroup Mode} (P : Patch) {v e : Coeff}
    (fv : InX 0 L v) (fe : InX 0 L e) (he : InH 0 L e)
    (solenoidal : Solenoidal L e) (mean : MeanZero e) (supported : Lattice.Supported Λ e)
    (nonneg : 0 ≤ D)
    (projected : ∀ l ∈ Λ, l ≠ 0 → ‖leray L l (row nu L P v P.axis l)‖ ≤ D) :
    ‖linearized nu L P v e‖ ≤ D * normRho 0 L e := by
  rw [linearized_eq_pairing P fv fe he]
  refine norm_pairing_le_of_supported fe solenoidal mean supported fun l hl => ?_
  rw [weight_zero, mul_one]
  by_cases zero : l = 0
  · simpa [zero, leray] using nonneg
  exact projected l hl zero

/-- Signed sharp normal traction error using one projected linear allowance and the sharper
diagonal pressure bound. The complex diagonal estimate also applies to real coefficients. -/
theorem physical_normal_error_le {nu D r : ℝ} {L : Lengths} {Λ : AddSubgroup Mode}
    (P : Patch) {u v : Coeff} {f : Scalar}
    (fu : InX 0 L u) (fv : InX 0 L v) (hu : InH 0 L u) (hv : InH 0 L v)
    (forcing : InS 0 L f) (solenoidal : Solenoidal L (u - v)) (mean : MeanZero (u - v))
    (supported : Lattice.Supported Λ (u - v)) (nonneg : 0 ≤ D)
    (projected : ∀ l ∈ Λ, l ≠ 0 → ‖leray L l (row nu L P v P.axis l)‖ ≤ D)
    (radius : normRho 0 L (u - v) ≤ r) :
    |(Physical.physicalTrue nu L P u (pressure L u u + f) P.axis).re -
      (Physical.physicalTrue nu L P v (pressure L v v + f) P.axis).re| ≤
      D * r + P.area * r ^ 2 / 2 := by
  rw [physical_normal_sub P fu fv hu hv forcing]
  have linear := ((Complex.abs_re_le_norm _).trans
    (linearized_le P fv (fu.sub fv) (moment_sub hu hv) solenoidal mean supported nonneg projected)).trans
    (mul_le_mul_of_nonneg_left radius nonneg)
  have diagonal := pressure_diag_le le_rfl (fu.sub fv) solenoidal mean
  have oriented :
      |(orientedPressure L P (pressure L (u - v) (u - v))).re| ≤
        P.area * normS 0 L (pressure L (u - v) (u - v)) := by
    have component := (PiLp.norm_apply_le (pressureTraction L P (pressure L (u - v) (u - v)))
      P.axis).trans (pressure_trace_le_normS P diagonal.1)
    rw [pressureTraction_apply, if_pos rfl, norm_neg] at component
    exact (Complex.abs_re_le_norm _).trans component
  have squared := pow_le_pow_left₀ (normRho_nonneg 0 L (u - v)) radius 2
  have quadratic := oriented.trans (mul_le_mul_of_nonneg_left
    (diagonal.2.trans (mul_le_mul_of_nonneg_left squared (by norm_num))) P.area_nonneg)
  exact (abs_sub _ _).trans ((add_le_add linear quadratic).trans_eq (by ring))

end Navier.Stokes3Analytic.Observation.SharpNormal

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.physical_normal_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.physical_normal_sub

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.linearized_eq_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.linearized_eq_pairing

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.projected_row_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.projected_row_eq

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.linearized_eq_projected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.linearized_eq_projected

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.linearized_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.linearized_le

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.physical_normal_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.physical_normal_error_le
