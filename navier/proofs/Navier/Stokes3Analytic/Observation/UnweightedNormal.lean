import Navier.Stokes3Analytic.Observation.Tail
import Navier.Stokes3Analytic.Physical

/-! The unweighted endpoint bound for the normal component of true patch traction. -/

namespace Navier.Stokes3Analytic.Observation.UnweightedNormal

open Bilinear Pressure Trace

/-- The edge constant for the projected normal viscous row. -/
noncomputable def viscousConstant (nu : ℝ) (P : Patch) : ℝ :=
  4 * nu * √(P.span 0 ^ 2 + P.span 1 ^ 2)

private theorem viscous_hasSum {nu : ℝ} {L : Lengths} (P : Patch) {z : Coeff}
    (moment : InH 0 L z) :
    HasSum (fun l => ∑ k, rowVisc nu L P P.axis l k * z l k) (viscous nu L P z P.axis) := by
  have zero : InS 0 L (0 : Scalar) := by simp [InS]
  have total : HasSum (fun l => (patchIntegral L P l • Physical.coefficient nu L P z 0 l) P.axis)
      (traction nu L P z 0 P.axis) :=
    (EuclideanSpace.proj P.axis).hasSum (Physical.traction_hasSum P moment zero)
  have identity : traction nu L P z 0 P.axis = viscous nu L P z P.axis := by
    simp [traction, pressureTraction]
  rw [identity] at total
  refine total.congr_fun fun l => ?_
  rw [contract_rowVisc]
  simp only [Physical.coefficient, Pi.zero_apply, zero_smul, sub_zero, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem viscous_sub_le {nu : ℝ} {L : Lengths} (P : Patch) {u v : Coeff}
    (viscosity : 0 ≤ nu) (fu : InX 0 L u) (fv : InX 0 L v) (hu : InH 0 L u) (hv : InH 0 L v)
    (su : Solenoidal L u) (sv : Solenoidal L v) :
    ‖(viscous nu L P u - viscous nu L P v) P.axis‖ ≤ viscousConstant nu P * normRho 0 L (u - v) := by
  have total : HasSum (fun l => ∑ k, rowVisc nu L P P.axis l k * (u - v) l k)
      ((viscous nu L P u - viscous nu L P v) P.axis) :=
    ((viscous_hasSum P hu).sub (viscous_hasSum P hv)).congr_fun fun l => by
      simp only [Pi.sub_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [← total.tsum_eq, normRho, ← tsum_mul_left]
  refine tsum_of_norm_bounded ((fu.sub fv).mul_left (viscousConstant nu P)).hasSum fun l => ?_
  rw [weight_zero, one_mul]
  by_cases zero : l = 0
  · subst l
    have nonneg : 0 ≤ viscousConstant nu P := by unfold viscousConstant; positivity
    simpa [rowVisc, kappa_zero] using mul_nonneg nonneg (norm_nonneg ((u - v) 0))
  rw [← contract_leray L zero _ (solenoidal_sub su sv l)]
  exact (norm_contract_le _ _).trans (mul_le_mul_of_nonneg_right
    (norm_leray_rowVisc_normal_le L P l viscosity) (norm_nonneg _))

private theorem physical_traction_le_of {nu M r a b : ℝ} {L : Lengths} (P : Patch) {u v : Coeff}
    {f : Scalar} (viscosity : 0 ≤ nu) (fu : InX 0 L u) (fv : InX 0 L v) (hu : InH 0 L u)
    (hv : InH 0 L v) (su : Solenoidal L u) (sv : Solenoidal L v) (forcing : InS 0 L f)
    (size : normRho 0 L v ≤ M) (error : normRho 0 L (u - v) ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (pressure_bound : normS 0 L (pressure L u u - pressure L v v) ≤
      a * normRho 0 L v * normRho 0 L (u - v) + b * normRho 0 L (u - v) ^ 2) :
    ‖(Physical.physicalTrue nu L P u (pressure L u u + f) -
      Physical.physicalTrue nu L P v (pressure L v v + f)) P.axis‖ ≤
      (viscousConstant nu P + a * P.area * M) * r + b * P.area * r ^ 2 := by
  rw [Physical.traction_eq_physicalTrue P fu hu (Physical.inS_momentum le_rfl fu forcing),
    Physical.traction_eq_physicalTrue P fv hv (Physical.inS_momentum le_rfl fv forcing),
    traction, traction, add_sub_add_comm, PiLp.add_apply]
  have viscous_bound := (viscous_sub_le P viscosity fu fv hu hv su sv).trans
    (mul_le_mul_of_nonneg_left error (by unfold viscousConstant; positivity))
  have pressure_component := (PiLp.norm_apply_le _ P.axis).trans (pressure_trace_le P fu fv forcing)
  have area := P.area_nonneg
  have e_nonneg := normRho_nonneg 0 L (u - v)
  have v_nonneg := normRho_nonneg 0 L v
  have M_nonneg := v_nonneg.trans size
  have scaled : P.area * normS 0 L (pressure L u u - pressure L v v) ≤
      P.area * (a * M * r + b * r ^ 2) := by
    apply mul_le_mul_of_nonneg_left (pressure_bound.trans ?_) area
    gcongr
  calc
    _ ≤ viscousConstant nu P * r + P.area * (a * M * r + b * r ^ 2) :=
      (norm_add_le _ _).trans (add_le_add viscous_bound (pressure_component.trans scaled))
    _ = _ := by ring

/-- Normal component of the oriented Cauchy traction on the same sharp rectangle. The two
pressures share the prescribed scalar `f`. The finite first moments give the true derivatives. -/
theorem physical_traction_le {nu M r : ℝ} {L : Lengths} (P : Patch) {u v : Coeff} {f : Scalar}
    (viscosity : 0 ≤ nu) (fu : InX 0 L u) (fv : InX 0 L v) (hu : InH 0 L u) (hv : InH 0 L v)
    (su : Solenoidal L u) (sv : Solenoidal L v) (forcing : InS 0 L f)
    (size : normRho 0 L v ≤ M) (error : normRho 0 L (u - v) ≤ r) :
    ‖(Physical.physicalTrue nu L P u (pressure L u u + f) -
      Physical.physicalTrue nu L P v (pressure L v v + f)) P.axis‖ ≤
      (viscousConstant nu P + 2 * P.area * M) * r + P.area * r ^ 2 := by
  simpa only [one_mul] using physical_traction_le_of P viscosity fu fv hu hv su sv forcing size
    error (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1) (pressure_sub_le le_rfl fu fv)

/-- The real, solenoidal, mean-zero pressure estimate sharpens both pressure allowances. -/
theorem physical_traction_le_real {nu M r : ℝ} {L : Lengths} (P : Patch) {u v : Coeff} {f : Scalar}
    (viscosity : 0 ≤ nu) (fu : InX 0 L u) (fv : InX 0 L v) (hu : InH 0 L u) (hv : InH 0 L v)
    (su : Solenoidal L u) (sv : Solenoidal L v) (ru : IsReal u) (rv : IsReal v)
    (mu : MeanZero u) (mv : MeanZero v) (forcing : InS 0 L f)
    (size : normRho 0 L v ≤ M) (error : normRho 0 L (u - v) ≤ r) :
    ‖(Physical.physicalTrue nu L P u (pressure L u u + f) -
      Physical.physicalTrue nu L P v (pressure L v v + f)) P.axis‖ ≤
      (viscousConstant nu P + P.area * M) * r + P.area * r ^ 2 / 2 := by
  refine (physical_traction_le_of P viscosity fu fv hu hv su sv forcing size error
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (pressure_sub_le_real le_rfl fu fv ru rv su sv mu mv)).trans_eq ?_
  ring

end Navier.Stokes3Analytic.Observation.UnweightedNormal

/-- info: 'Navier.Stokes3Analytic.Observation.UnweightedNormal.physical_traction_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.UnweightedNormal.physical_traction_le

/-- info: 'Navier.Stokes3Analytic.Observation.UnweightedNormal.physical_traction_le_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.UnweightedNormal.physical_traction_le_real
