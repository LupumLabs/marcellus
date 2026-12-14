import Navier.FreeSurface.PiecewiseCharge.ModalBounds

/-! Original-duration physical-time meanings and kinematic sign. -/

namespace Navier.FreeSurface.PiecewiseCharge.ModalMoments

open Set Filter MeasureTheory Finset
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeTraction
open Navier.Semantics.FreeSurfaceCellCertificate
open TensorCell PhysicalModeAdapter ModalCandidate ModalBounds

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

def modeI (c : CellData) (m : Fin 3) : ℚ := ∑ p,(c.block m p).I
def modeK (c : CellData) (m : Fin 3) : ℚ := ∑ p,(c.block m p).K

theorem modeI_nonneg (c : CellData) (hc : c.Valid) (m : Fin 3) : 0≤modeI c m :=
  sum_nonneg (fun p _ => (c.block m p).I_nonneg (c.block_valid hc m p))

theorem modeK_nonneg (c : CellData) (hc : c.Valid) (m : Fin 3) : 0≤modeK c m :=
  sum_nonneg (fun p _ => (c.block m p).K_nonneg (c.block_valid hc m p))

theorem block_delta2_continuous (b : BlockData) (hp : b.physical.Positive) :
    Continuous (b.delta2 hp) := by
  have h : Continuous (fun theta =>
      (b.physical.real hp).h/(b.physical.real hp).mu *
        (‖fieldCurve b.alpha theta‖^2/4+(b.physical.real hp).Q*‖fieldCurve b.beta theta‖^2)+
      (b.physical.real hp).h/((b.physical.real hp).mu*(b.physical.real hp).q2)*
        (‖fieldCurve b.fluxA theta‖^2+‖fieldCurve b.fluxB theta‖^2/(b.physical.real hp).Q)) :=
    (continuous_const.mul (((fieldCurve_continuous b.alpha).norm.pow 2 |>.div_const 4).add
    (continuous_const.mul ((fieldCurve_continuous _).norm.pow 2)))).add
    (continuous_const.mul (((fieldCurve_continuous _).norm.pow 2).add
      (((fieldCurve_continuous _).norm.pow 2).div_const _)))
  exact h.congr (fun theta => (b.delta2_flux hp theta).symm)

theorem delta2_continuous (c : CellData) (hc : c.Valid) (m : Fin 3) :
    Continuous (ModalBounds.delta2 c hc m) := by
  unfold ModalBounds.delta2
  exact continuous_finsetSum _ (fun p _ => block_delta2_continuous _ (c.block_positive hc m p))

theorem modeI_denotes (c : CellData) (hc : c.Valid) (m : Fin 3) :
    (modeI c m : ℝ)=(c.duration : ℝ)*∫ theta in (0 : ℝ)..1,ModalBounds.delta2 c hc m theta := by
  simp only [modeI,Rat.cast_sum,ModalBounds.delta2]
  rw [intervalIntegral.integral_finsetSum]
  · rw [mul_sum]
    apply sum_congr rfl
    intro p _
    exact (c.block m p).I_denotes (c.block_positive hc m p)
  · intro p _
    exact (block_delta2_continuous _ (c.block_positive hc m p)).intervalIntegrable _ _

theorem physical_time_integral (f : ℝ → ℝ) (D start : ℝ) (hD : D≠0) :
    (∫ t in start..start+D,f ((t-start)/D))=D*∫ theta in (0 : ℝ)..1,f theta := by
  simp_rw [sub_div]
  rw [intervalIntegral.integral_comp_div_sub f hD]
  simp [add_div,hD]

theorem residual_full_charge (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (hl : Continuous (load c hc m start)) :
    (∫ t in start..start+(c.duration : ℝ),
      ‖ModalCandidate.residual c hc m start (load c hc m start) t‖^2) ≤ (modeI c m : ℝ) := by
  rw [modeI_denotes c hc m,← physical_time_integral _ _ start
    (ne_of_gt (by exact_mod_cast hc.2))]
  apply intervalIntegral.integral_mono_on (le_add_of_nonneg_right (by exact_mod_cast hc.2.le))
    (((residual_continuous c hc m start _ hl).norm.pow 2).intervalIntegrable _ _)
    (((delta2_continuous c hc m).comp (by fun_prop)).intervalIntegrable _ _)
  intro t _
  exact residual_norm_sq c hc m start t

theorem kappa_trace (b : BlockData) (theta : ℝ) :
    scalarCurve b.kappa theta=trace (K (powerValue b.c theta))-
      scalarCurve (scalarRatePowers b.duration (scalarPowers b.eta)) theta := by
  have trace_power : trace (K (powerValue b.c theta))=
      powerValue (fun i => ((∑ e,increments (b.V i) e : ℚ) : ℝ)) theta := by
    rw [← powerValue_map,← powerValue_map]
    congr 1
    funext i
    rw [← b.V_canonical i,trace_denote]
  rw [trace_power]
  simp only [scalarCurve,BlockData.kappa,Rat.cast_sub,powerValue,smul_eq_mul]
  ring

theorem discrepancy_phase (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ)
    (p : Fin 2) :
    discrepancy c hc m start t p =
      -scalarCurve (c.block m p).kappa ((t-start)/(c.duration : ℝ)) := by
  unfold discrepancy kinematicDiscrepancy
  rw [velocity_form_test,← normalVelocityTrace_inclusion,normal_test]
  simp only [PiLp.sub_apply,height_rate,traceVector]
  rw [kappa_trace]
  change _ = -(_-scalarCurve (scalarRatePowers c.duration _) _)
  ring

theorem kinematic_square (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) :
    ‖physicalKinematicInsert (point c hc) (frequency m) (discrepancy c hc m start t)‖^2=
      ∑ p,((c.block m p).physical.R : ℝ)*
        (scalarCurve (c.block m p).kappa ((t-start)/(c.duration : ℝ)))^2 := by
  rw [physicalKinematicInsert_norm,mul_pow,Real.sq_sqrt (restoringWeight_pos _ _).le,
    restoring_parameter,PiLp.norm_sq_eq_of_L2,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [discrepancy_phase]
  simp only [Real.norm_eq_abs,sq_abs,neg_sq]
  rfl

theorem kinematic_full_charge (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ) :
    (∫ t in start..start+(c.duration : ℝ),
      ‖physicalKinematicInsert (point c hc) (frequency m) (discrepancy c hc m start t)‖^2)=
        (modeK c m : ℝ) := by
  simp_rw [kinematic_square]
  change (∫ t in start..start+(c.duration : ℝ),
    (fun theta => ∑ p,((c.block m p).physical.R : ℝ)*
      (scalarCurve (c.block m p).kappa theta)^2) ((t-start)/(c.duration : ℝ))) = _
  rw [physical_time_integral (fun theta => ∑ p,((c.block m p).physical.R : ℝ)*
    (scalarCurve (c.block m p).kappa theta)^2) (c.duration : ℝ) start
      (ne_of_gt (by exact_mod_cast hc.2))]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [mul_sum,modeK,Rat.cast_sum]
    apply sum_congr rfl
    intro p _
    exact ((c.block m p).K_denotes).symm
  · intro p _
    exact (continuous_const.mul (((scalarCurve_continuous _).pow 2))).intervalIntegrable _ _

theorem surfaceVector_continuous (c : CellData) (m : Fin 3) (j : Fin 3) :
    Continuous (surfaceVector c m j) := by
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun _ => scalarCurve_continuous _))

theorem load_continuous (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ) :
    Continuous (load c hc m start) := by
  have normed : Continuous (fun t : ℝ => (t-start)/(c.duration : ℝ)) := by fun_prop
  have hn := (surfaceVector_continuous c m 0).comp normed
  have hx := (surfaceVector_continuous c m 1).comp normed
  have hy := (surfaceVector_continuous c m 2).comp normed
  unfold load tractionLoad transverseWork
  exact (((normalLoad _ _).continuous.comp hn).add
    ((longitudinalLoad _ _).continuous.comp (continuous_const.smul
      ((continuous_const.smul hx).add (continuous_const.smul hy))))).add
    ((Navier.Semantics.FreeSurfaceModeTraction.transverseLoad _ _).continuous.comp
      (continuous_const.smul ((continuous_const.smul hx).add (continuous_const.smul hy))))

end
end Navier.FreeSurface.PiecewiseCharge.ModalMoments
