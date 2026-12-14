import Navier.Semantics.FreeSurfaceWeakTimeCauchy
import Navier.Semantics.FreeSurfaceWeakIntrinsicTrace
import Navier.Semantics.FreeSurfaceTriadCellWork

/-! Natural energy-time work on the original physical interval. Unknown fields
have the independent spatial weak derivatives and intrinsic endpoint traces.
Only the actual work action is assumed measurable; squared strain is L1 in
time. No continuity of the velocity/derivative/trace jet is assumed.
-/
namespace Navier.Semantics.FreeSurfaceWeakTimeWork
open Set MeasureTheory FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen
open FreeSurfaceTriadTestClosure FreeSurfaceTriadMoments FreeSurfaceTriadPolynomial
open FreeSurfaceWeakPeriodic FreeSurfaceWeakPhysicalWork FreeSurfaceWeakIntrinsicTrace
open FreeSurfaceWeakTimeCauchy
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

def cellMeasure (start duration : ℝ) : Measure ℝ :=
  volume.restrict (Icc start (start+duration))

instance cellMeasure_finite (start duration : ℝ) : IsFiniteMeasure (cellMeasure start duration) := by
  constructor
  rw [cellMeasure,Measure.restrict_apply_univ]
  exact isCompact_Icc.measure_lt_top

def strainEnergy (w : WeakField) : ℝ := 2*period^(-2:ℤ)*‖strainL2 (weakJet w).derivative‖^2

def workAction (a : Coeff) (start : ℝ) (w : ℝ → WeakField) (t : ℝ) : ℝ :=
  physicalWork (coefficients a start t) (rate a) (weakJet (w t))

theorem strainEnergy_nonneg (w : WeakField) : 0≤strainEnergy w :=
  mul_nonneg (mul_nonneg (by norm_num) (zpow_nonneg period_pos.le _)) (sq_nonneg _)

theorem actual_majorant_continuous (a : Coeff) (start : ℝ) :
    Continuous (fun t => squaredWorkMajorant (coefficients a start t) (rate a)) := by
  have same (t : ℝ) : coefficients a start t=affine a (rate a) 1 (t-start) := by
    funext i
    simp [coefficients,affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp_rw [same]
  exact (FreeSurfaceTriadCellWork.squaredWorkMajorant_affine_continuous a (rate a) 1).comp
    (continuous_id.sub continuous_const)

theorem actual_majorant_integrable (a : Coeff) (start duration : ℝ) :
    Integrable (fun t => squaredWorkMajorant (coefficients a start t) (rate a))
      (cellMeasure start duration) :=
  (actual_majorant_continuous a start).continuousOn.integrableOn_compact isCompact_Icc

/-- The budget is the existing exact cellBudget, with its nonlinear Euler
rate and absolute start supplied by the original definitions. -/
theorem actual_majorant_integral (a : Coeff) (start duration : ℝ) (hd : 0≤duration) :
    (∫ t,squaredWorkMajorant (coefficients a start t) (rate a) ∂cellMeasure start duration)=
      cellBudget a (rate a) duration := by
  calc
    (∫ t,squaredWorkMajorant (coefficients a start t) (rate a) ∂cellMeasure start duration) =
        duration*(∫ s in Icc (0:ℝ) 1,
          squaredWorkMajorant (coefficients a start (start+duration*s)) (rate a)) :=
      (FreeSurfaceTriadCellWork.physical_time_integral _ start duration hd).symm
    _ = cellBudget a (rate a) duration := by
      simp_rw [FreeSurfaceTriadCellWork.absolute_time_identity]
      exact cellBudget_eq_integrated_majorant a (rate a) duration

theorem work_bound_ae (a : Coeff) (start duration : ℝ) (w : ℝ → WeakField)
    (bottom : ∀ᵐ t ∂cellMeasure start duration, HasIntrinsicZeroBottom (w t)) :
    ∀ᵐ t ∂cellMeasure start duration,
      (workAction a start w t)^2≤
        squaredWorkMajorant (coefficients a start t) (rate a)*strainEnergy (w t) := by
  filter_upwards [bottom] with t ht
  simpa only [workAction,strainEnergy,squaredWorkMajorant] using
    FreeSurfaceWeakIntrinsicTrace.complete_work_bound (coefficients a start t) (rate a) (w t) ht

/-- Work integrability follows from measurable actual work and the natural
L2-in-time strain energy. Bottom admission is required only almost everywhere. -/
theorem work_integrable (a : Coeff) (start duration : ℝ) (w : ℝ → WeakField)
    (bottom : ∀ᵐ t ∂cellMeasure start duration, HasIntrinsicZeroBottom (w t))
    (work_measurable : AEStronglyMeasurable (workAction a start w) (cellMeasure start duration))
    (strain_integrable : Integrable (fun t => strainEnergy (w t)) (cellMeasure start duration)) :
    Integrable (workAction a start w) (cellMeasure start duration) :=
  (integrable_and_square_integral_le work_measurable (actual_majorant_integrable a start duration)
    strain_integrable (ae_of_all _ (fun t =>
      FreeSurfaceTriadCellWork.squaredWorkMajorant_nonneg (coefficients a start t) (rate a)))
    (ae_of_all _ (fun t => strainEnergy_nonneg (w t))) (work_bound_ae a start duration w bottom)).1

/-- Actual acceleration-plus-viscous physical work on [start,start+duration].
There is no division by duration; a zero-duration cell is included. The work
bound does not need divergence, which remains explicit in the compatible
corollary rather than being inserted as a hidden admission premise. -/
theorem nonlinear_euler_work_bound (a : Coeff) (start duration : ℝ) (hd : 0≤duration)
    (w : ℝ → WeakField)
    (bottom : ∀ᵐ t ∂cellMeasure start duration, HasIntrinsicZeroBottom (w t))
    (work_measurable : AEStronglyMeasurable (workAction a start w) (cellMeasure start duration))
    (strain_integrable : Integrable (fun t => strainEnergy (w t)) (cellMeasure start duration)) :
    (∫ t in Icc start (start+duration),
      physicalWork (coefficients a start t) (rate a) (weakJet (w t)))^2 ≤
      cellBudget a (rate a) duration*(∫ t in Icc start (start+duration),
        2*period^(-2:ℤ)*‖strainL2 (weakJet (w t)).derivative‖^2) := by
  have bound := (integrable_and_square_integral_le work_measurable
    (actual_majorant_integrable a start duration) strain_integrable
    (ae_of_all _ (fun t =>
      FreeSurfaceTriadCellWork.squaredWorkMajorant_nonneg (coefficients a start t) (rate a)))
    (ae_of_all _ (fun t => strainEnergy_nonneg (w t))) (work_bound_ae a start duration w bottom)).2
  rw [actual_majorant_integral a start duration hd] at bound
  exact bound

theorem compatible_nonlinear_euler_work_bound (a : Coeff) (start duration : ℝ) (hd : 0≤duration)
    (w : ℝ → WeakField)
    (compatible : ∀ᵐ t ∂cellMeasure start duration, w t∈CompatibleWeakFields)
    (work_measurable : AEStronglyMeasurable (workAction a start w) (cellMeasure start duration))
    (strain_integrable : Integrable (fun t => strainEnergy (w t)) (cellMeasure start duration)) :
    (∫ t in Icc start (start+duration),
      physicalWork (coefficients a start t) (rate a) (weakJet (w t)))^2 ≤
      cellBudget a (rate a) duration*(∫ t in Icc start (start+duration),
        2*period^(-2:ℤ)*‖strainL2 (weakJet (w t)).derivative‖^2) := by
  apply nonlinear_euler_work_bound a start duration hd w _ work_measurable strain_integrable
  filter_upwards [compatible] with t ht
  exact ht.1

end
end Navier.Semantics.FreeSurfaceWeakTimeWork
