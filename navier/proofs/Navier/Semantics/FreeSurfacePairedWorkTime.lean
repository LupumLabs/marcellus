import Navier.Semantics.FreeSurfacePairedWorkDual

/-! Physical-time paired bounds on the same affine nonlinear Euler history.
The squared dual history's measurability is explicit. Exact witness norm
integration and the actual work/strain admissions remain separate evidence.
No sampled-time, finite-test-complement or moving-boundary inference is made. -/
namespace Navier.Semantics.FreeSurfacePairedWorkTime
open Set MeasureTheory FreeSurfaceTriadAlgebra FreeSurfaceTriadTestClosure
open FreeSurfaceTriadPolynomial FreeSurfaceWeakPeriodic FreeSurfaceWeakIntrinsicTrace
open FreeSurfaceWeakTimeWork FreeSurfacePairedWork FreeSurfacePairedWorkDual
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

def upperIntegrand (a : Coeff) (start : ℝ) (q : ℝ → SlabL2) (t : ℝ) : ℝ :=
  tensorSquared (pressureTensor (coefficients a start t) (rate a) (q t))

def dualIntegrand (a : Coeff) (start t : ℝ) : ℝ :=
  dualSquared (coefficients a start t) (rate a)

def signedAction (a : Coeff) (start : ℝ) (w : ℝ → WeakField) (t : ℝ) : ℝ :=
  action (coefficients a start t) (rate a) (w t)

def lowerIntegrand (a : Coeff) (start : ℝ) (w : ℝ → WeakField) (t : ℝ) : ℝ :=
  max 0 (2*signedAction a start w t-dissipation (w t))

def upperBudget (a : Coeff) (start duration : ℝ) (q : ℝ → SlabL2) : ℝ :=
  (1/2:ℝ)*∫ t,upperIntegrand a start q t ∂cellMeasure start duration

def dualBudget (a : Coeff) (start duration : ℝ) : ℝ :=
  (1/2:ℝ)*∫ t,dualIntegrand a start t ∂cellMeasure start duration

def lowerBudget (a : Coeff) (start duration : ℝ) (w : ℝ → WeakField) : ℝ :=
  (1/2:ℝ)*∫ t,lowerIntegrand a start w t ∂cellMeasure start duration

theorem zero_pressure_integrand (a : Coeff) (start t : ℝ) :
    upperIntegrand a start (fun _ => 0) t=
      FreeSurfaceTriadMoments.squaredWorkMajorant (coefficients a start t) (rate a) := by
  rw [upperIntegrand,pressureTensor_zero,signedTensor_squared]

/-- The old cellBudget integrates b², so the Young work budget is half of it. -/
theorem zero_pressure_budget (a : Coeff) (start duration : ℝ) (hd : 0≤duration) :
    upperBudget a start duration (fun _ => 0)=cellBudget a (rate a) duration/2 := by
  unfold upperBudget
  simp_rw [zero_pressure_integrand]
  rw [actual_majorant_integral a start duration hd]
  ring

theorem dual_integrable (a : Coeff) (start duration : ℝ)
    (measurable : AEStronglyMeasurable (dualIntegrand a start) (cellMeasure start duration)) :
    Integrable (dualIntegrand a start) (cellMeasure start duration) := by
  apply (actual_majorant_integrable a start duration).mono' measurable
  apply ae_of_all
  intro t
  change ‖dualSquared (coefficients a start t) (rate a)‖≤_
  rw [Real.norm_eq_abs,abs_of_nonneg (dualSquared_nonneg _ _)]
  simpa only [dualIntegrand,pressureTensor_zero,signedTensor_squared] using
    dualSquared_le_upper (coefficients a start t) (rate a) 0

theorem signed_action_integrable (a : Coeff) (start duration : ℝ) (w : ℝ → WeakField)
    (compatible : ∀ᵐ t ∂cellMeasure start duration, w t∈CompatibleWeakFields)
    (measurable : AEStronglyMeasurable (signedAction a start w) (cellMeasure start duration))
    (energy : Integrable (fun t => dissipation (w t)) (cellMeasure start duration)) :
    Integrable (signedAction a start w) (cellMeasure start duration) := by
  have bottom : ∀ᵐ t ∂cellMeasure start duration, HasIntrinsicZeroBottom (w t) := by
    filter_upwards [compatible] with t ht
    exact ht.1
  have workMeasurable : AEStronglyMeasurable (workAction a start w) (cellMeasure start duration) := by
    have negative := measurable.neg
    change AEStronglyMeasurable (fun t => -signedAction a start w t) (cellMeasure start duration) at negative
    change AEStronglyMeasurable (fun t => physicalWork (coefficients a start t) (rate a)
      (FreeSurfaceWeakPhysicalWork.weakJet (w t))) (cellMeasure start duration)
    simpa only [signedAction,action,neg_neg] using negative
  change Integrable (fun t => -workAction a start w t) (cellMeasure start duration)
  exact (work_integrable a start duration w bottom workMeasurable energy).neg

theorem lower_integrable (a : Coeff) (start duration : ℝ) (w : ℝ → WeakField)
    (compatible : ∀ᵐ t ∂cellMeasure start duration, w t∈CompatibleWeakFields)
    (measurable : AEStronglyMeasurable (signedAction a start w) (cellMeasure start duration))
    (energy : Integrable (fun t => dissipation (w t)) (cellMeasure start duration)) :
    Integrable (lowerIntegrand a start w) (cellMeasure start duration) := by
  have minorant := ((signed_action_integrable a start duration w compatible measurable energy).const_mul 2).sub energy
  exact (integrable_const (0:ℝ)).sup minorant

theorem paired_budgets (a : Coeff) (start duration : ℝ) (q : ℝ → SlabL2) (w : ℝ → WeakField)
    (compatible : ∀ᵐ t ∂cellMeasure start duration, w t∈CompatibleWeakFields)
    (work_measurable : AEStronglyMeasurable (signedAction a start w) (cellMeasure start duration))
    (energy : Integrable (fun t => dissipation (w t)) (cellMeasure start duration))
    (dual_measurable : AEStronglyMeasurable (dualIntegrand a start) (cellMeasure start duration))
    (upper_integrable : Integrable (upperIntegrand a start q) (cellMeasure start duration)) :
    lowerBudget a start duration w≤dualBudget a start duration ∧
      dualBudget a start duration≤upperBudget a start duration q := by
  have lowerInt := lower_integrable a start duration w compatible work_measurable energy
  have dualInt := dual_integrable a start duration dual_measurable
  have lowerBound : ∀ᵐ t ∂cellMeasure start duration,
      lowerIntegrand a start w t≤dualIntegrand a start t := by
    filter_upwards [compatible] with t ht
    exact quadratic_minorant_lower (coefficients a start t) (rate a) (w t) ht
  have upperBound : ∀ᵐ t ∂cellMeasure start duration,
      dualIntegrand a start t≤upperIntegrand a start q t :=
    ae_of_all _ (fun t => dualSquared_le_upper (coefficients a start t) (rate a) (q t))
  exact ⟨mul_le_mul_of_nonneg_left (integral_mono_ae lowerInt dualInt lowerBound) (by norm_num),
    mul_le_mul_of_nonneg_left (integral_mono_ae dualInt upper_integrable upperBound) (by norm_num)⟩

/-- This caps possible witness improvement for the fixed functional. It does
not compare two candidates or bound the actual nonlinear physical error. -/
theorem remaining_improvement_cap (a : Coeff) (start duration : ℝ)
    (q : ℝ → SlabL2) (w : ℝ → WeakField)
    (paired : lowerBudget a start duration w≤dualBudget a start duration ∧
      dualBudget a start duration≤upperBudget a start duration q) :
    0≤upperBudget a start duration q-dualBudget a start duration ∧
      upperBudget a start duration q-dualBudget a start duration≤
        upperBudget a start duration q-lowerBudget a start duration w := by
  constructor <;> linarith [paired.1,paired.2]

/-- The one-half residual insertion is the actual signed physical work. -/
theorem integrated_young (a : Coeff) (start duration : ℝ) (q : ℝ → SlabL2) (w : ℝ → WeakField)
    (compatible : ∀ᵐ t ∂cellMeasure start duration, w t∈CompatibleWeakFields)
    (work_measurable : AEStronglyMeasurable (signedAction a start w) (cellMeasure start duration))
    (energy : Integrable (fun t => dissipation (w t)) (cellMeasure start duration))
    (upper_integrable : Integrable (upperIntegrand a start q) (cellMeasure start duration)) :
    (∫ t,signedAction a start w t ∂cellMeasure start duration)≤
      (1/2:ℝ)*(∫ t,dissipation (w t) ∂cellMeasure start duration)+upperBudget a start duration q := by
  have signedInt := signed_action_integrable a start duration w compatible work_measurable energy
  have majorantInt := (energy.const_mul (1/2:ℝ)).add (upper_integrable.const_mul (1/2:ℝ))
  have bound : ∀ᵐ t ∂cellMeasure start duration, signedAction a start w t≤
      (1/2:ℝ)*dissipation (w t)+(1/2:ℝ)*upperIntegrand a start q t := by
    filter_upwards [compatible] with t ht
    have minorant := quadratic_minorant_le_upper (coefficients a start t) (rate a) (q t) (w t) ht
    have rawMinorant := (le_max_right (0:ℝ) _).trans minorant
    change 2*signedAction a start w t-dissipation (w t)≤upperIntegrand a start q t at rawMinorant
    linarith
  have result := integral_mono_ae signedInt majorantInt bound
  simpa only [Pi.add_apply,integral_add (energy.const_mul (1/2:ℝ)) (upper_integrable.const_mul (1/2:ℝ)),
    integral_const_mul,upperBudget] using result

end
end Navier.Semantics.FreeSurfacePairedWorkTime
