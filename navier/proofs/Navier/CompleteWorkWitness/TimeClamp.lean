import Navier.CompleteWorkWitness.TestFields

/-! The runtime lower endpoint clamps only after exact physical-time
integration. This loses possible efficiency but preserves the paired bound.
The source's raw squared-dual endpoints acquire the Young factor 1/2 here. -/
namespace Navier.CompleteWorkWitness.TimeClamp
open Set MeasureTheory Navier.Semantics
open FreeSurfaceTriadAlgebra FreeSurfaceWeakPeriodic FreeSurfaceWeakTimeWork
open FreeSurfaceWeakIntrinsicTrace
open FreeSurfacePairedWork FreeSurfacePairedWorkTime
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

def minorant (a : Coeff) (start : ℝ) (w : ℝ → WeakField) (t : ℝ) : ℝ :=
  2*signedAction a start w t-dissipation (w t)

def rawLower (a : Coeff) (start duration : ℝ) (w : ℝ → WeakField) : ℝ :=
  max 0 (∫ t,minorant a start w t ∂cellMeasure start duration)

def postIntegralLowerBudget (a : Coeff) (start duration : ℝ) (w : ℝ → WeakField) : ℝ :=
  rawLower a start duration w/2

theorem post_integral_clamp_le_pointwise (a : Coeff) (start duration : ℝ) (w : ℝ → WeakField)
    (compatible : ∀ᵐ t ∂cellMeasure start duration,w t∈CompatibleWeakFields)
    (measurable : AEStronglyMeasurable (signedAction a start w) (cellMeasure start duration))
    (energy : Integrable (fun t => dissipation (w t)) (cellMeasure start duration)) :
    postIntegralLowerBudget a start duration w≤lowerBudget a start duration w := by
  have mi : Integrable (minorant a start w) (cellMeasure start duration) :=
    ((signed_action_integrable a start duration w compatible measurable energy).const_mul 2).sub energy
  have li := lower_integrable a start duration w compatible measurable energy
  have nonnegative : 0≤∫ t,lowerIntegrand a start w t ∂cellMeasure start duration :=
    integral_nonneg (fun t => le_max_left _ _)
  have bound : (∫ t,minorant a start w t ∂cellMeasure start duration)≤
      ∫ t,lowerIntegrand a start w t ∂cellMeasure start duration :=
    integral_mono_ae mi li (ae_of_all _ (fun t => le_max_right _ _))
  have clamped := max_le nonnegative bound
  unfold postIntegralLowerBudget rawLower lowerBudget
  linarith

theorem post_integral_paired_budgets (a : Coeff) (start duration : ℝ)
    (q : ℝ → FreeSurfaceTriadTestClosure.SlabL2) (w : ℝ → WeakField)
    (compatible : ∀ᵐ t ∂cellMeasure start duration,w t∈CompatibleWeakFields)
    (measurable : AEStronglyMeasurable (signedAction a start w) (cellMeasure start duration))
    (energy : Integrable (fun t => dissipation (w t)) (cellMeasure start duration))
    (dual_measurable : AEStronglyMeasurable (dualIntegrand a start) (cellMeasure start duration))
    (upper_integrable : Integrable (upperIntegrand a start q) (cellMeasure start duration)) :
    postIntegralLowerBudget a start duration w≤dualBudget a start duration ∧
      dualBudget a start duration≤upperBudget a start duration q := by
  have paired:=paired_budgets a start duration q w compatible measurable energy dual_measurable upper_integrable
  exact ⟨(post_integral_clamp_le_pointwise a start duration w compatible measurable energy).trans paired.1,paired.2⟩

theorem raw_lower_is_twice_young (a : Coeff) (start duration : ℝ) (w : ℝ → WeakField) :
    rawLower a start duration w=2*postIntegralLowerBudget a start duration w := by
  unfold postIntegralLowerBudget
  ring

theorem raw_upper_is_twice_young (a : Coeff) (start duration : ℝ)
    (q : ℝ → FreeSurfaceTriadTestClosure.SlabL2) :
    (∫ t,upperIntegrand a start q t ∂cellMeasure start duration)=
      2*upperBudget a start duration q := by
  unfold upperBudget
  ring

end
end Navier.CompleteWorkWitness.TimeClamp
