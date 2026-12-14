import Navier.Semantics.FreeSurfaceSurfaceActiveBudget
import Navier.Semantics.FreeSurfaceSurfaceActiveHistory

/-! Absolute-interval complete nonlinear residual budgets on the same fixed
reference history. Restriction retains its original acceleration; no new rate
is computed, and the time change retains physical duration. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork
open Set MeasureTheory FreeSurfaceSurfaceActiveAlgebra FreeSurfaceSurfaceActiveWork
open FreeSurfaceSurfaceActiveWeak FreeSurfaceSurfaceActiveUpper FreeSurfaceSurfaceActiveBudget
open FreeSurfaceSurfaceActiveHistory FreeSurfaceWeakPeriodic FreeSurfaceWeakIntrinsicTrace
open FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

def historyMajorant (h : History) (n : Height) (s : Shear) (t : ℝ) : ℝ :=
  squaredWorkMajorant (velocityAt h t) h.rate (heightAt h t) n s
def historyAction (h : History) (n : Height) (s : Shear) (w : ℝ → WeakField) (t : ℝ) : ℝ :=
  fullAction (velocityAt h t) h.rate (heightAt h t) n s (w t)
def historyBudget (h : History) (n : Height) (s : Shear) (start duration : ℝ) : ℝ :=
  duration*unitBudget (velocityAt h start) h.rate (duration • h.rate) (heightAt h start)
    (duration • normalCoefficients (velocityAt h start))
    ((duration^2/2) • normalCoefficients h.rate) n s

theorem velocity_normalized (h : History) (start duration t : ℝ) :
    velocityAt h (start+duration*t)=velocityAt h start+t • (duration • h.rate) := by
  funext i
  simp only [velocityAt,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
theorem height_normalized (h : History) (start duration t : ℝ) :
    heightAt h (start+duration*t)=heightAt h start+
      t • (duration • normalCoefficients (velocityAt h start))+
      t^2 • ((duration^2/2) • normalCoefficients h.rate) := by
  funext j
  fin_cases j <;> simp [heightAt,normalCoefficients,velocityAt,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem history_majorant_continuous (h : History) (n : Height) (s : Shear) :
    Continuous (historyMajorant h n s) := by
  have same : historyMajorant h n s=fun t : ℝ =>
      squaredWorkMajorant (h.initial+(t-h.anchor) • h.rate) h.rate
        (h.initialHeight+(t-h.anchor) • normalCoefficients h.initial+
          (t-h.anchor)^2 • ((1/2:ℝ) • normalCoefficients h.rate)) n s := by
    funext t
    unfold historyMajorant
    have velocity : velocityAt h t=h.initial+(t-h.anchor) • h.rate := by funext i; rfl
    have height : heightAt h t=h.initialHeight+(t-h.anchor) • normalCoefficients h.initial+
        (t-h.anchor)^2 • ((1/2:ℝ) • normalCoefficients h.rate) := by
      funext j
      simp only [heightAt,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [velocity,height]
  rw [same]
  exact (actual_majorant_continuous h.initial h.rate h.rate h.initialHeight
    (normalCoefficients h.initial) ((1/2:ℝ) • normalCoefficients h.rate) n s).comp
      (continuous_id.sub continuous_const)

theorem history_majorant_nonnegative (h : History) (n : Height) (s : Shear) (t : ℝ) :
    0≤historyMajorant h n s t := FreeSurfacePairedWork.tensorSquared_nonneg _

theorem history_majorant_integral (h : History) (n : Height) (s : Shear)
    (start duration : ℝ) (hd : 0≤duration) :
    (∫ t in Icc start (start+duration),historyMajorant h n s t)=historyBudget h n s start duration := by
  calc
    _ = duration*(∫ t in Icc (0:ℝ) 1,historyMajorant h n s (start+duration*t)) :=
      (FreeSurfaceTriadCellWork.physical_time_integral _ start duration hd).symm
    _ = _ := by
      unfold historyBudget historyMajorant
      simp_rw [velocity_normalized,height_normalized]
      rw [unitBudget_meaning]

theorem historyBudget_nonnegative (h : History) (n : Height) (s : Shear)
    (start duration : ℝ) (hd : 0≤duration) : 0≤historyBudget h n s start duration := by
  rw [←history_majorant_integral h n s start duration hd]
  exact integral_nonneg (fun t => history_majorant_nonnegative h n s t)

theorem restriction_action (h : History) (n : Height) (s : Shear) (w : ℝ → WeakField) (start t : ℝ) :
    historyAction (restrict h start) n s w t=historyAction h n s w t := by
  simp only [historyAction,restrict_at,restrict_heightAt,restrict_rate]
theorem restriction_budget (h : History) (n : Height) (s : Shear) (anchor start duration : ℝ) :
    historyBudget (restrict h anchor) n s start duration=historyBudget h n s start duration := by
  simp only [historyBudget,restrict_at,restrict_heightAt,restrict_rate]

/-- The temporal premises are measurable actual residual work and integrable
strain energy. No test-jet continuity or assumed residual estimate is used. -/
theorem integrated_complete_work_bound (h : History) (n : Height) (s : Shear)
    (start duration : ℝ) (hd : 0≤duration) (w : ℝ → WeakField)
    (compatible : ∀ᵐ t ∂volume.restrict (Icc start (start+duration)),w t∈CompatibleWeakFields)
    (work_measurable : AEStronglyMeasurable (historyAction h n s w)
      (volume.restrict (Icc start (start+duration))))
    (strain_integrable : Integrable (fun t => FreeSurfacePairedWork.dissipation (w t))
      (volume.restrict (Icc start (start+duration)))) :
    Integrable (historyAction h n s w) (volume.restrict (Icc start (start+duration))) ∧
      (∫ t in Icc start (start+duration),historyAction h n s w t)^2≤
        historyBudget h n s start duration*
          (∫ t in Icc start (start+duration),FreeSurfacePairedWork.dissipation (w t)) := by
  have pointwise : ∀ᵐ t ∂volume.restrict (Icc start (start+duration)),
      (historyAction h n s w t)^2≤historyMajorant h n s t*FreeSurfacePairedWork.dissipation (w t) := by
    filter_upwards [compatible] with t ht
    exact all_test_work_bound _ _ _ _ _ _ ht
  have result := FreeSurfaceWeakTimeCauchy.integrable_and_square_integral_le work_measurable
    ((history_majorant_continuous h n s).continuousOn.integrableOn_compact isCompact_Icc)
    strain_integrable (ae_of_all _ (fun t => history_majorant_nonnegative h n s t))
    (ae_of_all _ (fun t => FreeSurfacePairedWork.dissipation_nonneg (w t))) pointwise
  rw [history_majorant_integral h n s start duration hd] at result
  exact result

end
end Navier.Semantics.FreeSurfaceSurfaceActiveTimeWork
