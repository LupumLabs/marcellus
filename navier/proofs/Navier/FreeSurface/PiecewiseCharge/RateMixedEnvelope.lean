import Navier.FreeSurface.PiecewiseCharge.RateEnvelope
import Navier.FreeSurface.PiecewiseMixedCharge.SplitEnvelope

/-! Mixed rate cell bound. The state split of a rate block vanishes, so the
mixed rate charge is the split cell bound of the rate cell with the row
D⁻¹ d/dθ of the state split, not the state split of the rate cell. -/

namespace Navier.FreeSurface.PiecewiseCharge.RateMixedEnvelope

open Set Filter MeasureTheory Finset
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeWeakEnergy
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open Navier.FreeSurface.PiecewiseMixedCharge
open TensorCell ModalCandidate EnergyHistory RateEnvelope

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

/-- The state split of a rate block is zero: its height has no curvature. -/
theorem betaEta_rate (b : BlockData) : betaEta b.rate=0 := by
  change scalarPowers (rateNodes b.duration b.eta) 2=0
  rw [scalarPowers_rate]
  rfl

theorem lambdaPowers_rate (b : BlockData) : lambdaPowers b.rate=0 := by
  funext i
  simp [lambdaPowers,betaEta_rate]

/-- The mixed rate row: D⁻¹ d/dθ of the state split, per mode and phase. -/
def rateRow (c : CellData) : Split.Row :=
  fun m p => scalarRatePowers c.duration (lambdaPowers (c.block m p))

/-- The row is the physical time derivative of the state split. -/
theorem rateRow_curve (c : CellData) (m : Fin 3) (p : Fin 2) (theta : ℝ) :
    scalarCurve (rateRow c m p) theta=
      powerRate (c.duration : ℝ) (fun i => (lambdaPowers (c.block m p) i : ℝ)) theta :=
  scalar_rate_curve _ _ _

theorem rateRow_hasDerivAt (c : CellData) (m : Fin 3) (p : Fin 2) (start t : ℝ) :
    HasDerivAt (fun s => scalarCurve (lambdaPowers (c.block m p)) ((s-start)/(c.duration : ℝ)))
      (scalarCurve (rateRow c m p) ((t-start)/(c.duration : ℝ))) t := by
  rw [rateRow_curve]
  exact physical_derivative (fun i => (lambdaPowers (c.block m p) i : ℝ)) start _ t

/-- The mixed rate flux is the physical time derivative of the state mixed flux. -/
theorem rate_alphaSplit_curve (b : BlockData) (hp : b.physical.Positive) (theta : ℝ) :
    fieldCurve (Split.alphaSplit b.rate (scalarRatePowers b.duration (lambdaPowers b))) theta=
      powerRate (b.duration : ℝ) (fun i => denote (alphaMix b i)) theta := by
  rw [Split.alphaSplit_field,b.rate_alpha_curve hp,scalar_rate_curve]
  simp only [alphaMix,denote_sub,denote_constant,powerRate]
  module

theorem rate_lambda_moment (b : BlockData) :
    scalarTimeMoment (scalarRatePowers b.duration (lambdaPowers b))=
      (4/9)*(b.physical.R*betaEta b)^2/b.duration^2 := by
  rw [lambdaPowers_values]
  simp only [scalarTimeMoment,scalarRatePowers,Fin.sum_univ_three,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    Fin.val_zero,Fin.val_one,Fin.val_two]
  ring

/-- Closed J of a rate block: K_rate plus the kinetic row term. -/
theorem rate_splitJ_closed (b : BlockData) (hD : b.duration≠0) :
    Split.splitJ b.rate (scalarRatePowers b.duration (lambdaPowers b))=
      b.rate.K+(4/9)*Cbar2 b*(b.physical.R*betaEta b)^2/b.duration := by
  unfold Split.splitJ BlockData.K
  rw [rate_lambda_moment]
  change b.duration*(Cbar2 b*((4/9)*(b.physical.R*betaEta b)^2/b.duration^2)+
    b.physical.R*scalarTimeMoment b.rate.kappa)=
    b.duration*b.physical.R*scalarTimeMoment b.rate.kappa+_
  field_simp
  ring

theorem rate_cellJ_closed (c : CellData) (hc : c.Valid) :
    Split.cellJSplit c.rate (rateRow c)=c.rate.K+(4/9)/c.duration*∑ m,∑ p,
      Cbar2 (c.block m p)*((c.block m p).physical.R*betaEta (c.block m p))^2 := by
  have hD : c.duration≠0 := ne_of_gt hc.2
  simp only [Split.cellJSplit,Split.modeJSplit,CellData.K,c.block_rate,rateRow]
  rw [mul_sum]
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro p _
  have h := rate_splitJ_closed (c.block m p) hD
  rw [block_duration] at h
  rw [h]
  ring

/-- Mixed rate cell bound, under the same continuum premise as the baseline. -/
theorem mixed_rate_cell_bound (c : CellData) (hc : c.Valid) (start : ℝ)
    (v : (m : Fin 3) → ℝ → W (point c hc) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m))
    (hv : ∀ m,MemLp (v m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : ∀ m,HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) (v m)
      (evolutionRhs _ _ (rateLoad c hc m start) (v m)))
    (hU : ∀ m,ContinuousOn (U m) (Icc start (start+(c.duration : ℝ))))
    (aeU : ∀ m,U m =ᵐ[timeMeasure start (start+(c.duration : ℝ))]
      fun t => stateInclusion _ _ (v m t))
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    rateErrorRoot c hc start U t ≤
      radiusStep (rateErrorRoot c hc start U start) (Split.cellISplit c.rate (rateRow c) : ℝ)
        (Split.cellJSplit c.rate (rateRow c) : ℝ) (c.duration : ℝ) :=
  Split.split_cell_bound c.rate (rateValid c hc) (rateRow c) start v U hv weak hU aeU t ht

theorem mixed_rate_outward_cell_bound (c : CellData) (hc : c.Valid) (start : ℝ)
    (v : (m : Fin 3) → ℝ → W (point c hc) (frequency m))
    (U : (m : Fin 3) → ℝ → X (point c hc) (frequency m))
    (hv : ∀ m,MemLp (v m) 2 (timeMeasure start (start+(c.duration : ℝ))))
    (weak : ∀ m,HasWeakTimeDerivative _ _ start (start+(c.duration : ℝ)) (v m)
      (evolutionRhs _ _ (rateLoad c hc m start) (v m)))
    (hU : ∀ m,ContinuousOn (U m) (Icc start (start+(c.duration : ℝ))))
    (aeU : ∀ m,U m =ᵐ[timeMeasure start (start+(c.duration : ℝ))]
      fun t => stateInclusion _ _ (v m t))
    (X A B : ℝ) (hX : rateErrorRoot c hc start U start≤X)
    (hA : Real.sqrt (X^2+(Split.cellISplit c.rate (rateRow c) : ℝ)/4)≤A)
    (hB : Real.sqrt ((c.duration : ℝ)*(Split.cellJSplit c.rate (rateRow c) : ℝ)/2)≤B)
    (t : ℝ) (ht : t ∈ Icc start (start+(c.duration : ℝ))) :
    rateErrorRoot c hc start U t≤A+B :=
  Split.split_outward_cell_bound c.rate (rateValid c hc) (rateRow c) start v U hv weak hU aeU
    X A B (A+B) (A+B) hX hA hB le_rfl le_rfl t ht

end
end Navier.FreeSurface.PiecewiseCharge.RateMixedEnvelope
