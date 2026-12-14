import Navier.FreeSurfaceResponsePiecewisePortSource.PortCalls
import Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusMeaning

/-! The real inequalities enforced by the emitted port checker, as far as the
producer uses them. Every field is the canonical cast of a rational field of
`PortCalls.PortEvaluationMeaning`; the two roots are taken as in the base
`RadiusMeaning`. -/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewisePortSource

namespace Navier.FreeSurfaceResponsePiecewisePortSource.PortMeaning

open Navier.FreeSurfaceResponsePiecewiseChargeSource
open Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls (radiusValue radius_nonnegative)
open Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusMeaning (radiusReal radius_real_nonnegative)
open PortCalls (Corner Candidates Assessment parameterValue waveCount corner PortEvaluationMeaning)
open free_surface.response.piecewise_flow.charge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem waveCount_positive (m : Fin 3) : 0<waveCount m := by
  fin_cases m <;> norm_num [waveCount]

/-- Real form of a successful port call. `D` is the duration word, `k` the rate
word, rho, g, gamma, k0 are `parameterValue parameters` 1, 3, 4, 5. -/
structure SuccessfulPort (prior : radius.DimensionalRadius) (parameters : Array U64 6#usize)
    (durationWord : U64) (charge : ExactCellCharge) (corners : Array Corner 3#usize)
    (allowance : radius.DimensionalRadius) (candidates : Candidates) (output : Assessment) : Prop
    extends PortEvaluationMeaning prior parameters durationWord charge corners allowance candidates output where
  rate_nonnegative : 0≤radiusReal candidates.rate
  velocity_nonnegative : ∀ m,0≤radiusReal (corner corners m).velocity_response
  wave_positive : ∀ m,0<radiusReal (corner corners m).wave_number
  wave_real : ∀ m,(parameterValue parameters 5 : ℝ)^2*(waveCount m : ℝ)≤
    radiusReal (corner corners m).wave_number^2
  rate_real : ∀ m,radiusReal (corner corners m).height_response^2*radiusReal (corner corners m).wave_number≤
    4*radiusReal candidates.rate*(radiusReal candidates.rate*(parameterValue parameters 1 : ℝ)+
      radiusReal (corner corners m).velocity_response*radiusReal (corner corners m).wave_number)*
      ((parameterValue parameters 1 : ℝ)*(parameterValue parameters 3 : ℝ)+
        (parameterValue parameters 4 : ℝ)*((parameterValue parameters 5 : ℝ)^2*(waveCount m : ℝ)))
  range_real : radiusReal candidates.rate*(OriginalWords.wordRational durationWord : ℝ)≤1
  growth_real : 1+radiusReal candidates.rate*(OriginalWords.wordRational durationWord : ℝ)+
    (radiusReal candidates.rate*(OriginalWords.wordRational durationWord : ℝ))^2≤radiusReal candidates.growth
  combined_root : Real.sqrt (radiusReal prior.words^2+(OriginalWords.quotient charge.momentum : ℝ)/4)≤
    radiusReal candidates.combined_root
  kinematic_root : Real.sqrt ((OriginalWords.wordRational durationWord : ℝ)*
    (OriginalWords.quotient charge.kinematic : ℝ)/2)≤radiusReal candidates.kinematic_root
  step_real : radiusReal candidates.growth*(radiusReal candidates.combined_root+
    radiusReal candidates.kinematic_root+radiusReal allowance.words)≤radiusReal output.radius.words

theorem evaluate_port_radius_real (prior : radius.DimensionalRadius) (parameters : Array U64 6#usize)
    (durationWord : U64) (charge : ExactCellCharge) (corners : Array Corner 3#usize)
    (allowance : radius.DimensionalRadius) (candidates : Candidates) (output : Assessment)
    (actual : radius.kernel.port.evaluate_port_radius prior parameters durationWord charge corners
      allowance candidates=ok (.Ok output)) :
    SuccessfulPort prior parameters durationWord charge corners allowance candidates output := by
  have contact := PortCalls.evaluate_port_radius_successful prior parameters durationWord charge corners
    allowance candidates output actual
  have wavePositive (m : Fin 3) : 0<radiusValue (corner corners m).wave_number := by
    have lower : 0<parameterValue parameters 5^2*waveCount m :=
      mul_pos (pow_pos contact.base_positive 2) (waveCount_positive m)
    have square := lower.trans_le (contact.wave_bound m)
    exact lt_of_le_of_ne (radius_nonnegative _) (fun zero => by rw [←zero] at square; norm_num at square)
  have combinedBound : radiusReal prior.words^2+(OriginalWords.quotient charge.momentum : ℝ)/4≤
      radiusReal candidates.combined_root^2 := by
    dsimp only [radiusReal]
    exact_mod_cast contact.combined_bound
  have kinematicBound : (OriginalWords.wordRational durationWord : ℝ)*
      (OriginalWords.quotient charge.kinematic : ℝ)/2≤radiusReal candidates.kinematic_root^2 := by
    dsimp only [radiusReal]
    exact_mod_cast contact.kinematic_bound
  exact {
    toPortEvaluationMeaning := contact
    rate_nonnegative := radius_real_nonnegative _
    velocity_nonnegative := fun m => radius_real_nonnegative _
    wave_positive := fun m => by dsimp only [radiusReal]; exact_mod_cast wavePositive m
    wave_real := fun m => by dsimp only [radiusReal]; exact_mod_cast contact.wave_bound m
    rate_real := fun m => by dsimp only [radiusReal]; exact_mod_cast contact.rate_bound m
    range_real := by dsimp only [radiusReal]; exact_mod_cast contact.growth_range
    growth_real := by dsimp only [radiusReal]; exact_mod_cast contact.growth_bound
    combined_root := Real.sqrt_le_iff.mpr ⟨radius_real_nonnegative _,combinedBound⟩
    kinematic_root := Real.sqrt_le_iff.mpr ⟨radius_real_nonnegative _,kinematicBound⟩
    step_real := by
      rw [contact.returned_words]
      dsimp only [radiusReal]
      exact_mod_cast contact.step_bound
  }

end
end Navier.FreeSurfaceResponsePiecewisePortSource.PortMeaning
