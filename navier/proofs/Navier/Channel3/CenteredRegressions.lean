import Navier.Channel3.CenteredCutRegressions
import Navier.Channel3.CenteredWorkRegressions

/-! Final thin-channel constant control and collection of source-backed
centered regressions. No native loop, iteration or root certificate is inferred. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.CenteredRegressions

open FaceTable CenteredRegressionEvaluation CenteredSourceRegressions SourceRegressions

def constantNormal (face : Nat) : ℚ := if 30 ≤ face ∧ face < 45 then 2 else 0

theorem thin_constant_numbers :
    qCutTrace thinTwo constantNormal false = 15 ∧ qCutTrace thinTwo constantNormal true = 15 ∧
    ∀ face : Faces thinTwo, qConvection thinTwo coefficients constantNormal face.val = 0 := by
  decide +kernel

/-- Coincident stored normal slots retain two nonzero, opposite represented
reactions, while the constant candidate's entire convection is zero. -/
theorem thin_constant_control :
    CenteredTransport.convection thinTwo thin_two_admitted spacings (lift thinTwo constantNormal) = 0 ∧
    CenteredMomentum.reaction thinTwo thin_two_admitted spacings 1 (lift thinTwo constantNormal) .Lower = 45 ∧
    CenteredMomentum.reaction thinTwo thin_two_admitted spacings 1 (lift thinTwo constantNormal) .Upper = -45 := by
  constructor
  · funext face
    rw [convection_cast _ _ _ _ coefficients_exact, thin_constant_numbers.2.2]
    norm_num
  · simp only [CenteredMomentum.reaction, cut_trace_cast, CenteredMomentum.forward,
      thin_constant_numbers.1, thin_constant_numbers.2.1, spacings]
    norm_num

def rates : Axis3 → ℚ | .X => 1 / 2 | .Y => 3 / 2 | .Z => 5 / 2

theorem thin_viscous_numbers : ∀ face : Faces thinTwo,
    qViscous thinTwo rates constantNormal face.val = if 30 ≤ face.val ∧ face.val < 45 then -6 else 0 := by
  decide +kernel

/-- Zero centered convection leaves the two independent viscous wall sinks.
The directional rates differ from the inverse-spacing coefficients. -/
theorem thin_viscous_control (face : Faces thinTwo) :
    Gather.gather thinTwo thin_two_admitted Regressions.rates (lift thinTwo constantNormal) face =
      if 30 ≤ face.val ∧ face.val < 45 then -6 else 0 := by
  have same (direction : Axis3) : (Regressions.rates direction : ℝ) = (rates direction : ℝ) := by
    cases direction <;> norm_num [Regressions.rates, rates]
  rw [viscous_cast _ _ _ _ same, thin_viscous_numbers]
  split_ifs <;> norm_num

end Navier.Channel3.CenteredRegressions
