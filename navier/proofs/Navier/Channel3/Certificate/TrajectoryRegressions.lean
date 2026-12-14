import Navier.Channel3.Certificate.TrajectoryAlgebra
import Navier.Channel3.Certificate.BoundsRegressions
import Navier.Channel3.Certificate.WallRegressions

/-! Closed source-row controls for relative work and the repair sign. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.TrajectoryRegressions

open FaceTable PressureGraph SourceRegressions CenteredRegressionEvaluation PressureEvaluation
noncomputable section

abbrev cubicGrid := CenteredCutRegressions.grid
abbrev cubicAdmitted := CenteredCutRegressions.admitted
abbrev cubicC := CenteredCutRegressions.spacings
abbrev cubicCoefficients := CenteredCutRegressions.coefficients
abbrev cubicDirection := CenteredCutRegressions.velocity

def uniform (face : Nat) : ℚ := match componentAt cubicGrid face with | .X => 100 | _ => 0

theorem cubic_numbers :
    qWork cubicGrid cubicDirection (qConvection cubicGrid cubicCoefficients cubicDirection) = 0 ∧
    qConvection cubicGrid cubicCoefficients cubicDirection 0 = 1 ∧
    qWork cubicGrid uniform (qConvection cubicGrid cubicCoefficients cubicDirection) = 0 ∧
    qWork cubicGrid uniform (WallFinite.qPositive cubicGrid WallFinite.qRate uniform) = 2520000 := by
  decide +kernel

theorem cubic_cancellation :
    SourceSolenoidal cubicGrid cubicAdmitted cubicC (CenteredRegressionEvaluation.lift cubicGrid cubicDirection) ∧
    pair cubicGrid (CenteredRegressionEvaluation.lift cubicGrid cubicDirection)
      (CenteredTransport.convection cubicGrid cubicAdmitted cubicC (CenteredRegressionEvaluation.lift cubicGrid cubicDirection)) = 0 ∧
    CenteredTransport.convection cubicGrid cubicAdmitted cubicC (CenteredRegressionEvaluation.lift cubicGrid cubicDirection) ⟨0, by decide⟩ = 1 := by
  refine ⟨CenteredCutRegressions.actual_divergence_zero, ?_, ?_⟩
  · change (∑ face, CenteredRegressionEvaluation.lift cubicGrid cubicDirection face *
      CenteredTransport.convection cubicGrid cubicAdmitted cubicC (CenteredRegressionEvaluation.lift cubicGrid cubicDirection) face) = _
    rw [work_cast _ _ _ _ CenteredCutRegressions.coefficients_exact, cubic_numbers.1]
    norm_num
  · rw [convection_cast _ _ _ _ CenteredCutRegressions.coefficients_exact, cubic_numbers.2.1]
    norm_num

theorem zero_strain_positive_wall_work :
    H cubicGrid cubicAdmitted cubicC (CenteredRegressionEvaluation.lift cubicGrid uniform)
      (CenteredRegressionEvaluation.lift cubicGrid cubicDirection) = 0 ∧
    pair cubicGrid (CenteredRegressionEvaluation.lift cubicGrid uniform)
      (WallOperators.viscousMap cubicGrid cubicAdmitted WallFinite.rate (CenteredRegressionEvaluation.lift cubicGrid uniform)) = 2520000 := by
  constructor
  · rw [Regressions.H_cast _ _ _ _ CenteredCutRegressions.coefficients_exact, cubic_numbers.2.2.1]
    norm_num
  · simp_rw [pair, WallRegressions.positive_cast _ _ _ _ WallFinite.rate_exact]
    change (∑ face, CenteredRegressionEvaluation.lift cubicGrid uniform face *
      CenteredRegressionEvaluation.lift cubicGrid (WallFinite.qPositive cubicGrid WallFinite.qRate uniform) face) = _
    rw [PressureEvaluation.pair_cast, cubic_numbers.2.2.2]
    norm_num

def uniformComponent : Axis3 → ℝ | .X => 100 | _ => 0

theorem uniform_value (face : Faces cubicGrid) :
    CenteredRegressionEvaluation.lift cubicGrid uniform face = uniformComponent (axis cubicGrid cubicAdmitted face) := by
  rw [(block_description cubicGrid cubicAdmitted face).1]
  cases component : componentAt cubicGrid face.val <;>
    norm_num [CenteredRegressionEvaluation.lift, uniform, uniformComponent, component]

theorem uniform_links_zero (origin : Faces cubicGrid) (direction : Axis3) :
    linkMatrix cubicGrid (CenteredRegressionEvaluation.lift cubicGrid uniform)
      (CenteredSelectors.selected cubicGrid cubicAdmitted origin direction true) = 0 := by
  cases chosen : CenteredSelectors.selected cubicGrid cubicAdmitted origin direction true with
  | interior minus plus first second =>
    have components := CenteredSelectors.selected_components cubicGrid cubicAdmitted origin minus plus first second direction true chosen
    funext row column
    simp only [linkMatrix, uniform_value, components.1, components.2.1, sub_self, zero_div, zero_mul, Pi.zero_apply]
  | normalCut tag face => rfl
  | closedWall tag => rfl

theorem uniform_cuts_zero (origin : Faces cubicGrid) (forward : Bool) :
    cutMatrix cubicGrid (CenteredRegressionEvaluation.lift cubicGrid uniform)
      (CenteredSelectors.selected cubicGrid cubicAdmitted origin .Y forward) = 0 := by
  cases chosen : CenteredSelectors.selected cubicGrid cubicAdmitted origin .Y forward with
  | interior minus plus first second => rfl
  | normalCut tag face =>
    have meaning := CenteredSelectors.selected_cut_meaning cubicGrid cubicAdmitted origin face .Y forward tag chosen
    have component : axis cubicGrid cubicAdmitted face = .Y := by rw [meaning.2.1, meaning.2.2.2.1]
    funext row column
    simp only [cutMatrix, uniform_value, component, uniformComponent, zero_div, zero_mul, Pi.zero_apply]
  | closedWall tag => rfl

theorem uniform_matrix_zero :
    strainMatrix cubicGrid cubicAdmitted cubicC (CenteredRegressionEvaluation.lift cubicGrid uniform) = 0 := by
  funext row column
  simp only [strainMatrix, uniform_links_zero, uniform_cuts_zero, Pi.zero_apply,
    mul_zero, sum_const_zero, add_zero, sub_zero]

theorem uniform_penalty_zero (row : Faces cubicGrid) :
    streamingPenalty cubicGrid cubicAdmitted cubicC (CenteredRegressionEvaluation.lift cubicGrid uniform) row = 0 := by
  simp only [streamingPenalty, uniform_links_zero, uniform_matrix_zero, offMass, offPart,
    Pi.zero_apply, ite_self, abs_zero, sum_const_zero, mul_zero, sub_self]

theorem uniform_all_directions :
    streamingGamma cubicGrid cubicAdmitted cubicC (CenteredRegressionEvaluation.lift cubicGrid uniform) = 0 ∧
    ∀ e : Faces cubicGrid → ℝ, H cubicGrid cubicAdmitted cubicC (CenteredRegressionEvaluation.lift cubicGrid uniform) e = 0 := by
  constructor
  · simp only [streamingGamma, uniform_penalty_zero, Real.toNNReal_zero]
    apply le_antisymm
    · exact Finset.sup_le (by intro row _; exact le_refl 0)
    · exact bot_le
  · intro e
    rw [← strain_matrix_form, uniform_matrix_zero]
    simp only [quadratic, Pi.zero_apply, mul_zero, zero_mul, sum_const_zero]

def divergentCenter := Regressions.normalUnit
def closedDirection := Regressions.shear
def convectionDifference (face : Nat) : ℚ :=
  qConvection thinTwo coefficients (fun index => divergentCenter index + closedDirection index) face -
    qConvection thinTwo coefficients divergentCenter face

theorem divergent_numbers :
    qWork thinTwo closedDirection convectionDifference = -135 / 2 ∧
    qWork thinTwo divergentCenter (qConvection thinTwo coefficients closedDirection) = 0 ∧
    qDivergence thinTwo coefficients divergentCenter 0 = 3 ∧
    (∀ cell : Cells thinTwo, qDivergence thinTwo coefficients closedDirection cell.val = 0) := by
  decide +kernel

theorem divergent_center_misuse :
    pair thinTwo (CenteredRegressionEvaluation.lift thinTwo closedDirection)
      (CenteredTransport.convection thinTwo thin_two_admitted spacings
          (CenteredRegressionEvaluation.lift thinTwo divergentCenter + CenteredRegressionEvaluation.lift thinTwo closedDirection) -
        CenteredTransport.convection thinTwo thin_two_admitted spacings (CenteredRegressionEvaluation.lift thinTwo divergentCenter)) = -135 / 2 ∧
    H thinTwo thin_two_admitted spacings (CenteredRegressionEvaluation.lift thinTwo divergentCenter)
      (CenteredRegressionEvaluation.lift thinTwo closedDirection) = 0 ∧
    divergenceMap thinTwo thin_two_admitted spacings (CenteredRegressionEvaluation.lift thinTwo divergentCenter) ⟨0, by decide⟩ = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · have plus : CenteredRegressionEvaluation.lift thinTwo divergentCenter + CenteredRegressionEvaluation.lift thinTwo closedDirection =
      CenteredRegressionEvaluation.lift thinTwo (fun index => divergentCenter index + closedDirection index) := by
      funext face
      simp only [CenteredRegressionEvaluation.lift, Pi.add_apply, Rat.cast_add]
    rw [plus]
    simp only [pair, Pi.sub_apply]
    simp_rw [convection_cast _ _ _ _ coefficients_exact]
    simp_rw [← Rat.cast_sub]
    change (∑ face : Faces thinTwo, CenteredRegressionEvaluation.lift thinTwo closedDirection face *
      CenteredRegressionEvaluation.lift thinTwo convectionDifference face) = _
    rw [PressureEvaluation.pair_cast, divergent_numbers.1]
    norm_num
  · rw [Regressions.H_cast _ _ _ _ coefficients_exact, divergent_numbers.2.1]
    norm_num
  · change (FaceTable.model _ _ _).divergence _ _ = _
    rw [divergence_cast _ _ _ _ coefficients_exact, divergent_numbers.2.2.1]
    norm_num

abbrev repairGrid := PressureFinite.grid
abbrev repairAdmitted := PressureFinite.admitted
def pointPressure (cell : Nat) : ℚ := if cell = 0 then 1 else 0
def gradientDirection := qGradient repairGrid coefficients pointPressure

theorem repair_numbers :
    qWork repairGrid WallFinite.counter (WallFinite.qPositive repairGrid WallFinite.qRate gradientDirection) = -84 ∧
    qDivergence repairGrid coefficients gradientDirection 0 = -67 ∧
    (∀ cell : Cells repairGrid, qDivergence repairGrid coefficients WallFinite.counter cell.val = 0) := by
  decide +kernel

theorem viscous_repair_sign :
    pair repairGrid (CenteredRegressionEvaluation.lift repairGrid WallFinite.counter)
      (-WallOperators.viscousMap repairGrid repairAdmitted WallFinite.rate
        (gradientMap repairGrid repairAdmitted spacings (pressureLift repairGrid pointPressure))) = 84 ∧
    divergenceMap repairGrid repairAdmitted spacings
      (gradientMap repairGrid repairAdmitted spacings (pressureLift repairGrid pointPressure)) ⟨0, by decide⟩ = -67 := by
  have gradient : gradientMap repairGrid repairAdmitted spacings (pressureLift repairGrid pointPressure) =
      CenteredRegressionEvaluation.lift repairGrid gradientDirection := funext (gradient_cast _ _ _ _ coefficients_exact _)
  rw [gradient]
  constructor
  · rw [TrajectoryAlgebra.pair_neg_right]
    simp_rw [pair, WallRegressions.positive_cast _ _ _ _ WallFinite.rate_exact]
    change -(∑ face, CenteredRegressionEvaluation.lift repairGrid WallFinite.counter face *
      CenteredRegressionEvaluation.lift repairGrid (WallFinite.qPositive repairGrid WallFinite.qRate gradientDirection) face) = _
    rw [PressureEvaluation.pair_cast, repair_numbers.1]
    norm_num
  · change (FaceTable.model _ _ _).divergence _ _ = _
    rw [divergence_cast _ _ _ _ coefficients_exact, repair_numbers.2.1]
    norm_num

def firstMode (x : Nat) : ℚ := if x = 0 then 1 else 0
def secondMode (x : Nat) : ℚ := if x = 1 then 1 else 0

def adverseDirection (face : Nat) : ℚ :=
  let cell := tailAt cubicGrid face
  let x := cell % 3
  let y := cell / 3 % 3
  match componentAt cubicGrid face with
  | .X => if y = 0 then firstMode x else if y = 1 then secondMode x - firstMode x else -secondMode x
  | .Y => if y = 0 then -(firstMode x - firstMode ((x + 2) % 3))
    else -(secondMode x - secondMode ((x + 2) % 3))
  | .Z => 0

def adverseCenter (face : Nat) : ℚ :=
  match componentAt cubicGrid face with
  | .X => if tailAt cubicGrid face / 3 % 3 = 0 then 1 else if tailAt cubicGrid face / 3 % 3 = 2 then -1 else 0
  | _ => 0

def adverseRate (_ : Axis3) : ℝ≥0 := 1 / 100
def adverseWords (_ : Axis3) : ℚ := 1 / 100

theorem adverse_rate_exact (direction : Axis3) : (adverseRate direction : ℝ) = (adverseWords direction : ℝ) := by
  norm_num [adverseRate, adverseWords]

theorem adverse_numbers :
    (∀ cell : Cells cubicGrid, qDivergence cubicGrid cubicCoefficients adverseDirection cell.val = 0) ∧
    (∀ cell : Cells cubicGrid, qDivergence cubicGrid cubicCoefficients adverseCenter cell.val = 0) ∧
    qFaceSquared cubicGrid adverseDirection = 24 ∧
    qWork cubicGrid adverseCenter (qConvection cubicGrid cubicCoefficients adverseDirection) = 3 / 2 ∧
    qWork cubicGrid adverseDirection (WallFinite.qPositive cubicGrid adverseWords adverseDirection) = 69 / 50 ∧
    qWork cubicGrid adverseDirection (Regressions.qB cubicGrid cubicCoefficients adverseCenter adverseDirection) = 0 ∧
    qWork cubicGrid adverseDirection (Regressions.qB cubicGrid cubicCoefficients adverseDirection adverseCenter) = -3 / 2 := by
  decide +kernel

theorem adverse_source_strain :
    SourceSolenoidal cubicGrid cubicAdmitted cubicC (CenteredRegressionEvaluation.lift cubicGrid adverseDirection) ∧
    SourceSolenoidal cubicGrid cubicAdmitted cubicC (CenteredRegressionEvaluation.lift cubicGrid adverseCenter) ∧
    H cubicGrid cubicAdmitted cubicC (CenteredRegressionEvaluation.lift cubicGrid adverseCenter)
      (CenteredRegressionEvaluation.lift cubicGrid adverseDirection) = -3 / 2 ∧
    pair cubicGrid (CenteredRegressionEvaluation.lift cubicGrid adverseDirection)
      (-WallOperators.viscousMap cubicGrid cubicAdmitted adverseRate (CenteredRegressionEvaluation.lift cubicGrid adverseDirection) -
        linearPart cubicGrid cubicAdmitted cubicC (CenteredRegressionEvaluation.lift cubicGrid adverseCenter)
          (CenteredRegressionEvaluation.lift cubicGrid adverseDirection)) = 3 / 25 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro cell
    rw [divergence_cast _ _ _ _ CenteredCutRegressions.coefficients_exact, adverse_numbers.1]
    norm_num
  · intro cell
    rw [divergence_cast _ _ _ _ CenteredCutRegressions.coefficients_exact, adverse_numbers.2.1]
    norm_num
  · rw [Regressions.H_cast _ _ _ _ CenteredCutRegressions.coefficients_exact, adverse_numbers.2.2.2.1]
    norm_num
  · have viscous : pair cubicGrid (CenteredRegressionEvaluation.lift cubicGrid adverseDirection)
        (WallOperators.viscousMap cubicGrid cubicAdmitted adverseRate (CenteredRegressionEvaluation.lift cubicGrid adverseDirection)) = 69 / 50 := by
      simp_rw [pair, WallRegressions.positive_cast _ _ _ _ adverse_rate_exact]
      change (∑ face, CenteredRegressionEvaluation.lift cubicGrid adverseDirection face *
        CenteredRegressionEvaluation.lift cubicGrid (WallFinite.qPositive cubicGrid adverseWords adverseDirection) face) = _
      rw [PressureEvaluation.pair_cast, adverse_numbers.2.2.2.2.1]
      norm_num
    rw [TrajectoryAlgebra.pair_sub_right, TrajectoryAlgebra.pair_neg_right, viscous,
      linearPart, Projection.pair_add_right,
      Regressions.pair_cast _ _ _ _ CenteredCutRegressions.coefficients_exact,
      Regressions.pair_cast _ _ _ _ CenteredCutRegressions.coefficients_exact,
      adverse_numbers.2.2.2.2.2.1, adverse_numbers.2.2.2.2.2.2]
    norm_num

end
end Navier.Channel3.Certificate.TrajectoryRegressions
