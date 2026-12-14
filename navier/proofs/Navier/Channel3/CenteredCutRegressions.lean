import Navier.Channel3.CenteredSourceRegressions

/-! A source-backed divergence-free negative control: omitting the represented
normal cuts changes exact convection work from zero to 63/2. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.CenteredCutRegressions

open FaceTable CenteredSelectors CenteredCoordinates CenteredRegressionEvaluation CenteredTransport

def grid : ChannelLayout3 := ⟨triple 3#usize 3#usize 3#usize, 27#usize, 18#usize, 72#usize⟩

theorem admitted : AdmittedIntegerLayout grid := by
  apply admitted_of_counts
  all_goals norm_num [grid, triple, nx, ny, nz, component, Std.Array.make]

theorem constructor_call : ChannelLayout3.new grid.shape = ok (some grid) := by
  apply layout_constructed grid admitted
  constructor
  all_goals norm_num [grid, triple, component, Std.Array.make]
  scalar_tac

def h (x : Nat) : ℚ := if x = 0 then 1 else if x = 1 then 2 else 0
def w (x : Nat) : ℚ := if x = 2 then -2 else 1

def velocity (face : Nat) : ℚ :=
  if face < 27 then (if face / 3 % 3 = 2 then 2 else -1) * h (face % 3)
  else if face < 45 then (((face - 27) / 3 % 2 : Nat) + 1) * w ((face - 27) % 3)
  else 0

def coefficients (_ : Axis3) : ℚ := 1
def spacings (_ : Axis3) : ℝ≥0 := 1

theorem coefficients_exact (axis : Axis3) : (spacings axis : ℝ) = (coefficients axis : ℝ) := by
  norm_num [spacings, coefficients]

def interiorFluxValue (u : Nat → ℚ) : Datum → ℚ
  | .interior minus plus first second => (u first + u second) / 2 * ((u minus + u plus) / 2)
  | _ => 0

def qDropped (face : Nat) : ℚ :=
  ∑ direction : Fin 3, coefficients (SourceBridge.axisOf direction) *
    (interiorFluxValue velocity (description grid face (SourceBridge.axisOf direction) true) -
      interiorFluxValue velocity (description grid face (SourceBridge.axisOf direction) false))

noncomputable def dropped : Faces grid → ℝ :=
  CenteredFlux.gather grid admitted spacings (flux grid (lift grid velocity)) (fun _ => 0)

theorem dropped_cast (face : Faces grid) : dropped face = (qDropped face.val : ℝ) := by
  have value (boundary : Boundary grid) :
      CenteredFlux.boundaryValue grid (flux grid (lift grid velocity)) (fun _ => 0) boundary =
        (interiorFluxValue velocity (datum grid boundary) : ℝ) := by
    cases boundary <;> simp [CenteredFlux.boundaryValue, CenteredFlux.interiorValue, CenteredFlux.cutValue,
      flux, CenteredRegressionEvaluation.lift, datum, interiorFluxValue]
  simp only [dropped, CenteredFlux.gather, value, selected_description, qDropped, coefficients_exact,
    Rat.cast_sum, Rat.cast_mul, Rat.cast_sub]

theorem rational_divergence_zero (cell : Cells grid) : qDivergence grid coefficients velocity cell.val = 0 := by
  revert cell
  decide +kernel

theorem actual_divergence_zero (cell : Cells grid) :
    (FaceTable.model grid admitted spacings).divergence (lift grid velocity) cell = 0 := by
  rw [divergence_cast grid admitted spacings coefficients coefficients_exact, rational_divergence_zero]
  norm_num

theorem rational_complete_work : qWork grid velocity (qConvection grid coefficients velocity) = 0 := by
  decide +kernel

theorem rational_dropped_work : qWork grid velocity qDropped = 63 / 2 := by
  decide +kernel

/-- The divergence-free field does not permit removal of the two half-cell
normal transfers. Both numbers are independently evaluated finite sums. -/
theorem dropped_cut_counterexample :
    (∑ face, lift grid velocity face * convection grid admitted spacings (lift grid velocity) face) = 0 ∧
    (∑ face, lift grid velocity face * dropped face) = 63 / 2 := by
  constructor
  · rw [work_cast grid admitted spacings coefficients coefficients_exact, rational_complete_work]
    norm_num
  · have castWork : (∑ face, CenteredRegressionEvaluation.lift grid velocity face * dropped face) =
        (qWork grid velocity qDropped : ℝ) := by
      rw [qWork, ← Fin.sum_univ_eq_sum_range]
      simp only [dropped_cast, CenteredRegressionEvaluation.lift, Rat.cast_sum, Rat.cast_mul]
    rw [castWork]
    rw [rational_dropped_work]
    norm_num

theorem asymmetric_cut_numbers : qCutTrace grid velocity false = 9 / 2 ∧ qCutTrace grid velocity true = 18 ∧
    qComponent grid (qConvection grid coefficients velocity) .X = 0 ∧
    qComponent grid (qConvection grid coefficients velocity) .Y = 27 / 2 ∧
    qComponent grid (qConvection grid coefficients velocity) .Z = 0 := by
  decide +kernel

/-- The nonzero represented normal momentum change persists even for the
exactly divergence-free candidate. Reactions use independent V*c_y. -/
theorem asymmetric_cut_reactions :
    CenteredMomentum.reaction grid admitted spacings 1 (lift grid velocity) .Lower = 9 / 2 ∧
    CenteredMomentum.reaction grid admitted spacings 1 (lift grid velocity) .Upper = -18 ∧
    CenteredMomentum.componentSum grid admitted (convection grid admitted spacings (lift grid velocity)) .Y = 27 / 2 := by
  simp only [CenteredMomentum.reaction, cut_trace_cast, CenteredMomentum.forward,
    component_cast grid admitted spacings coefficients coefficients_exact, spacings,
    asymmetric_cut_numbers.1, asymmetric_cut_numbers.2.1, asymmetric_cut_numbers.2.2.2.1]
  norm_num

def openDivergenceVelocity (face : Nat) : ℚ :=
  if face < 30 then (if face / 3 % 2 = 0 then 1 else 2) else if face < 45 then 1 else 0

theorem open_divergence_numbers :
    qWork SourceRegressions.thinTwo openDivergenceVelocity
      (qConvection SourceRegressions.thinTwo CenteredSourceRegressions.coefficients openDivergenceVelocity) = -135 / 2 ∧
    qDivergence SourceRegressions.thinTwo CenteredSourceRegressions.coefficients openDivergenceVelocity 0 = 3 := by
  decide +kernel

/-- Arbitrary candidates retain the signed divergence work. Exact centered
energy work need not be nonnegative before the divergence constraint holds. -/
theorem divergence_term_necessary :
    (∑ face, lift SourceRegressions.thinTwo openDivergenceVelocity face *
      convection SourceRegressions.thinTwo SourceRegressions.thin_two_admitted CenteredSourceRegressions.spacings
        (lift SourceRegressions.thinTwo openDivergenceVelocity) face) = -135 / 2 ∧
    (FaceTable.model SourceRegressions.thinTwo SourceRegressions.thin_two_admitted CenteredSourceRegressions.spacings).divergence
      (lift SourceRegressions.thinTwo openDivergenceVelocity) ⟨0, by decide⟩ = 3 := by
  rw [work_cast _ _ _ _ CenteredSourceRegressions.coefficients_exact,
    divergence_cast _ _ _ _ CenteredSourceRegressions.coefficients_exact,
    open_divergence_numbers.1, open_divergence_numbers.2]
  norm_num

end Navier.Channel3.CenteredCutRegressions
