import Navier.Channel3.CenteredRegressionEvaluation

/-! Instantiated actual-source selectors and exact finite flux samples on
3x4x5, periodic seams, ny=1 and both distinct ny=2 cuts. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open NavierGrid3Source.cartesian.channel3.advection_layout (ChannelSide3)
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.CenteredSourceRegressions

open FaceTable CenteredSelectors CenteredCoordinates CenteredRegressionEvaluation SourceRegressions CenteredTransport

def coefficients : Axis3 → ℚ | .X => 2 | .Y => 3 | .Z => 5
def spacings : Axis3 → ℝ≥0 | .X => 2 | .Y => 3 | .Z => 5

theorem coefficients_exact (axis : Axis3) : (spacings axis : ℝ) = (coefficients axis : ℝ) := by
  cases axis <;> norm_num [spacings, coefficients]

def sample (component : Fin 3) : Faces noncubicLayout :=
  ⟨match component.val with | 0 => 16 | 1 => 73 | _ => 121, by fin_cases component <;> decide⟩

def expected (component direction : Fin 3) : Datum :=
  match component.val, direction.val with
  | 0, 0 => .interior 16 17 16 17 | 0, 1 => .interior 16 19 73 74 | 0, _ => .interior 16 28 121 122
  | 1, 0 => .interior 73 74 16 19 | 1, 1 => .interior 73 76 73 76 | 1, _ => .interior 73 82 121 124
  | _, 0 => .interior 121 122 16 28 | _, 1 => .interior 121 124 73 82 | _, _ => .interior 121 133 121 133

/-- All nine concrete returned records are checked, together with the actual
emitted call on the corresponding compact source word. -/
theorem all_nine_source (component direction : Fin 3) :
    source noncubicLayout (wordOfFin noncubicLayout.faces (sample component)) (SourceBridge.axisOf direction) true =
      ok (some (erase noncubicLayout (selected noncubicLayout noncubic_layout_admitted (sample component) (SourceBridge.axisOf direction) true))) ∧
    datum noncubicLayout (selected noncubicLayout noncubic_layout_admitted (sample component) (SourceBridge.axisOf direction) true) = expected component direction := by
  refine ⟨selected_source _ _ _ _ _, ?_⟩
  rw [selected_description]
  fin_cases component <;> fin_cases direction <;> decide

def indexField (face : Nat) : ℚ := face

def fluxSample (component direction : Fin 3) : ℚ :=
  match component.val, direction.val with
  | 0, 0 => 1089 / 4 | 0, 1 => 5145 / 4 | 0, _ => 2673
  | 1, 0 => 5145 / 4 | 1, 1 => 22201 / 4 | 1, _ => 37975 / 4
  | _, 0 => 2673 | _, 1 => 37975 / 4 | _, _ => 16129

theorem all_nine_flux_values (component direction : Fin 3) :
    CenteredFlux.boundaryValue noncubicLayout (flux noncubicLayout (lift noncubicLayout indexField))
      (cutFlux noncubicLayout (lift noncubicLayout indexField))
      (selected noncubicLayout noncubic_layout_admitted (sample component) (SourceBridge.axisOf direction) true) =
        (fluxSample component direction : ℝ) := by
  rw [flux_value_cast, (all_nine_source component direction).2]
  congr 1
  fin_cases component <;> fin_cases direction <;> norm_num [fluxValue, expected, indexField, fluxSample]

theorem noncubic_seams :
    datum noncubicLayout (selected noncubicLayout noncubic_layout_admitted ⟨59, by decide⟩ .X true) = .interior 59 57 59 57 ∧
    datum noncubicLayout (selected noncubicLayout noncubic_layout_admitted ⟨57, by decide⟩ .X false) = .interior 59 57 59 57 ∧
    datum noncubicLayout (selected noncubicLayout noncubic_layout_admitted ⟨164, by decide⟩ .Z true) = .interior 164 116 164 116 ∧
    datum noncubicLayout (selected noncubicLayout noncubic_layout_admitted ⟨104, by decide⟩ .Y true) = .normalCut true 104 ∧
    datum noncubicLayout (selected noncubicLayout noncubic_layout_admitted ⟨60, by decide⟩ .Y false) = .normalCut false 60 := by
  simp only [selected_description]
  decide

theorem thin_one_closed (face : Faces thinOne) (forward : Bool) :
    datum thinOne (selected thinOne thin_one_admitted face .Y forward) = .closedWall forward := by
  rw [selected_description]
  cases forward <;> fin_cases face <;> decide

theorem thin_one_no_normal (face : Faces thinOne) : axis thinOne thin_one_admitted face ≠ .Y := by
  rw [(block_description thinOne thin_one_admitted face).1]
  fin_cases face <;> simp [componentAt, thinOne]

/-- The same sole stored normal row has separately returned lower and upper
records; neither query is collapsed into its opposite. -/
theorem thin_two_distinct_cuts (slot : Fin 15) :
    datum thinTwo (selected thinTwo thin_two_admitted ⟨30 + slot.val, by have := slot.isLt; change 30 + slot.val < 75; omega⟩ .Y false) = .normalCut false (30 + slot.val) ∧
    datum thinTwo (selected thinTwo thin_two_admitted ⟨30 + slot.val, by have := slot.isLt; change 30 + slot.val < 75; omega⟩ .Y true) = .normalCut true (30 + slot.val) := by
  simp only [selected_description]
  fin_cases slot <;> decide

theorem source_refuses_invalid : source noncubicLayout 165#usize .Y true = ok none :=
  source_out_of_range noncubicLayout 165#usize .Y true (by decide)

end Navier.Channel3.CenteredSourceRegressions
