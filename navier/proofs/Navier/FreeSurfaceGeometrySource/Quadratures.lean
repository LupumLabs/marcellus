import Navier.FreeSurfaceGeometrySource.Trigonometry
import Navier.FreeSurfaceGeometrySource.Expansion

/-! The actual phase readouts, widened by the checked metre/turn conversion
budget, enclose the physical normalized quadratures of the same two coordinates. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Quadratures

open free_surface.geometry Arithmetic
open Navier.FreeSurface.PhaseSource (arrayWord)

def CoordinateBound (coordinate : free_surface.phase.TurnCoordinate) (error : I128)
    (angle : ℝ) : Prop :=
  0 ≤ error.val ∧ ∃ turns : ℤ,
    |angle-((coordinate.word.val : ℝ)/18446744073709551616+(turns : ℝ))*(2*Real.pi)| * scale ≤ error.val

theorem coordinate_bound {radians : Interval} {angle : ℝ}
    {returned : free_surface.phase.TurnCoordinate × I128}
    (inside : Contains radians angle)
    (called : kernel.coordinate radians = ok (.Ok returned)) :
    CoordinateBound returned.1 returned.2 angle := Bridge.coordinate_encloses inside called

def liftInterval (interval : free_surface.phase.Q48Interval) : Interval where
  lower := core.convert.num.FromI128I64.from interval.lower
  upper := core.convert.num.FromI128I64.from interval.upper

theorem lifted_contains {interval : free_surface.phase.Q48Interval} {value : ℝ}
    (inside : Navier.Semantics.FreeSurfacePhaseEnclosure.Contains interval value) :
    Contains (liftInterval interval) value := by
  unfold Contains liftInterval
  simp only [core.convert.num.FromI128I64.from_val_eq]
  unfold Navier.Semantics.FreeSurfacePhaseEnclosure.Contains at inside
  norm_num [scale, Navier.FreeSurface.PhaseModel.scale] at inside ⊢
  constructor <;> nlinarith [inside.1, inside.2]

theorem input_formula (mode : Array I32 2#usize)
    (coordinates : Array free_surface.phase.TurnCoordinate 2#usize) :
    Navier.Semantics.FreeSurfacePhaseEnclosure.inputAngle mode coordinates =
      ((arrayWord mode 0).val : ℝ)*((arrayWord coordinates 0).word.val/18446744073709551616*(2*Real.pi))+
      ((arrayWord mode 1).val : ℝ)*((arrayWord coordinates 1).word.val/18446744073709551616*(2*Real.pi)) := by
  unfold Navier.Semantics.FreeSurfacePhaseEnclosure.inputAngle
    Navier.Semantics.FreeSurfacePhaseGeometry.dotAngle
  norm_num only [Navier.FreeSurface.PhaseModel.period]
  ring

theorem transported (mode : Array I32 2#usize)
    (coordinates : Array free_surface.phase.TurnCoordinate 2#usize)
    (errors : Array I128 2#usize) {a b : ℝ}
    (firstMode : 0 ≤ (arrayWord mode 0).val) (secondMode : 0 ≤ (arrayWord mode 1).val)
    (first : CoordinateBound (arrayWord coordinates 0) (arrayWord errors 0) a)
    (second : CoordinateBound (arrayWord coordinates 1) (arrayWord errors 1) b) :
    let physical := ((arrayWord mode 0).val : ℝ)*a+((arrayWord mode 1).val : ℝ)*b
    let represented := Navier.Semantics.FreeSurfacePhaseEnclosure.inputAngle mode coordinates
    let budget := 2*(((arrayWord mode 0).val : ℝ)*(arrayWord errors 0).val+
      ((arrayWord mode 1).val : ℝ)*(arrayWord errors 1).val)
    |Real.sqrt 2*Real.cos physical-Real.sqrt 2*Real.cos represented| * scale ≤ budget ∧
      |Real.sqrt 2*Real.sin physical-Real.sqrt 2*Real.sin represented| * scale ≤ budget := by
  obtain ⟨n, firstDistance⟩ := first.2
  obtain ⟨m, secondDistance⟩ := second.2
  let x : ℝ := (arrayWord coordinates 0).word.val/18446744073709551616*(2*Real.pi)
  let y : ℝ := (arrayWord coordinates 1).word.val/18446744073709551616*(2*Real.pi)
  have firstUnwrapped : ((arrayWord coordinates 0).word.val/18446744073709551616+(n : ℝ))*(2*Real.pi) =
      x+(n : ℝ)*(2*Real.pi) := by dsimp [x]; ring
  have secondUnwrapped : ((arrayWord coordinates 1).word.val/18446744073709551616+(m : ℝ))*(2*Real.pi) =
      y+(m : ℝ)*(2*Real.pi) := by dsimp [y]; ring
  rw [firstUnwrapped] at firstDistance
  rw [secondUnwrapped] at secondDistance
  have distances := Trigonometry.quadrature_distance
    (first := ((arrayWord mode 0).val : ℝ)) (second := ((arrayWord mode 1).val : ℝ))
    (by exact_mod_cast firstMode) (by exact_mod_cast secondMode) firstDistance secondDistance
  have periodic := Trigonometry.integer_lift (arrayWord mode 0).val (arrayWord mode 1).val n m x y
  rw [periodic.1, periodic.2] at distances
  dsimp only
  rw [input_formula]
  exact distances

theorem expanded_phase {mode : Array I32 2#usize}
    {coordinates : Array free_surface.phase.TurnCoordinate 2#usize}
    {errors : Array I128 2#usize} {a b : ℝ} {radius : I128}
    {evaluated : free_surface.phase.PhaseEnclosure} {cosine sine : Interval}
    (firstMode : 0 ≤ (arrayWord mode 0).val) (secondMode : 0 ≤ (arrayWord mode 1).val)
    (first : CoordinateBound (arrayWord coordinates 0) (arrayWord errors 0) a)
    (second : CoordinateBound (arrayWord coordinates 1) (arrayWord errors 1) b)
    (budget : 2*(((arrayWord mode 0).val : ℝ)*(arrayWord errors 0).val+
      ((arrayWord mode 1).val : ℝ)*(arrayWord errors 1).val) ≤ radius.val)
    (evaluation : free_surface.phase.evaluate mode coordinates = ok evaluated)
    (cosineCall : fixed.Enclosure.expand (liftInterval evaluated.cosine) radius = ok (.Ok cosine))
    (sineCall : fixed.Enclosure.expand (liftInterval evaluated.sine) radius = ok (.Ok sine)) :
    let physical := ((arrayWord mode 0).val : ℝ)*a+((arrayWord mode 1).val : ℝ)*b
    Contains cosine (Real.sqrt 2*Real.cos physical) ∧ Contains sine (Real.sqrt 2*Real.sin physical) := by
  obtain ⟨certified, certifiedCall, bounds⟩ := PhaseIdentity.evaluate_encloses mode coordinates
  rw [certifiedCall] at evaluation
  cases evaluation
  have cosineInside := lifted_contains bounds.cosine
  have sineInside := lifted_contains bounds.sine
  have distances := transported mode coordinates errors firstMode secondMode first second
  exact ⟨Expansion.expand_encloses cosineInside (distances.1.trans budget) cosineCall,
    Expansion.expand_encloses sineInside (distances.2.trans budget) sineCall⟩

#print axioms lifted_contains
#print axioms transported
#print axioms expanded_phase

end Navier.FreeSurfaceGeometrySource.Quadratures
