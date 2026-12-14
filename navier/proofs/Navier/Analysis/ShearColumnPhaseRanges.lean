import Navier.Analysis.ShearColumnPhaseBlocks
import Navier.Analysis.ShearColumnPhaseBoundBox
import Navier.Analysis.ShearColumnPhaseBoundRestBox

/-!
# Outward bounds on all integrated polynomial coefficients
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate

open Replay Replay.Ball

set_option autoImplicit false
noncomputable section
open Set

def Trial.lower : Trial → Term → ℝ
  | .high => Certificate.lower
  | .mid => midLower
  | .left => leftLower

def Trial.upper : Trial → Term → ℝ
  | .high => Certificate.upper
  | .mid => midUpper
  | .left => leftUpper

private def ends (x : Ball) : ℤ × ℤ :=
  ((x.pos:ℤ) - x.neg - x.rad, (x.pos:ℤ) - x.neg + x.rad)

/-- Quote integer endpoints so real normalization never unfolds the grid. -/
private def limits : Trial → Term → ℤ × ℤ := by
  run_tac
    let byTerm := fun trial =>
      let pairs := terms.map fun k => Lean.toExpr (ends (result trial k))
      let ty := Lean.toTypeExpr (ℤ × ℤ)
      let motive := Lean.mkLambda `_ .default (.const ``Term []) ty
      let body := Lean.mkAppN (.const ``Term.casesOn [.succ .zero]) (#[motive, .bvar 0] ++ pairs.toArray)
      Lean.mkLambda `k .default (.const ``Term []) body
    let row := Lean.mkForall `k .default (.const ``Term []) (Lean.toTypeExpr (ℤ × ℤ))
    let motive := Lean.mkLambda `_ .default (.const ``Trial []) row
    let body := Lean.mkAppN (.const ``Trial.casesOn [.succ .zero])
      #[motive, .bvar 0, byTerm .high, byTerm .mid, byTerm .left]
    Lean.Elab.Tactic.closeMainGoalUsing `endpoints fun _ _ =>
      pure (Lean.mkLambda `trial .default (.const ``Trial []) body)

variable (trial : Trial)

private theorem checked (k : Term) : ends (result trial k) = limits trial k := by
  cases trial <;> cases k <;> decide +kernel

private theorem endpoints {x : Ball} {v : ℝ} (h : x.Holds v) :
    ((ends x).1:ℝ) ≤ scale*v ∧ (scale:ℝ)*v ≤ (ends x).2 := by
  simp only [ends, Int.cast_add, Int.cast_sub, Int.cast_natCast]
  constructor <;> linarith only [(abs_le.mp h).1, (abs_le.mp h).2]

theorem within {k : Term} {v : ℝ} (h : (cost trial k).Holds v) :
    v ∈ Icc (trial.lower k) (trial.upper k) := by
  have lo : (scale:ℝ) * trial.lower k ≤ (limits trial k).1 := by
    cases trial <;> cases k <;> norm_num [limits, Trial.lower, lower, midLower, leftLower, scale]
  have hi : ((limits trial k).2:ℝ) ≤ scale * trial.upper k := by
    cases trial <;> cases k <;> norm_num [limits, Trial.upper, upper, midUpper, leftUpper, scale]
  have e := endpoints h
  rw [cost_eq, checked] at e
  have pos : (0:ℝ) < scale := by norm_num [scale]
  exact ⟨le_of_mul_le_mul_left (lo.trans e.1) pos, le_of_mul_le_mul_left (e.2.trans hi) pos⟩

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate.within' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate.within
