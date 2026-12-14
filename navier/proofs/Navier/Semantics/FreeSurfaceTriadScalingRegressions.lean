import Navier.Semantics.FreeSurfaceTriadScalingMoments

namespace Navier.Semantics.FreeSurfaceTriadScalingRegressions

open Navier.Semantics.FreeSurfaceTriadScaling
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

theorem cyclic_rate_order : rateNum ![2,-3,5] 7= ![-895,3090,-5546] := by
  funext i
  fin_cases i <;> decide +kernel

theorem highest_square_denominator : momentDenominator 2 4 2 4=45 := rfl

def highestOnly : Polynomial := fun t d => if t=2 ∧ d=4 then 1 else 0

/-- The time-power 4, depth-power 8 square term is retained. -/
theorem highest_square_present : squareMomentNum highestOnly=3360 := by decide +kernel

def signedCross : Polynomial := fun t d =>
  if t=0 ∧ d=0 then 1 else if t=2 ∧ d=4 then -1 else 0

theorem negative_ordered_pair :
    signedCross 0 0*signedCross 2 4*(151200/momentDenominator 0 0 2 4:ℕ)= -10080 := by
  decide +kernel

/-- Both signed cross terms and both diagonal terms contribute. -/
theorem signed_complete_square : squareMomentNum signedCross=134400 := by decide +kernel

theorem nonlinear_cross_time_two :
    sineNum ![1,1,0] 10 1 10 1 2 3 2 3= -17920000000 := by decide +kernel

theorem nonlinear_cross_component_zero :
    sineNum ![1,1,0] 10 1 10 0 2 3 2 3=35840000000 := by decide +kernel

theorem nonlinear_vertical_time_two_depth_four :
    cosineNum ![1,1,0] 10 1 10 2 2 3 2 4= -17920000000 := by decide +kernel

theorem zero_duration_budget (a : Coeff) (D dtDen : ℕ) :
    rationalBudget a D 0 dtDen=0 := by simp [rationalBudget]

end Navier.Semantics.FreeSurfaceTriadScalingRegressions
