import Navier.Analysis.ShearColumnPhasePolynomial

/-!
# Coefficient bounds for the centered price

The endpoints are rounded outwards to five decimal places.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate

set_option autoImplicit false
noncomputable section

def lower : Term → ℝ
  | .unit => 1.61047
  | .a => -0.04493
  | .b => -0.01475
  | .aa => 0.13670
  | .bb => -0.12153
  | .ab => -0.08423
  | .dd => -0.21143
  | .cd => -0.14166
  | .cc => -0.11343
  | .add => -0.07064
  | .bdd => 0.04394
  | .acd => -0.01838
  | .bcd => -0.00545
  | .aadd => 0.04464
  | .bbdd => 0.02108
  | .abdd => 0.02246
  | .dddd => 0.03100
  | .cddd => 0.00128
  | .ccdd => 0.02117

def upper : Term → ℝ
  | .unit => 1.64738
  | .a => -0.00335
  | .b => 0.00141
  | .aa => 0.14610
  | .bb => -0.11757
  | .ab => -0.07710
  | .dd => -0.19299
  | .cd => -0.12654
  | .cc => -0.10914
  | .add => -0.06090
  | .bdd => 0.04793
  | .acd => -0.01186
  | .bcd => 0.00069
  | .aadd => 0.04549
  | .bbdd => 0.02178
  | .abdd => 0.02353
  | .dddd => 0.03140
  | .cddd => 0.00174
  | .ccdd => 0.02188

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate
