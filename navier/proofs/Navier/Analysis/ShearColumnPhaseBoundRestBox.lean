import Navier.Analysis.ShearColumnPhasePolynomial

/-!
# Coefficient boxes for the negative and middle amplitude intervals

The replay verifies containment in the five-decimal intervals below.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate

set_option autoImplicit false
noncomputable section

def leftLower : Term → ℝ
  | .unit => 5.02290
  | .a => 2.77387
  | .b => -0.06836
  | .aa => 0.28978
  | .bb => -0.09145
  | .ab => -0.09421
  | .dd => -0.17077
  | .cd => -0.07527
  | .cc => -0.08873
  | .add => 0.02876
  | .bdd => -0.02724
  | .acd => -0.03527
  | .bcd => -0.00444
  | .aadd => 0.01909
  | .bbdd => 0.00806
  | .abdd => -0.00013
  | .dddd => 0.01701
  | .cddd => -0.00262
  | .ccdd => 0.00812

def leftUpper : Term → ℝ
  | .unit => 5.15147
  | .a => 2.85517
  | .b => -0.04170
  | .aa => 0.30285
  | .bb => -0.08596
  | .ab => -0.08647
  | .dd => -0.15312
  | .cd => -0.06235
  | .cc => -0.08311
  | .add => 0.03456
  | .bdd => -0.02510
  | .acd => -0.03156
  | .bcd => -0.00013
  | .aadd => 0.01944
  | .bbdd => 0.00835
  | .abdd => 0.00026
  | .dddd => 0.01721
  | .cddd => -0.00245
  | .ccdd => 0.00840

def midLower : Term → ℝ
  | .unit => 1.68886
  | .a => 0.46032
  | .b => -0.04039
  | .aa => 0.17462
  | .bb => -0.10990
  | .ab => -0.12751
  | .dd => -0.21998
  | .cd => -0.05902
  | .cc => -0.10566
  | .add => -0.05804
  | .bdd => 0.00467
  | .acd => -0.03710
  | .bcd => -0.00119
  | .aadd => 0.02414
  | .bbdd => 0.00963
  | .abdd => 0.00875
  | .dddd => 0.01937
  | .cddd => -0.00189
  | .ccdd => 0.01020

def midUpper : Term → ℝ
  | .unit => 1.73056
  | .a => 0.50326
  | .b => -0.02383
  | .aa => 0.18426
  | .bb => -0.10567
  | .ab => -0.12004
  | .dd => -0.20536
  | .cd => -0.04774
  | .cc => -0.10126
  | .add => -0.05157
  | .bdd => 0.00712
  | .acd => -0.03302
  | .bcd => 0.00330
  | .aadd => 0.02452
  | .bbdd => 0.00992
  | .abdd => 0.00922
  | .dddd => 0.01955
  | .cddd => -0.00160
  | .ccdd => 0.01050

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.Certificate
