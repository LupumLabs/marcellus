import Navier.HomPolyCapture.Meaning.ShearQuartic
import Navier.HomPolyCapture.Meaning.ShearCrossover
import Navier.HomPolyCapture.Meaning.ShearRetiming
import Navier.HomPolyCapture.Meaning.ShearSwitch
import Navier.HomPolyCapture.Meaning.ShearBranch
import Navier.HomPolyCapture.Meaning.ShearColumn
import Navier.HomPolyCapture.Meaning.ShearGalerkin

open Navier.Shear.Nonlinear Navier.Shear.Nonlinear.Crossover
open Navier.HomPolyCapture.Meaning Navier.HomPolyCapture.Meaning.ShearQuartic

def main : IO Unit := do
  for (pos, neg) in [(positiveTerms, negativeTerms), (mismatchPositive, mismatchNegative),
      (gainPositive, gainNegative), (secondQuarticPositive, secondQuarticNegative),
      (mixedQuarticPositive, mixedQuarticNegative)] do
    for (sign, terms) in [("", pos), ("-", neg)] do
      for m in terms do
        IO.println s!"{m.decay} {m.degree} {sign}{m.num} {m.den.val}"
  for p in [coefficient, remainder 2, remainder 3, absorption 2, absorption 3, jetRemainder,
      peakLoss, residualCost 11, residualCost 12, solenoidalCost 16, solenoidalCost 17,
      ShearCrossover.lower, ShearCrossover.upper, ShearRetiming.lower, ShearRetiming.upper,
      ShearPolarization.lossLo, ShearPolarization.lossHi,
      ShearPolarization.mixedLo, ShearPolarization.mixedHi,
      ShearColumn.small, ShearColumn.large,
      ShearGalerkin.ll, ShearGalerkin.hl, ShearGalerkin.lh, ShearGalerkin.hh] do
    IO.println s!"{p.num} {p.den} {p.units} {p.scale}"
  for n in [1290, 1291, 10000000] do
    for p in [ShearBranch.forward n, ShearBranch.backward n, ShearBranch.row₁ n,
        ShearBranch.row₂ n] do
      IO.println s!"{p.num} {p.den} {p.units} {p.scale}"
