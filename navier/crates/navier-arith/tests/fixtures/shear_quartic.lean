import Navier.HomPolyCapture.Meaning.ShearQuartic
import Navier.HomPolyCapture.Meaning.ShearCrossover
import Navier.HomPolyCapture.Meaning.ShearRetiming
import Navier.HomPolyCapture.Meaning.ShearSwitch
import Navier.HomPolyCapture.Meaning.ShearBranch
import Navier.HomPolyCapture.Meaning.ShearColumn
import Navier.HomPolyCapture.Meaning.ShearGalerkin
import Navier.HomPolyCapture.Meaning.ShearModulus
import Navier.HomPolyCapture.Meaning.ShearLaunchTail
import Navier.HomPolyCapture.Meaning.ShearLaunchWork
import Navier.HomPolyCapture.Meaning.ShearNeighborhood
import Navier.HomPolyCapture.Meaning.ShearNonvertical
import Navier.HomPolyCapture.Meaning.ShearPanel
import Navier.HomPolyCapture.Meaning.ShearEllipse
import Navier.HomPolyCapture.Meaning.ShearEnsemble
import Navier.HomPolyCapture.Meaning.ShearReachable
import Navier.Analysis.ShearColumnReplay
import Navier.Analysis.ShearColumnCurvatureDrift
import Navier.Analysis.ShearColumnCoupled

open Navier.Shear.Nonlinear Navier.Shear.Nonlinear.Crossover
open Navier.HomPolyCapture.Meaning Navier.HomPolyCapture.Meaning.ShearQuartic

open ShearNonvertical (Candidate Quantity)

private def quantities : List (String × Quantity) := [
  ("velocityMismatch", .velocityMismatch),
  ("scalarMismatch", .scalarMismatch),
  ("integratedStrain", .integratedStrain),
  ("velocityL1", .velocityL1),
  ("detectorL1", .detectorL1),
  ("scalarL1", .scalarL1),
  ("scalarMax", .scalarMax),
  ("massComplement", .massComplement),
  ("mass", .mass),
  ("priceComplement", .priceComplement),
  ("price", .price),
  ("velocityL2", .velocityL2),
  ("detectorL2", .detectorL2),
  ("scalarL2", .scalarL2),
  ("centeredMax", .centeredMax),
  ("adjointNorm", .adjointNorm),
  ("adjointStrain", .adjointStrain),
  ("adjointL2", .adjointL2),
  ("gradient", .gradient)]

open Navier.Shear.Nonlinear.Column.LaunchTail.Replay in
open TwoPair in
private def exportCell : IO Unit := do
  IO.println s!"cell {scale} {first} {last}"
  for (k, p, q) in [(A, horizontal, diffusion 169 horizontal),
      (B, vertical, diffusion 144 vertical), (C, [], transfer), (D, [], times (-1) transfer)] do
    let m := k.1^2 + k.2^2
    let charge := cost m (slope p) q
    IO.println s!"{k.1} {k.2} {m * charge^2} {p}"
  for (k, q) in [(C, transfer), (D, times (-1) transfer)] do
    IO.println s!"forcing {k.1} {k.2} {q}"

open Navier.Shear.Nonlinear.Column.LaunchTail.Competitive in
private def exportWeights : IO Unit := do
  IO.println s!"challenger.weights {scale} {floorTicks} {maximum} {squared}"

open Navier.Shear.Nonlinear.Column.LaunchTail.Curvature Coupled in
private def exportBlock : IO Unit := do
  IO.println s!"challenger.block.weights {scale} {floorTicks} {maximum} {squared}"
  for i in List.finRange 4 do
    let row := Block.M i
    IO.println s!"challenger.block.{i.val} {row 0} {row 1} {row 2} {row 3}"

open Navier.Shear.Nonlinear.Column.Ensemble.Replay in
private def exportEnsemble : IO Unit := do
  for a in [first,second] do
    IO.println s!"direction {a.c} {a.d}"
    for i in List.range 20 do
      IO.println s!"moments {coeff a.p i} {coeff a.q i} {coeff a.v i}"
    for i in List.finRange 3 do
      let p := ShearEnsemble.row a i
      IO.println s!"moment.cost {p.num} {p.den} {p.units} {p.scale}"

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
      ShearGalerkin.ll, ShearGalerkin.hl, ShearGalerkin.lh, ShearGalerkin.hh,
      ShearModulus.pilot, ShearModulus.global,
      ShearLaunchTail.work, ShearLaunchTail.gradient,
      ShearLaunchWork.left, ShearLaunchWork.right, ShearLaunchWork.middle] do
    IO.println s!"{p.num} {p.den} {p.units} {p.scale}"
  for p in ShearNeighborhood.rows do
    IO.println s!"{p.num} {p.den} {p.units} {p.scale}"
  for n in [1290, 1291, 10000000] do
    for p in [ShearBranch.forward n, ShearBranch.backward n, ShearBranch.row₁ n,
        ShearBranch.row₂ n] do
      IO.println s!"{p.num} {p.den} {p.units} {p.scale}"
  for trial in [("eight", Candidate.eight), ("challenger", Candidate.challenger)] do
    for entry in quantities do
      let p := ShearNonvertical.endpoint trial.2 entry.2
      IO.println s!"{trial.1}.{entry.1} {p.num} {p.den} {p.units} {p.scale}"
  exportCell
  for j in List.range 9 do
    let mass := Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Drift.shell j
    IO.println s!"challenger.shell.{j} {mass}"
  exportWeights
  exportBlock
  for (j,l,a) in Navier.Shear.Nonlinear.Column.Challenger.pairs do
    IO.println s!"challenger.pair {j} {l} {a}"
  IO.println s!"panel.trace {ShearPanel.detector} {ShearPanel.reading}"
  for p in [ShearPanel.lower, ShearPanel.upper] do
    IO.println s!"{p.num} {p.den} {p.units} {p.scale}"
  for i in List.finRange 64 do
    IO.print s!"panel {i.val}"
    for j in List.finRange 6 do
      let p := ShearPanel.cap i j
      IO.print s!" {p.num} {p.den} {p.units} {p.scale}"
    IO.println ""
  for i in List.finRange 6 do
    let p := ShearEllipse.row i
    IO.println s!"ellipse {p.num} {p.den} {p.units} {p.scale}"
  exportEnsemble
  for i in List.finRange 2 do
    let n := ShearReachable.hundredths i
    let r := ShearReachable.radius i
    for j in [r,r-1] do
      let p := ShearReachable.row j n
      IO.println s!"exterior {j} {n} {p.num} {p.den} {p.units} {p.scale}"
