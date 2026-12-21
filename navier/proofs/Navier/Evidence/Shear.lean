import Navier.Evidence.Obligations
import Navier.Analysis.ShearColumnNonvertical
import Navier.Analysis.ShearColumnReplay
import Navier.Analysis.ShearColumnEllipse
import Navier.Analysis.ShearColumnEnsemblePrice
import Navier.Analysis.ShearColumnRoughTail
import Navier.Analysis.ShearColumnPanelData
import Navier.Analysis.ShearColumnCurvatureDrift
import Navier.Analysis.ShearColumnCurvatureValidation
import Navier.Analysis.ShearColumnPrincipal
import Navier.Analysis.ShearColumnCompetitive
import Navier.Analysis.ShearColumnCoupled
import Navier.Analysis.ShearColumnCurvatureWindow
import Navier.Analysis.ShearColumnCurvatureInverse
import Navier.Analysis.ShearColumnReachableEdge
import Navier.Analysis.ShearColumnReachablePrice
import Navier.Analysis.ShearColumnReductionCover
import Navier.Analysis.ShearColumnReductionOrbit

/-!
# Nonvertical shear prices and neighborhoods

The two endpoint enclosures need measured trial inputs and energy tests.
The neighborhood claims also take weak balances as structured data and
a comparison along the perturbed velocity. The numerical endpoint
comparisons have a separate capture audit. Curvature inputs such as
`Center`, `Orbit`, `MatrixTest`, `Direction` and `Coupled.Shift` bundle
assumptions in data. The global reductions also require scalar traces,
translated frames and diagonal paths. The family floor takes the
all-state certificate, including the Fourier probes and chain rule, as data. An empty list of propositional arguments does not discharge them.
-/

namespace Navier.Evidence.Shear

open Lean Elab Command Obligations
open Navier.Shear.Nonlinear.Column.LaunchTail
open Navier.Shear.Nonlinear.Column Nonvertical

set_option autoImplicit false

private def endpoints : Input := ⟨`h, .bound, `shearEndpointErrors⟩
private def eight : Input := ⟨`a, .bound, `shearEightWork⟩
private def wide : Input := ⟨`b, .witness, `shearWidePath⟩

def claims : List Claim := [
  ⟨``BranchPrice.eight_spend, []⟩,
  ⟨``BranchPrice.Budget.endpoints, [
    ⟨`h, .bound, `shearTrialBudget⟩, ⟨`vel, .witness, `shearVelocityEnergy⟩,
    ⟨`rev, .witness, `shearDetectorEnergy⟩, ⟨`fwd, .witness, `shearScalarEnergy⟩,
    ⟨`trace, .witness, `shearTraceIdentity⟩, ⟨`unit, .bound, `shearReadingError⟩]⟩,
  ⟨``BranchPrice.eight_pair, [endpoints,
    ⟨`spend, .witness, `shearEightSpend⟩, ⟨`mass, .bound, `shearEightMass⟩,
    ⟨`trial, .bound, `shearEightPrice⟩]⟩,
  ⟨``Nonvertical.refined, [endpoints,
    ⟨`spend, .witness, `shearChallengerSpend⟩, ⟨`mass, .bound, `shearChallengerMass⟩,
    ⟨`trial, .bound, `shearChallengerPrice⟩]⟩,
  ⟨``Nonvertical.separation, [
    ⟨`original, .bound, `shearEightInterval⟩, ⟨`first, .bound, `shearEightReading⟩,
    ⟨`challenger, .bound, `shearChallengerLower⟩, ⟨`second, .bound, `shearChallengerReading⟩]⟩,
  ⟨``BranchPath.projection, [
    ⟨`h, .witness, `shearWeightTests⟩, ⟨`launch, .bound, `shearLaunchStorage⟩,
    ⟨`residual, .bound, `shearPathDefect⟩, ⟨`small, .domain, `shearFirstContact⟩]⟩,
  ⟨``Bounds.work, [⟨`a, .bound, `shearWork⟩]⟩,
  ⟨``Bounds.control, [⟨`a, .bound, `shearWork⟩, ⟨`b, .witness, `shearPath⟩,
    ⟨`small, .domain, `shearLocalStorage⟩]⟩,
  ⟨``Bounds.wide, [eight, wide,
    ⟨`low, .domain, `shearEightLow⟩, ⟨`high, .domain, `shearEightHigh⟩]⟩,
  ⟨``Bounds.narrow, [eight, ⟨`b, .witness, `shearNarrowPath⟩,
    ⟨`low, .domain, `shearNarrowLow⟩, ⟨`high, .domain, `shearNarrowHigh⟩]⟩,
  ⟨``Bounds.challenger, [⟨`a, .bound, `shearChallengerWork⟩, wide,
    ⟨`low, .domain, `shearChallengerLow⟩, ⟨`high, .domain, `shearChallengerHigh⟩]⟩,
  ⟨``Nonvertical.radius_limit, []⟩,
  ⟨``Replay.TwoPair.proposed, []⟩,
  ⟨``Replay.TwoPair.charges, []⟩,
  ⟨``Replay.TwoPair.integrated, [⟨`hh, .domain, `shearCellLength⟩]⟩,
  ⟨``Replay.TwoPair.clipped_fails, [⟨`hh, .domain, `shearCellLength⟩]⟩,
  ⟨``Curvature.Center.interval, []⟩,
  ⟨``Curvature.Center.four, [
    ⟨`trace, .bound, `shearCenterTrace⟩, ⟨`mass, .bound, `shearCenterMass⟩,
    ⟨`spend, .witness, `shearChallengerSpend⟩]⟩,
  ⟨``Curvature.Drift.Orbit.curvature, [
    ⟨`peak, .domain, `shearLinearPeak⟩, ⟨`spend, .witness, `shearChallengerSpend⟩,
    ⟨`small, .domain, `shearOrbitPhase⟩]⟩,
  ⟨``Curvature.Direction.benchmark, [⟨`low, .domain, `shearBenchmarkLow⟩]⟩,
  ⟨``Curvature.Direction.loss, [⟨`sphere, .domain, `shearSphere⟩]⟩,
  ⟨``Curvature.validate, [
    ⟨`complete, .domain, `shearComplete⟩, ⟨`usc, .witness, `shearWeakUpperSemicontinuity⟩, ⟨`cover, .witness, `shearDirectionCover⟩,
    ⟨`exactTrials, .witness, `shearExactWork⟩]⟩,
  ⟨``Curvature.Principal.margin, [
    ⟨`p, .bound, `shearPrincipalTangent⟩, ⟨`low, .domain, `shearPrincipalAmplitude⟩]⟩,
  ⟨``Curvature.Principal.benchmark, [
    ⟨`p, .bound, `shearPrincipalTangent⟩, ⟨`low, .domain, `shearPrincipalAmplitude⟩,
    ⟨`high, .domain, `shearCompetitiveHigh⟩]⟩,
  ⟨``Curvature.Block.verified, []⟩,
  ⟨``Curvature.Block.Measurements.bounds, [
    ⟨`m, .bound, `shearBlockMeasurements⟩, ⟨`assemble, .witness, `shearBlockAssembly⟩,
    ⟨`mass, .witness, `shearBlockMass⟩]⟩,
  ⟨``Curvature.Coupled.benchmark, [
    ⟨`m, .bound, `shearBlockMeasurements⟩, ⟨`assemble, .witness, `shearBlockAssembly⟩,
    ⟨`low, .domain, `shearBlockLow⟩, ⟨`rest, .domain, `shearBlockRest⟩,
    ⟨`high, .domain, `shearCompetitiveHigh⟩]⟩,
  ⟨``Curvature.Coupled.pure, [
    ⟨`m, .bound, `shearBlockMeasurements⟩, ⟨`assemble, .witness, `shearBlockAssembly⟩,
    ⟨`low, .domain, `shearBlockLow⟩, ⟨`high, .domain, `shearCompetitiveHigh⟩]⟩,
  ⟨``Curvature.Window.benchmark_iff, []⟩,
  ⟨``Curvature.Window.Test.supports, [
    ⟨`test, .bound, `shearWindowDerivatives⟩, ⟨`center, .bound, `shearWindowCenter⟩,
    ⟨`error, .bound, `shearWindowReserve⟩, ⟨`positive, .domain, `shearMixedSign⟩,
    ⟨`schur, .bound, `shearWindowSchur⟩, ⟨`_inside, .domain, `shearWindowPoint⟩]⟩,
  ⟨``Curvature.Window.Test.supports_anisotropic, [
    ⟨`test, .bound, `shearAnisotropicDerivatives⟩, ⟨`center, .bound, `shearWindowCenter⟩,
    ⟨`error, .bound, `shearWindowReserve⟩, ⟨`_inside, .domain, `shearWindowPoint⟩]⟩,
  ⟨``Curvature.Window.finite_grid_escape, []⟩,
  ⟨``Curvature.Inverse.stationary, [
    ⟨`complete, .domain, `shearGradientComplete⟩,
    ⟨`radius, .domain, `shearInverseRadius⟩, ⟨`smooth, .domain, `shearInverseSmooth⟩,
    ⟨`residual, .bound, `shearInverseStep⟩, ⟨`defect, .bound, `shearInverseDefect⟩,
    ⟨`variation, .bound, `shearInverseVariation⟩, ⟨`fit, .bound, `shearInverseFit⟩,
    ⟨`strict, .bound, `shearInverseContraction⟩]⟩,
  ⟨``Curvature.Inverse.projected_escape, [
    ⟨`complete, .domain, `shearGradientComplete⟩,
    ⟨`proj, .domain, `shearInverseProjection⟩, ⟨`miss, .witness, `shearInverseMiss⟩,
    ⟨`unit, .domain, `shearInverseUnit⟩]⟩,
  ⟨``BranchPrice.Panel.late_jump, [⟨`hh, .domain, `shearPositivePanel⟩]⟩,
  ⟨``BranchPrice.Panel.row_caps, []⟩,
  ⟨``BranchPrice.Panel.trial_chain, [
    ⟨`tests, .witness, `shearPanelEnergy⟩, ⟨`kinetic, .bound, `shearPanelKinetic⟩,
    ⟨`terminal, .bound, `shearPanelTerminal⟩, ⟨`launch, .bound, `shearPanelLaunch⟩,
    ⟨`jb, .bound, `shearPanelVelocityJumps⟩, ⟨`jp, .bound, `shearPanelDetectorJumps⟩,
    ⟨`ju, .bound, `shearPanelScalarJumps⟩]⟩,
  ⟨``BranchPrice.Panel.center_price, [
    ⟨`e, .witness, `shearPanelChain⟩, ⟨`trace, .bound, `shearPanelTrace⟩,
    ⟨`unit_reading, .bound, `shearPanelReading⟩, ⟨`trial, .bound, `shearPanelPrice⟩,
    ⟨`time, .bound, `shearPanelHorizon⟩]⟩,
  ⟨``BranchPrice.Panel.Nearby.displayed, [⟨`e, .witness, `shearPanelNearby⟩,
    ⟨`hw, .domain, `shearPanelLow⟩, ⟨`hz, .domain, `shearPanelHigh⟩]⟩,
  ⟨``BranchPrice.Panel.grid_iff, []⟩,
  ⟨``Ellipse.force, [⟨`test, .witness, `shearEllipseEnergy⟩,
    ⟨`b, .bound, `shearEllipseMeasurements⟩, ⟨`obs, .witness, `shearEllipseStress⟩]⟩,
  ⟨``Ellipse.excluded, [⟨`base, .bound, `shearAffineOffset⟩,
    ⟨`large, .bound, `shearAffineForce⟩, ⟨`point, .domain, `shearAffineRadius⟩]⟩,
  ⟨``Replay.Rough.unbounded, [⟨`hT, .domain, `shearRoughTime⟩,
    ⟨`hr, .domain, `shearRoughNorm⟩]⟩,
  ⟨``Ensemble.Replay.budgets, []⟩,
  ⟨``Ensemble.floor, [⟨`time, .domain, `shearEnsembleTime⟩]⟩,
  ⟨``Ensemble.switch_jump, [⟨`time, .domain, `shearEnsembleTime⟩]⟩,
  ⟨``Reachable.Path.disk18, [⟨`h, .witness, `shearReachablePath⟩,
    ⟨`time, .domain, `shearPositiveTime⟩, ⟨`energy, .domain, `shearReachableEnergy⟩]⟩,
  ⟨``Reachable.sharp, []⟩,
  ⟨``Reachable.disk104_escape, []⟩,
  ⟨``Reachable.Correction.price104, [⟨`c, .witness, `shearCorrection⟩,
    ⟨`path, .witness, `shearReachablePath⟩, ⟨`time, .domain, `shearReachableTime⟩,
    ⟨`s, .witness, `shearScalarBalance⟩, ⟨`launch, .bound, `shearCorrectionLaunch⟩,
    ⟨`initial, .bound, `shearCorrectionInitial⟩, ⟨`terminal, .bound, `shearCorrectionTerminal⟩]⟩,
  ⟨``Reachable.supports, [
    ⟨`peak, .domain, `shearReductionPeak⟩, ⟨`positive, .domain, `shearCorrectionPositive⟩,
    ⟨`fit, .bound, `shearCorrectionFit⟩, ⟨`cover, .witness, `shearCorrectionCover⟩]⟩,
  ⟨``Challenger.moments, []⟩,
  ⟨``AuxiliaryShift.floor, [⟨`time, .domain, `shearClosedTime⟩]⟩,
  ⟨``AuxiliaryShift.select, [⟨`p, .witness, `shearShiftOrbit⟩,
    ⟨`time, .domain, `shearClosedTime⟩, ⟨`bad, .domain, `shearViolation⟩]⟩,
  ⟨``Reduction.best, [⟨`peak, .domain, `shearReductionPeak⟩, ⟨`small, .domain, `shearDriftRadius⟩]⟩,
  ⟨``Reduction.challenger, [⟨`peak, .domain, `shearReductionPeak⟩,
    ⟨`spend, .witness, `shearOrbitSpend⟩, ⟨`odd, .witness, `shearInversion⟩,
    ⟨`passive, .bound, `shearPassivePrize⟩, ⟨`win, .bound, `shearOrbitPrice⟩,
    ⟨`near, .domain, `shearVerticalPhase⟩]⟩,
  ⟨``Reduction.supports, [⟨`p, .witness, `shearCoverOrbit⟩,
    ⟨`peak, .domain, `shearReductionPeak⟩, ⟨`cover, .witness, `shearRestrictedCover⟩]⟩,
  ⟨``CompetitivePath.projection, [
    ⟨`h, .witness, `shearFiniteWeightTests⟩, ⟨`launch, .bound, `shearFiniteLaunch⟩,
    ⟨`residual, .bound, `shearFiniteDefect⟩, ⟨`small, .domain, `shearFiniteContact⟩]⟩,
  ⟨``Competitive.eight, [
    ⟨`a, .bound, `shearEightWork⟩, ⟨`b, .witness, `shearFiniteComparison⟩,
    ⟨`low, .domain, `shearCompetitiveLow⟩, ⟨`high, .domain, `shearCompetitiveHigh⟩]⟩,
  ⟨``Competitive.challenger, [
    ⟨`a, .bound, `shearChallengerWork⟩, ⟨`b, .witness, `shearFiniteComparison⟩,
    ⟨`low, .domain, `shearCompetitiveLow⟩, ⟨`high, .domain, `shearCompetitiveHigh⟩]⟩]

def definitions : List Name :=
  [``price, ``BranchPrice.trialPrice, ``BranchPrice.fixedFour, ``BranchPrice.launch,
    ``BranchWork.Trial.cost, ``BranchWork.Trial.gradient, ``BranchPath.initial,
    ``BranchPath.Regime.wide, ``BranchPath.Regime.narrow,
    ``Replay.Clock, ``Replay.curl, ``Replay.residual, ``Replay.TwoPair.spatial,
    ``Curvature.Jet.form, ``Curvature.Jet.linear, ``Curvature.Jet.cubic, ``Curvature.budget,
    ``Curvature.Drift.shell, ``Curvature.Drift.distanceSq,
    ``CompetitivePath.transfer, ``CompetitivePath.incident, ``CompetitivePath.initial,
    ``Competitive.weights, ``Competitive.scale, ``Competitive.floorTicks,
    ``Competitive.maximum, ``Competitive.squared,
    ``Curvature.Block.M, ``Curvature.Block.entry, ``Curvature.Block.measured, ``Curvature.Block.products,
    ``Curvature.Coupled.weights, ``Curvature.Coupled.scale, ``Curvature.Coupled.floorTicks,
    ``Curvature.Coupled.maximum, ``Curvature.Coupled.squared,
    ``Curvature.Window.Region, ``Curvature.Window.RightBound, ``Curvature.Window.form,
    ``Curvature.Window.benchmark, ``Curvature.Window.anisotropic,
    ``BranchPrice.Panel.width, ``BranchPrice.Panel.scale, ``BranchPrice.Panel.rows,
    ``BranchPrice.Panel.caps, ``BranchPrice.Panel.injection, ``BranchPrice.Panel.jumps,
    ``BranchPrice.Panel.detectorError, ``BranchPrice.Panel.scalarError,
    ``BranchPrice.Panel.upper, ``BranchPrice.Panel.gridUpper,
    ``Replay.Rough.heat, ``Replay.Rough.energy, ``Replay.Rough.strong, ``Replay.Rough.weak,
    ``Ensemble.AllStates, ``Ensemble.Slice, ``Ensemble.pair,
    ``Ensemble.Replay.first, ``Ensemble.Replay.second, ``Ensemble.Replay.Piece.charge,
    ``Ensemble.Replay.cost, ``Ensemble.Replay.allowance,
    ``Reachable.freq, ``Reachable.mass, ``Reachable.outside, ``Reachable.diss,
    ``Reachable.heat, ``Reachable.omitted, ``Reachable.weight, ``Reachable.error,
    ``Challenger.pairs, ``Challenger.shell, ``Challenger.second,
    ``AuxiliaryShift.limit, ``AuxiliaryShift.Spectrum.moment, ``AuxiliaryShift.Spectrum.Restricted, ``AuxiliaryShift.Spectrum.tail,
    ``Reduction.quadrature, ``Reduction.translated, ``Reduction.forced, ``Reduction.price, ``Reduction.slope, ``Reduction.estimate,
    ``Reduction.orbitPrice, ``Reduction.distanceSq]

def report : MetaM String := do
  let rows ← definitions.mapM fun n => definitionRow n
  return "\n".intercalate (rows ++ [← inventory claims])

/--
info: Navier.Shear.Nonlinear.Column.LaunchTail.price #1191644994
Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.trialPrice #1591955438
Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.fixedFour #223115441
Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.launch #3504845334
Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Trial.cost #3072887889
Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Trial.gradient #2032460478
Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.initial #1068883454
Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.Regime.wide #1647269403
Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.Regime.narrow #1805570087
Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Clock #2421608083
Navier.Shear.Nonlinear.Column.LaunchTail.Replay.curl #1710298584
Navier.Shear.Nonlinear.Column.LaunchTail.Replay.residual #3422920660
Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.spatial #4124908217
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet.form #1256094599
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet.linear #410550638
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet.cubic #3417796888
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.budget #2451617975
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Drift.shell #706639235
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Drift.distanceSq #158388015
Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.transfer #3178266230
Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.incident #2392466869
Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.initial #3678513259
Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.weights #1721601630
Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.scale #1360193305
Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.floorTicks #2430534328
Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.maximum #4070631770
Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.squared #1868416326
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.M #1595216542
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.entry #3513210885
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.measured #11789864
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.products #1244042690
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Coupled.weights #2284729445
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Coupled.scale #1360193305
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Coupled.floorTicks #1605555845
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Coupled.maximum #3135296365
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Coupled.squared #4071225604
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.Region #459987326
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.RightBound #3605084157
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.form #2849734821
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.benchmark #1148999664
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.anisotropic #2480867151
Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.width #46319090
Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.scale #3841225434
Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.rows #1803946196
Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.caps #2281167025
Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.injection #531166808
Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.jumps #1316796094
Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.detectorError #2997177732
Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.scalarError #4292333512
Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.upper #1733625856
Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.gridUpper #1646693659
Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough.heat #2970018768
Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough.energy #1653000577
Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough.strong #2366285069
Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough.weak #1154414825
Navier.Shear.Nonlinear.Column.Ensemble.AllStates #1518071330
Navier.Shear.Nonlinear.Column.Ensemble.Slice #4277252496
Navier.Shear.Nonlinear.Column.Ensemble.pair #3551961615
Navier.Shear.Nonlinear.Column.Ensemble.Replay.first #3189895606
Navier.Shear.Nonlinear.Column.Ensemble.Replay.second #3177623006
Navier.Shear.Nonlinear.Column.Ensemble.Replay.Piece.charge #2853093131
Navier.Shear.Nonlinear.Column.Ensemble.Replay.cost #2131818711
Navier.Shear.Nonlinear.Column.Ensemble.Replay.allowance #781554382
Navier.Shear.Nonlinear.Column.Reachable.freq #3619627627
Navier.Shear.Nonlinear.Column.Reachable.mass #1918978846
Navier.Shear.Nonlinear.Column.Reachable.outside #2399778460
Navier.Shear.Nonlinear.Column.Reachable.diss #2585424992
Navier.Shear.Nonlinear.Column.Reachable.heat #2757631680
Navier.Shear.Nonlinear.Column.Reachable.omitted #1179634740
Navier.Shear.Nonlinear.Column.Reachable.weight #2177261783
Navier.Shear.Nonlinear.Column.Reachable.error #96184445
Navier.Shear.Nonlinear.Column.Challenger.pairs #2121756483
Navier.Shear.Nonlinear.Column.Challenger.shell #2106237229
Navier.Shear.Nonlinear.Column.Challenger.second #2826204893
Navier.Shear.Nonlinear.Column.AuxiliaryShift.limit #3499728956
Navier.Shear.Nonlinear.Column.AuxiliaryShift.Spectrum.moment #1223769273
Navier.Shear.Nonlinear.Column.AuxiliaryShift.Spectrum.Restricted #2395549698
Navier.Shear.Nonlinear.Column.AuxiliaryShift.Spectrum.tail #405389861
Navier.Shear.Nonlinear.Column.Reduction.quadrature #1114734072
Navier.Shear.Nonlinear.Column.Reduction.translated #3446730703
Navier.Shear.Nonlinear.Column.Reduction.forced #835985359
Navier.Shear.Nonlinear.Column.Reduction.price #3010910052
Navier.Shear.Nonlinear.Column.Reduction.slope #1344773650
Navier.Shear.Nonlinear.Column.Reduction.estimate #1503779684
Navier.Shear.Nonlinear.Column.Reduction.orbitPrice #291983500
Navier.Shear.Nonlinear.Column.Reduction.distanceSq #869135401
Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.eight_spend #1349898412 requires none
Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Budget.endpoints #4020537858 requires h : Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Budget(time, strain, size, velocityStart, detectorStart, scalarStart, velocityResidual, detectorResidual, scalarResidual) #2182053440, vel : Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Energy(cont, pos, growth, residual, test) #299225004, rev : Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Scalar(multiplier, cont, pos, residual, test) #605437389, fwd : Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Scalar(multiplier, cont, pos, residual, test) #605437389, trace, unit
  parameters T : Real(cauchy) #2459883004, M : Real(cauchy) #2459883004, B, G, R, H, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, c : Navier.Shear.Nonlinear.Column.Response(spend, roll, forced, passive, nonneg, budget) #2738387016, q, y : Real(cauchy) #2459883004, P, Rp, U, Ru
Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.eight_pair #3053304130 requires h : Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Endpoints(detector, reading) #149300712, spend, mass, trial
  parameters H, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, c : Navier.Shear.Nonlinear.Column.Response(spend, roll, forced, passive, nonneg, budget) #2738387016, q, y : Real(cauchy) #2459883004
Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.refined #3867275208 requires h : Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Endpoints(detector, reading) #149300712, spend, mass, trial
  parameters H, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, full : Navier.Shear.Nonlinear.Column.Response(spend, roll, forced, passive, nonneg, budget) #2738387016, q, y : Real(cauchy) #2459883004
Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.separation #577630140 requires original, first, challenger, second
  parameters H, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, a : Navier.Shear.Nonlinear.Column.Response(spend, roll, forced, passive, nonneg, budget) #2738387016, b : Navier.Shear.Nonlinear.Column.Response(spend, roll, forced, passive, nonneg, budget) #2738387016
Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.projection #1489387944 requires h : Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.Tests(storage, cumulative, residual, start, final, pos, grid) #4193363421, launch, residual, small
  parameters b : Real(cauchy) #2459883004, D, z : Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.Regime(ε, radius, young, q, positive, radius_pos, young_pos, q_pos, absorb, cost) #518632448, T : Real(cauchy) #2459883004, e : Real(cauchy) #2459883004, r : Real(cauchy) #2459883004, H, J, N
Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.work #1739049484 requires a : Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds(terminal, zero, trace, detector, cost, start, launch, adjoint, initial, velocity, reverse, scalar, defect, gradient, outside, center, stress) #2235355707
  parameters H, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, full : Navier.Shear.Nonlinear.Column.Response(spend, roll, forced, passive, nonneg, budget) #2738387016, V, X, W, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, c : Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Trial(v, B₀, adj₀, adjT, adjoint, RB, Radj, g, background, U₀, UT, p₀, pT, source, p, RU, Rp, gradP) #2171827683, w, h, e : Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Tests(δ, δT, Z, P, q, gradQ, stress, split, spend, forced, forward, velocity, energy, trial, mixed, skew, poincare) #4218614055, intercept : Real(cauchy) #2459883004, slope : Real(cauchy) #2459883004
Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.control #3988466882 requires a : Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds(terminal, zero, trace, detector, cost, start, launch, adjoint, initial, velocity, reverse, scalar, defect, gradient, outside, center, stress) #2235355707, b : Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Comparison(path, initial, residual, integral) #2927617915, small
  parameters H, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, full : Navier.Shear.Nonlinear.Column.Response(spend, roll, forced, passive, nonneg, budget) #2738387016, V, X, W, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, c : Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Trial(v, B₀, adj₀, adjT, adjoint, RB, Radj, g, background, U₀, UT, p₀, pT, source, p, RU, Rp, gradP) #2171827683, w, h, e : Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Tests(δ, δT, Z, P, q, gradQ, stress, split, spend, forced, forward, velocity, energy, trial, mixed, skew, poincare) #4218614055, intercept : Real(cauchy) #2459883004, slope : Real(cauchy) #2459883004, T : Real(cauchy) #2459883004, A, D, J, z : Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.Regime(ε, radius, young, q, positive, radius_pos, young_pos, q_pos, absorb, cost) #518632448
  uses Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.projection
Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.wide #3768103375 requires a : Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds(terminal, zero, trace, detector, cost, start, launch, adjoint, initial, velocity, reverse, scalar, defect, gradient, outside, center, stress) #2235355707, b : Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Comparison(path, initial, residual, integral) #2927617915, low, high
  parameters H, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, full : Navier.Shear.Nonlinear.Column.Response(spend, roll, forced, passive, nonneg, budget) #2738387016, V, X, W, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, c : Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Trial(v, B₀, adj₀, adjT, adjoint, RB, Radj, g, background, U₀, UT, p₀, pT, source, p, RU, Rp, gradP) #2171827683, w, h, e : Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Tests(δ, δT, Z, P, q, gradQ, stress, split, spend, forced, forward, velocity, energy, trial, mixed, skew, poincare) #4218614055, T : Real(cauchy) #2459883004, A, D, J
  uses Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.control, Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.work
Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.narrow #3367036683 requires a : Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds(terminal, zero, trace, detector, cost, start, launch, adjoint, initial, velocity, reverse, scalar, defect, gradient, outside, center, stress) #2235355707, b : Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Comparison(path, initial, residual, integral) #2927617915, low, high
  parameters H, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, full : Navier.Shear.Nonlinear.Column.Response(spend, roll, forced, passive, nonneg, budget) #2738387016, V, X, W, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, c : Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Trial(v, B₀, adj₀, adjT, adjoint, RB, Radj, g, background, U₀, UT, p₀, pT, source, p, RU, Rp, gradP) #2171827683, w, h, e : Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Tests(δ, δT, Z, P, q, gradQ, stress, split, spend, forced, forward, velocity, energy, trial, mixed, skew, poincare) #4218614055, T : Real(cauchy) #2459883004, A, D, J
  uses Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.control, Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.work
Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.challenger #3763218098 requires a : Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds(terminal, zero, trace, detector, cost, start, launch, adjoint, initial, velocity, reverse, scalar, defect, gradient, outside, center, stress) #2235355707, b : Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Comparison(path, initial, residual, integral) #2927617915, low, high
  parameters H, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, full : Navier.Shear.Nonlinear.Column.Response(spend, roll, forced, passive, nonneg, budget) #2738387016, V, X, W, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, c : Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Trial(v, B₀, adj₀, adjT, adjoint, RB, Radj, g, background, U₀, UT, p₀, pT, source, p, RU, Rp, gradP) #2171827683, w, h, e : Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Tests(δ, δT, Z, P, q, gradQ, stress, split, spend, forced, forward, velocity, energy, trial, mixed, skew, poincare) #4218614055, T : Real(cauchy) #2459883004, A, D, J
  uses Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.control, Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.work
Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.radius_limit #3191130027 requires none
Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.proposed #3063443188 requires none
Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.charges #2892169334 requires none
Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.integrated #1420674476 requires hh
  parameters h : Real(cauchy) #2459883004
Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.clipped_fails #2828699167 requires hh
  parameters h : Real(cauchy) #2459883004
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center.interval #414755486 requires none
  parameters H, V, X, W, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, c : Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Trial(v, B₀, adj₀, adjT, adjoint, RB, Radj, g, background, U₀, UT, p₀, pT, source, p, RU, Rp, gradP) #2171827683, full : Navier.Shear.Nonlinear.Column.Response(spend, roll, forced, passive, nonneg, budget) #2738387016, a : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center(e, bounds, comparison, cost, product, stress) #1492196190
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center.four #3593334435 requires trace, mass, spend
  parameters H, V, X, W, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, c : Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Trial(v, B₀, adj₀, adjT, adjoint, RB, Radj, g, background, U₀, UT, p₀, pT, source, p, RU, Rp, gradP) #2171827683, full : Navier.Shear.Nonlinear.Column.Response(spend, roll, forced, passive, nonneg, budget) #2738387016, a : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center(e, bounds, comparison, cost, product, stress) #1492196190
  uses Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center.interval
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Drift.Orbit.curvature #3498213214 requires peak : Navier.Shear.Nonlinear.LinearPeak(time, coordinate, height, gap) #300463147, spend, small
  parameters H, V, X, W, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, c : Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Trial(v, B₀, adj₀, adjT, adjoint, RB, Radj, g, background, U₀, UT, p₀, pT, source, p, RU, Rp, gradP) #2171827683, core : Navier.Shear.Nonlinear.Column.Response(spend, roll, forced, passive, nonneg, budget) #2738387016, moved : Navier.Shear.Nonlinear.Column.Response(spend, roll, forced, passive, nonneg, budget) #2738387016, θ : Real(cauchy) #2459883004, d : Real(cauchy) #2459883004, T : Real(cauchy) #2459883004, p : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Drift.Orbit(quadrature, orth, contract, reverse, forced, spend) #307576087, a : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center(e, bounds, comparison, cost, product, stress) #1492196190
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Direction.benchmark #1358381235 requires low
  parameters H, V, X, W, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, j : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet(t₀, t, a₀, aT, a, r₀, r, gradR, l₀, l, RB, RU, Rp, Radj, NB, NU, Np, Nadj) #2720998044, c : Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Trial(v, B₀, adj₀, adjT, adjoint, RB, Radj, g, background, U₀, UT, p₀, pT, source, p, RU, Rp, gradP) #2171827683, F, m : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.MatrixTest(n, u, ids, entry, scale, γ, pos, nd, symmetric, ok, row) #2808027234, x, b : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Direction(w, h, coords, assemble, mass, sum, split, outside, dual, slope, e, tail, y, resolved, μ, leakage, tangent, cubic, quartic, tangentBound, cubicBound, productBound, margin) #1461181273, a : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center(e, bounds, comparison, cost, product, stress) #1492196190
  uses Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center.interval
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Direction.loss #2059480344 requires sphere
  parameters H, V, X, W, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, j : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet(t₀, t, a₀, aT, a, r₀, r, gradR, l₀, l, RB, RU, Rp, Radj, NB, NU, Np, Nadj) #2720998044, c : Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Trial(v, B₀, adj₀, adjT, adjoint, RB, Radj, g, background, U₀, UT, p₀, pT, source, p, RU, Rp, gradP) #2171827683, F, m : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.MatrixTest(n, u, ids, entry, scale, γ, pos, nd, symmetric, ok, row) #2808027234, x, b : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Direction(w, h, coords, assemble, mass, sum, split, outside, dual, slope, e, tail, y, resolved, μ, leakage, tangent, cubic, quartic, tangentBound, cubicBound, productBound, margin) #1461181273, a : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center(e, bounds, comparison, cost, product, stress) #1492196190
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.validate #1355720718 requires complete : CompleteSpace(complete) #1104353737, usc, cover, exactTrials
  parameters H, V, X, W, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, j : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet(t₀, t, a₀, aT, a, r₀, r, gradR, l₀, l, RB, RU, Rp, Radj, NB, NU, Np, Nadj) #2720998044, c : Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Trial(v, B₀, adj₀, adjT, adjoint, RB, Radj, g, background, U₀, UT, p₀, pT, source, p, RU, Rp, gradP) #2171827683, F, m : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.MatrixTest(n, u, ids, entry, scale, γ, pos, nd, symmetric, ok, row) #2808027234, a : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center(e, bounds, comparison, cost, product, stress) #1492196190
  uses Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center.interval, Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Direction.loss
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Principal.margin #1882925276 requires p : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Principal(unit, start, slope, mass, launch, velocity, reverse, scalar, defect, NB, Np, NU, Nadj, work, cubic) #1572914806, low
  parameters H, V, X, W, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, j : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet(t₀, t, a₀, aT, a, r₀, r, gradR, l₀, l, RB, RU, Rp, Radj, NB, NU, Np, Nadj) #2720998044, c : Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Trial(v, B₀, adj₀, adjT, adjoint, RB, Radj, g, background, U₀, UT, p₀, pT, source, p, RU, Rp, gradP) #2171827683, u, s : Real(cauchy) #2459883004
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Principal.benchmark #2836757118 requires p : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Principal(unit, start, slope, mass, launch, velocity, reverse, scalar, defect, NB, Np, NU, Nadj, work, cubic) #1572914806, low, high
  parameters H, V, X, W, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, j : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet(t₀, t, a₀, aT, a, r₀, r, gradR, l₀, l, RB, RU, Rp, Radj, NB, NU, Np, Nadj) #2720998044, c : Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Trial(v, B₀, adj₀, adjT, adjoint, RB, Radj, g, background, U₀, UT, p₀, pT, source, p, RU, Rp, gradP) #2171827683, u, h, s : Real(cauchy) #2459883004, F, a : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center(e, bounds, comparison, cost, product, stress) #1492196190, d : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet.Duality(exchange, scalar, velocity) #1611306831, b : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Principal.Shift(split, outside, resolved, e, center, stress, path) #1109188654
  uses Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center.interval
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.verified #4261933712 requires none
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.Measurements.bounds #669170748 requires m : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.Measurements(basis, interval, trace, adjoint, detector, path, forward, tangent, start, launch, velocity, reverse, scalar, defect, NB, Np, NU, Nadj) #2570836869, assemble, mass
  parameters H, V, X, W, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, j : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet(t₀, t, a₀, aT, a, r₀, r, gradR, l₀, l, RB, RU, Rp, Radj, NB, NU, Np, Nadj) #2720998044, c : Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Trial(v, B₀, adj₀, adjT, adjoint, RB, Radj, g, background, U₀, UT, p₀, pT, source, p, RU, Rp, gradP) #2171827683, u, w, x
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Coupled.benchmark #3076344381 requires m : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.Measurements(basis, interval, trace, adjoint, detector, path, forward, tangent, start, launch, velocity, reverse, scalar, defect, NB, Np, NU, Nadj) #2570836869, assemble, low, rest, high
  parameters H, V, X, W, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, j : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet(t₀, t, a₀, aT, a, r₀, r, gradR, l₀, l, RB, RU, Rp, Radj, NB, NU, Np, Nadj) #2720998044, c : Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Trial(v, B₀, adj₀, adjT, adjoint, RB, Radj, g, background, U₀, UT, p₀, pT, source, p, RU, Rp, gradP) #2171827683, F, u, w, y, h, a : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center(e, bounds, comparison, cost, product, stress) #1492196190, dual, x, d : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Coupled.Shift(e, split, complement, outside, resolved, center, stress, path) #1086374484
  uses Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center.interval
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Coupled.pure #2710233684 requires m : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.Measurements(basis, interval, trace, adjoint, detector, path, forward, tangent, start, launch, velocity, reverse, scalar, defect, NB, Np, NU, Nadj) #2570836869, assemble, low, high
  parameters H, V, X, W, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, j : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Jet(t₀, t, a₀, aT, a, r₀, r, gradR, l₀, l, RB, RU, Rp, Radj, NB, NU, Np, Nadj) #2720998044, c : Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Trial(v, B₀, adj₀, adjT, adjoint, RB, Radj, g, background, U₀, UT, p₀, pT, source, p, RU, Rp, gradP) #2171827683, F, u, w, h, a : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center(e, bounds, comparison, cost, product, stress) #1492196190, dual, x, d : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Coupled.Shift(e, split, complement, outside, resolved, center, stress, path) #1086374484
  uses Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center.interval
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.benchmark_iff #472544223 requires none
  parameters μ : Real(cauchy) #2459883004
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.Test.supports #604171579 requires test : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.Test(first, second, low, high, blocks) #1801354952, center, error, positive, schur : And(left, right) #2469061797, _inside
  parameters V, H, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, P : Submodule(toAddSubmonoid, smul_mem') #3743768967, v, a : Real(cauchy) #2459883004, χ : Real(cauchy) #2459883004, c : Real(cauchy) #2459883004, J, D, K, F, x
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.Test.supports_anisotropic #2993410503 requires test : Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.Test(first, second, low, high, blocks) #1801354952, center, error, _inside
  parameters V, H, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, P : Submodule(toAddSubmonoid, smul_mem') #3743768967, v, J, D, K, F, x
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.finite_grid_escape #1959284642 requires none
  parameters grid : Finset(val, nodup) #3492771019
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Inverse.stationary #3786803261 requires complete : CompleteSpace(complete) #1104353737, radius, smooth, residual, defect, variation, fit, strict
  parameters V, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, J, v, A : ContinuousLinearMap(toLinearMap, cont) #3610701927, ρ : Real(cauchy) #2459883004, Y : Real(cauchy) #2459883004, Z₀ : Real(cauchy) #2459883004, Z₁ : Real(cauchy) #2459883004
Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Inverse.projected_escape #3834372310 requires complete : CompleteSpace(complete) #1104353737, proj, miss, unit
  parameters V, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, P : ContinuousLinearMap(toLinearMap, cont) #3610701927, e
Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.late_jump #361690457 requires hh
  parameters h : Real(cauchy) #2459883004
Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.row_caps #2557473310 requires none
Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.trial_chain #307997173 requires tests, kinetic, terminal, launch, jb, jp, ju
  parameters V, R : Real(cauchy) #2459883004
Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.center_price #2336263977 requires e : Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.Chain(length, tests, kinetic, terminal, launch) #4081060656, trace, unit_reading, trial, time
  parameters H, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, c : Navier.Shear.Nonlinear.Column.Response(spend, roll, forced, passive, nonneg, budget) #2738387016, V, y : Real(cauchy) #2459883004, q, J : Real(cauchy) #2459883004
Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.Nearby.displayed #2329070217 requires e : Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.Nearby(original, center_tail, split, spend, tests, trace, reading, trial, time) #2317609423, hw, hz
  parameters H, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, c : Navier.Shear.Nonlinear.Column.Response(spend, roll, forced, passive, nonneg, budget) #2738387016, V, y : Real(cauchy) #2459883004, q, J : Real(cauchy) #2459883004, E, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, v, w, z
Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.grid_iff #2941923797 requires none
  parameters i
Navier.Shear.Nonlinear.Column.Ellipse.force #2925075814 requires test : Navier.Shear.Nonlinear.Column.Ellipse.Energy(pos, base, tangent) #71262107, b : Navier.Shear.Nonlinear.Column.Ellipse.Bounds(base, linear, strain, size, sup, meanSq) #1750545210, obs : Navier.Shear.Nonlinear.Column.Ellipse.Observation(size, trial, stress, time) #2248511271
  parameters a : Navier.Shear.Nonlinear.Column.Ellipse.Data(base, linear, strain, size, sup, meanSq) #3520574617, D : Real(cauchy) #2459883004, G : Real(cauchy) #2459883004, E : Real(cauchy) #2459883004, g : Real(cauchy) #2459883004, M : Real(cauchy) #2459883004, N : Real(cauchy) #2459883004, K : Real(cauchy) #2459883004
Navier.Shear.Nonlinear.Column.Ellipse.excluded #3848050383 requires base, large, point
  parameters X, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : NormedSpace(toModule, norm_smul_le) #1960937697, R, L, Q, b : Real(cauchy) #2459883004, r : Real(cauchy) #2459883004
Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough.unbounded #2037964632 requires hT, hr
  parameters T : Real(cauchy) #2459883004, r : Real(cauchy) #2459883004, R : Real(cauchy) #2459883004, K : Real(cauchy) #2459883004
Navier.Shear.Nonlinear.Column.Ensemble.Replay.budgets #1205855235 requires none
Navier.Shear.Nonlinear.Column.Ensemble.floor #2704069419 requires time
  parameters X, _ : AddCommGroup(toAddGroup, add_comm) #1685293216, _ : Module(toDistribMulAction, add_smul, zero_smul) #2603475376, T : Real(cauchy) #2459883004, C : Real(cauchy) #2459883004, D, test : Navier.Shear.Nonlinear.Column.Ensemble.Certificate(M, F, probes, field, V, W, paid, bound, chain, launch, terminal) #1448219969
  uses Navier.Shear.Nonlinear.Column.Ensemble.Replay.budgets
Navier.Shear.Nonlinear.Column.Ensemble.switch_jump #3168640705 requires time
  parameters T : Real(cauchy) #2459883004
  uses Navier.Shear.Nonlinear.Column.Ensemble.Replay.budgets
Navier.Shear.Nonlinear.Column.Reachable.Path.disk18 #3891869148 requires h : Navier.Shear.Nonlinear.Column.Reachable.Path(energy, gradient, modes, balance) #1927777333, time, energy
  parameters T : Real(cauchy) #2459883004, V, e, w, z
Navier.Shear.Nonlinear.Column.Reachable.sharp #1734364741 requires none
Navier.Shear.Nonlinear.Column.Reachable.disk104_escape #2591090423 requires none
Navier.Shear.Nonlinear.Column.Reachable.Correction.price104 #774210936 requires c : Navier.Shear.Nonlinear.Column.Reachable.Correction(low, gap, scalar, dissipation, storage, defect, step) #920561818, path : Navier.Shear.Nonlinear.Column.Reachable.Path(energy, gradient, modes, balance) #1927777333, time, s : Navier.Shear.Nonlinear.Column.Reachable.Scalar(norm, optimal, start, sensor, finish, source, balance) #3729625118, launch, initial, terminal
  parameters S : Finset(val, nodup) #3492771019, T : Real(cauchy) #2459883004, V, e, w, z, D, F, P, a : Real(cauchy) #2459883004, Y : Real(cauchy) #2459883004, x : Real(cauchy) #2459883004, y : Real(cauchy) #2459883004, I : Real(cauchy) #2459883004, E : Real(cauchy) #2459883004
Navier.Shear.Nonlinear.Column.Reachable.supports #1010724256 requires peak : Navier.Shear.Nonlinear.LinearPeak(time, coordinate, height, gap) #300463147, positive, fit, cover
  parameters T : Real(cauchy) #2459883004, K : Real(cauchy) #2459883004, M : Real(cauchy) #2459883004, N : Real(cauchy) #2459883004, H, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, c : Navier.Shear.Nonlinear.Column.Response(spend, roll, forced, passive, nonneg, budget) #2738387016, diagonal : Navier.Shear.Nonlinear.Column.DiagonalPath(toPassivePath, gap, continuous, detector, coupled) #636005415
Navier.Shear.Nonlinear.Column.Challenger.moments #1116011783 requires none
Navier.Shear.Nonlinear.Column.AuxiliaryShift.floor #723166189 requires time
  parameters T : Real(cauchy) #2459883004
Navier.Shear.Nonlinear.Column.AuxiliaryShift.select #3833712269 requires p : Navier.Shear.Nonlinear.Column.AuxiliaryShift.Orbit(continuous, bounds, decay, shifts) #920607629, time, bad
  parameters H, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, T : Real(cauchy) #2459883004, r, ι, x
Navier.Shear.Nonlinear.Column.Reduction.best #291873218 requires peak : Navier.Shear.Nonlinear.LinearPeak(time, coordinate, height, gap) #300463147, small
  parameters T : Real(cauchy) #2459883004, R : Real(cauchy) #2459883004, p : Navier.Shear.Nonlinear.Column.Reduction.Trace(m, n, cont, contN, phase, phaseN, terminal, heat, row) #601453772
Navier.Shear.Nonlinear.Column.Reduction.challenger #3226508941 requires peak : Navier.Shear.Nonlinear.LinearPeak(time, coordinate, height, gap) #300463147, spend, odd, passive, win, near
  parameters T : Real(cauchy) #2459883004, R : Real(cauchy) #2459883004, d : Real(cauchy) #2459883004, p : Navier.Shear.Nonlinear.Column.Reduction.Trace(m, n, cont, contN, phase, phaseN, terminal, heat, row) #601453772, A : Real(cauchy) #2459883004, c : Real(cauchy) #2459883004
Navier.Shear.Nonlinear.Column.Reduction.supports #1353876310 requires p : Navier.Shear.Nonlinear.Column.AuxiliaryShift.Orbit(continuous, bounds, decay, shifts) #920607629, peak : Navier.Shear.Nonlinear.LinearPeak(time, coordinate, height, gap) #300463147, cover
  parameters H, ι, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, r, x, T : Real(cauchy) #2459883004, diagonal, frame
Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.projection #3649990001 requires h : Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.Tests(storage, cumulative, residual, start, final, pos, grid) #1483811801, launch, residual, small
  parameters z : Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.Regime(ε, cap, budget, rate, radius, q, penalty, penalty_pos, positive, budget_pos, radius_pos, q_pos, absorb) #24936629, T : Real(cauchy) #2459883004, e : Real(cauchy) #2459883004, r : Real(cauchy) #2459883004, H, D, J, b : Real(cauchy) #2459883004
Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.eight #45090321 requires a : Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds(terminal, zero, trace, detector, cost, start, launch, adjoint, initial, velocity, reverse, scalar, defect, gradient, outside, center, stress) #2235355707, b : Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.Comparison(path, initial, residual, integral) #1342942015, low, high
  parameters H, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, full : Navier.Shear.Nonlinear.Column.Response(spend, roll, forced, passive, nonneg, budget) #2738387016, V, X, W, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, c : Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Trial(v, B₀, adj₀, adjT, adjoint, RB, Radj, g, background, U₀, UT, p₀, pT, source, p, RU, Rp, gradP) #2171827683, w, h, e : Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Tests(δ, δT, Z, P, q, gradQ, stress, split, spend, forced, forward, velocity, energy, trial, mixed, skew, poincare) #4218614055, T : Real(cauchy) #2459883004, A, D, J
  uses Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.work
Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.challenger #584260243 requires a : Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds(terminal, zero, trace, detector, cost, start, launch, adjoint, initial, velocity, reverse, scalar, defect, gradient, outside, center, stress) #2235355707, b : Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.Comparison(path, initial, residual, integral) #1342942015, low, high
  parameters H, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, full : Navier.Shear.Nonlinear.Column.Response(spend, roll, forced, passive, nonneg, budget) #2738387016, V, X, W, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, _ : NormedAddCommGroup(toNorm, toAddCommGroup, toMetricSpace, dist_eq) #1022754648, _ : InnerProductSpace(toNormedSpace, toInner, norm_sq_eq_re_inner, conj_inner_symm, add_left, smul_left) #1069782236, c : Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Trial(v, B₀, adj₀, adjT, adjoint, RB, Radj, g, background, U₀, UT, p₀, pT, source, p, RU, Rp, gradP) #2171827683, w, h, e : Navier.Shear.Nonlinear.Column.LaunchTail.BranchWork.Tests(δ, δT, Z, P, q, gradQ, stress, split, spend, forced, forward, velocity, energy, trial, mixed, skew, poincare) #4218614055, T : Real(cauchy) #2459883004, A, D, J
  uses Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.work
Obligations by consumer
bound shearAffineForce (1) Navier.Shear.Nonlinear.Column.Ellipse.excluded.large
bound shearAffineOffset (1) Navier.Shear.Nonlinear.Column.Ellipse.excluded.base
domain shearAffineRadius (1) Navier.Shear.Nonlinear.Column.Ellipse.excluded.point
bound shearAnisotropicDerivatives (1) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.Test.supports_anisotropic.test
domain shearBenchmarkLow (1) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Direction.benchmark.low
witness shearBlockAssembly (3) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.Measurements.bounds.assemble, Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Coupled.benchmark.assemble, Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Coupled.pure.assemble
domain shearBlockLow (2) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Coupled.benchmark.low, Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Coupled.pure.low
witness shearBlockMass (1) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.Measurements.bounds.mass
bound shearBlockMeasurements (3) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Block.Measurements.bounds.m, Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Coupled.benchmark.m, Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Coupled.pure.m
domain shearBlockRest (1) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Coupled.benchmark.rest
domain shearCellLength (2) Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.integrated.hh, Navier.Shear.Nonlinear.Column.LaunchTail.Replay.TwoPair.clipped_fails.hh
bound shearCenterMass (1) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center.four.mass
bound shearCenterTrace (1) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center.four.trace
domain shearChallengerHigh (1) Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.challenger.high
domain shearChallengerLow (1) Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.challenger.low
bound shearChallengerLower (1) Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.separation.challenger
bound shearChallengerMass (1) Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.refined.mass
bound shearChallengerPrice (1) Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.refined.trial
bound shearChallengerReading (1) Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.separation.second
witness shearChallengerSpend (3) Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.refined.spend, Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Center.four.spend, Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Drift.Orbit.curvature.spend
bound shearChallengerWork (2) Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.challenger.a, Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.challenger.a
domain shearClosedTime (2) Navier.Shear.Nonlinear.Column.AuxiliaryShift.floor.time, Navier.Shear.Nonlinear.Column.AuxiliaryShift.select.time
domain shearCompetitiveHigh (5) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Principal.benchmark.high, Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Coupled.benchmark.high, Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Coupled.pure.high, Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.eight.high, Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.challenger.high
domain shearCompetitiveLow (2) Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.eight.low, Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.challenger.low
domain shearComplete (1) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.validate.complete
witness shearCorrection (1) Navier.Shear.Nonlinear.Column.Reachable.Correction.price104.c
witness shearCorrectionCover (1) Navier.Shear.Nonlinear.Column.Reachable.supports.cover
bound shearCorrectionFit (1) Navier.Shear.Nonlinear.Column.Reachable.supports.fit
bound shearCorrectionInitial (1) Navier.Shear.Nonlinear.Column.Reachable.Correction.price104.initial
bound shearCorrectionLaunch (1) Navier.Shear.Nonlinear.Column.Reachable.Correction.price104.launch
domain shearCorrectionPositive (1) Navier.Shear.Nonlinear.Column.Reachable.supports.positive
bound shearCorrectionTerminal (1) Navier.Shear.Nonlinear.Column.Reachable.Correction.price104.terminal
witness shearCoverOrbit (1) Navier.Shear.Nonlinear.Column.Reduction.supports.p
witness shearDetectorEnergy (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Budget.endpoints.rev
witness shearDirectionCover (1) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.validate.cover
domain shearDriftRadius (1) Navier.Shear.Nonlinear.Column.Reduction.best.small
domain shearEightHigh (1) Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.wide.high
bound shearEightInterval (1) Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.separation.original
domain shearEightLow (1) Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.wide.low
bound shearEightMass (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.eight_pair.mass
bound shearEightPrice (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.eight_pair.trial
bound shearEightReading (1) Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.separation.first
witness shearEightSpend (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.eight_pair.spend
bound shearEightWork (3) Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.wide.a, Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.narrow.a, Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.eight.a
witness shearEllipseEnergy (1) Navier.Shear.Nonlinear.Column.Ellipse.force.test
bound shearEllipseMeasurements (1) Navier.Shear.Nonlinear.Column.Ellipse.force.b
witness shearEllipseStress (1) Navier.Shear.Nonlinear.Column.Ellipse.force.obs
bound shearEndpointErrors (2) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.eight_pair.h, Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.refined.h
domain shearEnsembleTime (2) Navier.Shear.Nonlinear.Column.Ensemble.floor.time, Navier.Shear.Nonlinear.Column.Ensemble.switch_jump.time
witness shearExactWork (1) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.validate.exactTrials
witness shearFiniteComparison (2) Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.eight.b, Navier.Shear.Nonlinear.Column.LaunchTail.Competitive.challenger.b
domain shearFiniteContact (1) Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.projection.small
bound shearFiniteDefect (1) Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.projection.residual
bound shearFiniteLaunch (1) Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.projection.launch
witness shearFiniteWeightTests (1) Navier.Shear.Nonlinear.Column.LaunchTail.CompetitivePath.projection.h
domain shearFirstContact (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.projection.small
domain shearGradientComplete (2) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Inverse.stationary.complete, Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Inverse.projected_escape.complete
bound shearInverseContraction (1) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Inverse.stationary.strict
bound shearInverseDefect (1) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Inverse.stationary.defect
bound shearInverseFit (1) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Inverse.stationary.fit
witness shearInverseMiss (1) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Inverse.projected_escape.miss
domain shearInverseProjection (1) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Inverse.projected_escape.proj
domain shearInverseRadius (1) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Inverse.stationary.radius
domain shearInverseSmooth (1) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Inverse.stationary.smooth
bound shearInverseStep (1) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Inverse.stationary.residual
domain shearInverseUnit (1) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Inverse.projected_escape.unit
bound shearInverseVariation (1) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Inverse.stationary.variation
witness shearInversion (1) Navier.Shear.Nonlinear.Column.Reduction.challenger.odd
bound shearLaunchStorage (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.projection.launch
domain shearLinearPeak (1) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Drift.Orbit.curvature.peak
domain shearLocalStorage (1) Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.control.small
domain shearMixedSign (1) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.Test.supports.positive
domain shearNarrowHigh (1) Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.narrow.high
domain shearNarrowLow (1) Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.narrow.low
witness shearNarrowPath (1) Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.narrow.b
domain shearOrbitPhase (1) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Drift.Orbit.curvature.small
bound shearOrbitPrice (1) Navier.Shear.Nonlinear.Column.Reduction.challenger.win
witness shearOrbitSpend (1) Navier.Shear.Nonlinear.Column.Reduction.challenger.spend
witness shearPanelChain (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.center_price.e
bound shearPanelDetectorJumps (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.trial_chain.jp
witness shearPanelEnergy (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.trial_chain.tests
domain shearPanelHigh (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.Nearby.displayed.hz
bound shearPanelHorizon (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.center_price.time
bound shearPanelKinetic (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.trial_chain.kinetic
bound shearPanelLaunch (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.trial_chain.launch
domain shearPanelLow (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.Nearby.displayed.hw
witness shearPanelNearby (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.Nearby.displayed.e
bound shearPanelPrice (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.center_price.trial
bound shearPanelReading (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.center_price.unit_reading
bound shearPanelScalarJumps (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.trial_chain.ju
bound shearPanelTerminal (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.trial_chain.terminal
bound shearPanelTrace (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.center_price.trace
bound shearPanelVelocityJumps (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.trial_chain.jb
bound shearPassivePrize (1) Navier.Shear.Nonlinear.Column.Reduction.challenger.passive
witness shearPath (1) Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.control.b
bound shearPathDefect (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.projection.residual
domain shearPositivePanel (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Panel.late_jump.hh
domain shearPositiveTime (1) Navier.Shear.Nonlinear.Column.Reachable.Path.disk18.time
domain shearPrincipalAmplitude (2) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Principal.margin.low, Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Principal.benchmark.low
bound shearPrincipalTangent (2) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Principal.margin.p, Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Principal.benchmark.p
domain shearReachableEnergy (1) Navier.Shear.Nonlinear.Column.Reachable.Path.disk18.energy
witness shearReachablePath (2) Navier.Shear.Nonlinear.Column.Reachable.Path.disk18.h, Navier.Shear.Nonlinear.Column.Reachable.Correction.price104.path
domain shearReachableTime (1) Navier.Shear.Nonlinear.Column.Reachable.Correction.price104.time
bound shearReadingError (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Budget.endpoints.unit
domain shearReductionPeak (4) Navier.Shear.Nonlinear.Column.Reachable.supports.peak, Navier.Shear.Nonlinear.Column.Reduction.best.peak, Navier.Shear.Nonlinear.Column.Reduction.challenger.peak, Navier.Shear.Nonlinear.Column.Reduction.supports.peak
witness shearRestrictedCover (1) Navier.Shear.Nonlinear.Column.Reduction.supports.cover
domain shearRoughNorm (1) Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough.unbounded.hr
domain shearRoughTime (1) Navier.Shear.Nonlinear.Column.LaunchTail.Replay.Rough.unbounded.hT
witness shearScalarBalance (1) Navier.Shear.Nonlinear.Column.Reachable.Correction.price104.s
witness shearScalarEnergy (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Budget.endpoints.fwd
witness shearShiftOrbit (1) Navier.Shear.Nonlinear.Column.AuxiliaryShift.select.p
domain shearSphere (1) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Direction.loss.sphere
witness shearTraceIdentity (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Budget.endpoints.trace
bound shearTrialBudget (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Budget.endpoints.h
witness shearVelocityEnergy (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPrice.Budget.endpoints.vel
domain shearVerticalPhase (1) Navier.Shear.Nonlinear.Column.Reduction.challenger.near
domain shearViolation (1) Navier.Shear.Nonlinear.Column.AuxiliaryShift.select.bad
witness shearWeakUpperSemicontinuity (1) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.validate.usc
witness shearWeightTests (1) Navier.Shear.Nonlinear.Column.LaunchTail.BranchPath.projection.h
witness shearWidePath (2) Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.wide.b, Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.challenger.b
bound shearWindowCenter (2) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.Test.supports.center, Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.Test.supports_anisotropic.center
bound shearWindowDerivatives (1) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.Test.supports.test
domain shearWindowPoint (2) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.Test.supports._inside, Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.Test.supports_anisotropic._inside
bound shearWindowReserve (2) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.Test.supports.error, Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.Test.supports_anisotropic.error
bound shearWindowSchur (1) Navier.Shear.Nonlinear.Column.LaunchTail.Curvature.Window.Test.supports.schur
bound shearWork (2) Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.work.a, Navier.Shear.Nonlinear.Column.LaunchTail.Nonvertical.Bounds.control.a
-/
#guard_msgs (info, whitespace := lax) in
run_cmd liftTermElabM do
  logInfo (← report)

end Navier.Evidence.Shear
