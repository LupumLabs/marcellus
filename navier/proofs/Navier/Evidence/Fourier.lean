import Navier.Evidence.Obligations
import Navier.SteadyInverseMeaning
import Navier.CyclicTail.Capture.Metric
import Navier.CyclicTail.Capture.Peak
import Navier.CyclicTail.MetricCrossing

/-!
# Fourier obligations

Each row describes one route. Use the composed endpoints to read the remaining
premises after a substitution. Direct proof references are useful navigation,
not an assertion that every input of the referenced result is still needed.

The inverse is for the decoded finite Galerkin operator. The metric exclusion
constrains the radius-four class. The peak concerns the weighted relaxation.
None of the three supplies the physical hypotheses of the others.
-/

namespace Navier.Evidence.Fourier

open Lean Elab Command Obligations
open Navier.SteadyInverseFixture Navier.FiniteFourierInverseReplay
open Navier.CyclicTail.Lattice.Relaxation Transient

set_option autoImplicit false

private def scan : List Input :=
  [⟨`he, .replay, `residualPass⟩, ⟨`ha, .replay, `inversePass⟩]

private def grid : List Input :=
  [⟨`outer, .bound, `outerGrid⟩, ⟨`late, .bound, `lateGrid⟩,
   ⟨`terminal, .bound, `terminalCap⟩, ⟨`fine, .bound, `fineGrid⟩]

private def contraction : Input := ⟨`terminal, .bound, `strictContraction⟩
private def lower : Input := ⟨`w, .witness, `forwardPolynomial⟩

private def retained : List Input := [
  ⟨`hs, .domain, `selfAdjoint⟩, ⟨`outside, .domain, `exteriorIdentity⟩,
  ⟨`comm, .domain, `checkerSymmetry⟩, ⟨`scale, .bound, `metricScale⟩,
  ⟨`core, .bound, `schurMargin⟩]

private def cutoff : Input := ⟨`hN, .domain, `cutoff⟩

def claims : List Claim := [
  ⟨``Archive.replay_of_scan, scan⟩,
  ⟨``physicalInverse_of_archiveReplay, [⟨`replay, .witness, `matrixReplay⟩]⟩,
  ⟨``physicalInverse_of_scan, scan⟩,
  ⟨``OrbitBlock.shear_metric_four, [
    ⟨`h, .domain, `orbitMetric⟩, ⟨`hx, .domain, `nonzeroInput⟩,
    ⟨`loss, .bound, `lossFloor⟩, ⟨`cap, .bound, `responseCap⟩]⟩,
  ⟨``OrbitBlock.shear_metric_finite, [⟨`h, .domain, `orbitMetric⟩, ⟨`cert, .witness, `rationalMoments⟩]⟩,
  ⟨``shear_metric_strict, cutoff :: retained ++ [⟨`bound, .bound, `crossingNorm⟩]⟩,
  ⟨``shear_metric_crossing_sq, retained ++ [⟨`hp, .domain, `retainedInput⟩]⟩,
  ⟨``shear_metric_strict_of_core, cutoff :: retained⟩,
  ⟨``drift_tail, []⟩,
  ⟨``first_signed_node, []⟩,
  ⟨``peak_cell_sound, [
    ⟨`run, .replay, `cellAcceptance⟩, ⟨`hu, .domain, `positiveUnit⟩,
    ⟨`width, .bound, `cellWidth⟩, ⟨`left, .bound, `endpointCap⟩, ⟨`right, .bound, `endpointCap⟩,
    ⟨`cap, .bound, `endpointScale⟩, ⟨`ht, .domain, `insideCell⟩]⟩,
  ⟨``PeakNodes.of_refined_grid, grid⟩,
  ⟨``ForwardWitness.lower, [lower]⟩,
  ⟨``PeakNodes.enclosure, [⟨`h, .bound, `coarseGrid⟩, ⟨`lower, .bound, `lowerSample⟩]⟩,
  ⟨``PeakNodes.refined, [⟨`h, .bound, `coarseGrid⟩, ⟨`fine, .bound, `fineGrid⟩]⟩,
  ⟨``cyclic_tail_round, [⟨`h, .bound, `coarseGrid⟩, lower, ⟨`fine, .bound, `fineGrid⟩]⟩,
  ⟨``cyclic_tail_reduced, lower :: grid⟩,
  ⟨``peak_extremizer, [contraction]⟩,
  ⟨``peak_subseq, [contraction, ⟨`time, .domain, `nonnegativeTimes⟩, ⟨`amp, .domain, `amplitudes⟩,
    ⟨`unit, .domain, `unitInputs⟩, ⟨`near, .domain, `maximizingSequence⟩]⟩,
  ⟨``peak_optimizers_compact, [contraction]⟩,
  ⟨``peak_optimizer_stationary, [contraction, ⟨`h, .domain, `optimizer⟩]⟩,
  ⟨``peak_stability, [contraction, ⟨`ho, .domain, `openSet⟩, ⟨`cover, .domain, `cover⟩]⟩,
  ⟨``PeakNodes.stability_window, [
    ⟨`nodes, .bound, `coarseGrid⟩, lower, ⟨`hε, .domain, `positiveTolerance⟩]⟩,
  ⟨``ratePeak_strictConvex, [⟨`node, .bound, `terminalCap⟩]⟩,
  ⟨``PeakNodes.rate_window, [⟨`nodes, .bound, `coarseGrid⟩, ⟨`lower, .bound, `lowerSample⟩]⟩]

def definitions : List Name :=
  [``hasCanonicalHeader, ``Archive.numerator, ``Archive.scan, ``jacobianNumerator,
    ``Bounds.residualPass, ``Bounds.inversePass, ``FiniteFourierInverseCompression.physicalJacobian,
    ``peakOptimizers, ``peakLower, ``peak, ``halfCrossing]

def report : MetaM String := do
  let rows ← definitions.mapM fun n => definitionRow n
  return "\n".intercalate (rows ++ [← inventory claims])

/--
info: Navier.SteadyInverseFixture.hasCanonicalHeader #3883871921
Navier.SteadyInverseFixture.Archive.numerator #2686661570
Navier.SteadyInverseFixture.Archive.scan #1462977682
Navier.SteadyInverseFixture.jacobianNumerator #4025012270
Navier.FiniteFourierInverseReplay.Bounds.residualPass #3150058061
Navier.FiniteFourierInverseReplay.Bounds.inversePass #3001664811
Navier.FiniteFourierInverseCompression.physicalJacobian #2495266144
Navier.CyclicTail.Lattice.Relaxation.Transient.peakOptimizers #3161049537
Navier.CyclicTail.Lattice.Relaxation.Transient.peakLower #253350536
Navier.CyclicTail.Lattice.Relaxation.Transient.peak #1515779092
Navier.CyclicTail.Lattice.Relaxation.halfCrossing #1443924285
Navier.SteadyInverseFixture.Archive.replay_of_scan #2653672414 requires he, ha
  parameters archive : Navier.SteadyInverseFixture.Archive(raw, size_eq, header) #2901114136
Navier.SteadyInverseFixture.physicalInverse_of_archiveReplay #1812154743 requires replay :
    Navier.FiniteFourierInverseReplay.Replay(weight_pos, weight_dvd, residual_row, residual_col,
    inverse_row, inverse_col, residual_gate, inverse_gate) #991364772
  parameters archive : Navier.SteadyInverseFixture.Archive(raw, size_eq, header) #2901114136, bounds :
    Navier.FiniteFourierInverseReplay.Bounds(eRow, eCol, aRow, aCol) #1272088259
Navier.SteadyInverseFixture.physicalInverse_of_scan #1254465624 requires he, ha
  parameters archive : Navier.SteadyInverseFixture.Archive(raw, size_eq, header) #2901114136
  uses Navier.SteadyInverseFixture.physicalInverse_of_archiveReplay,
    Navier.SteadyInverseFixture.Archive.replay_of_scan
Navier.CyclicTail.Lattice.Relaxation.OrbitBlock.shear_metric_four #807258842 requires h :
    Navier.CyclicTail.Lattice.Relaxation.CommonMetric(positive, ordered, selfAdjoint, scale, dissipation)
    #1249676405, hx, loss, cap
  parameters m : Real(cauchy) #2459883004, b : Real(cauchy) #2459883004, B :
    Navier.CyclicTail.Lattice.Relaxation.OrbitBlock(entry, symm, support, parity, cyclic) #1211564081, x :
    Subtype(val, property) #3221104705
Navier.CyclicTail.Lattice.Relaxation.OrbitBlock.shear_metric_finite #2965868012 requires h :
    Navier.CyclicTail.Lattice.Relaxation.CommonMetric(positive, ordered, selfAdjoint, scale, dissipation)
    #1249676405, cert : Navier.CyclicTail.Lattice.Relaxation.FullImage.Certificate(positive, deficit,
    bounds) #3610786090
  parameters m : Real(cauchy) #2459883004, b : Real(cauchy) #2459883004, B :
    Navier.CyclicTail.Lattice.Relaxation.OrbitBlock(entry, symm, support, parity, cyclic) #1211564081, f
  uses Navier.CyclicTail.Lattice.Relaxation.OrbitBlock.shear_metric_four
Navier.CyclicTail.Lattice.Relaxation.shear_metric_strict #3499526654 requires hN, hs, outside, comm, scale, core,
    bound (nested proof binders: 2)
  parameters N, M : ContinuousLinearMap(toLinearMap, cont) #3610701927
Navier.CyclicTail.Lattice.Relaxation.shear_metric_crossing_sq #299071895 requires hs, outside, comm, scale, core, hp
  parameters N, M : ContinuousLinearMap(toLinearMap, cont) #3610701927, p : Subtype(val, property)
    #3221104705
Navier.CyclicTail.Lattice.Relaxation.shear_metric_strict_of_core #375538761 requires hN, hs, outside, comm, scale,
    core (nested proof binders: 2)
  parameters N, M : ContinuousLinearMap(toLinearMap, cont) #3610701927
  uses Navier.CyclicTail.Lattice.Relaxation.shear_metric_crossing_sq,
    Navier.CyclicTail.Lattice.Relaxation.shear_metric_strict
Navier.CyclicTail.Lattice.Relaxation.Transient.drift_tail #3395186189 requires none
  parameters n
Navier.CyclicTail.Lattice.Relaxation.Transient.first_signed_node #2922625194 requires none
Navier.CyclicTail.Lattice.Relaxation.Transient.peak_cell_sound #1077479357 requires run, hu, width, left,
    right, cap, ht
  parameters n, e, b, l : Real(cauchy) #2459883004, r : Real(cauchy) #2459883004, t : Real(cauchy)
    #2459883004, c : Real(cauchy) #2459883004, u : Real(cauchy) #2459883004
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.of_refined_grid #2171443476 requires outer, late,
    terminal, fine
  uses Navier.CyclicTail.Lattice.Relaxation.Transient.first_signed_node
Navier.CyclicTail.Lattice.Relaxation.Transient.ForwardWitness.lower #3033256388 requires w :
    Navier.CyclicTail.Lattice.Relaxation.Transient.ForwardWitness(input, stop, coeff, budget, evaluation,
    output, scalar, margin) #2988741175
  parameters d : Navier.CyclicTail.Lattice.Relaxation.Transient.ForwardData(c, r, y, yn, elo, evalerr,
    eps) #2750950974
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.enclosure #1793587850 requires h :
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes(signed, late, terminal) #2466333983, lower
    (nested proof binders: 3)
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.refined #4036395753 requires h :
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes(signed, late, terminal) #2466333983, fine
  uses Navier.CyclicTail.Lattice.Relaxation.Transient.peak_cell_sound
Navier.CyclicTail.Lattice.Relaxation.Transient.cyclic_tail_round #3290366107 requires h :
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes(signed, late, terminal) #2466333983, w :
    Navier.CyclicTail.Lattice.Relaxation.Transient.ForwardWitness(input, stop, coeff, budget, evaluation,
    output, scalar, margin) #2988741175, fine (nested proof binders: 3)
  parameters d : Navier.CyclicTail.Lattice.Relaxation.Transient.ForwardData(c, r, y, yn, elo, evalerr,
    eps) #2750950974
  uses Navier.CyclicTail.Lattice.Relaxation.Transient.ForwardWitness.lower,
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.enclosure,
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.refined
Navier.CyclicTail.Lattice.Relaxation.Transient.cyclic_tail_reduced #3015493124 requires w :
    Navier.CyclicTail.Lattice.Relaxation.Transient.ForwardWitness(input, stop, coeff, budget, evaluation,
    output, scalar, margin) #2988741175, outer, late, terminal, fine (nested proof binders: 3)
  parameters d : Navier.CyclicTail.Lattice.Relaxation.Transient.ForwardData(c, r, y, yn, elo, evalerr,
    eps) #2750950974
  uses Navier.CyclicTail.Lattice.Relaxation.Transient.cyclic_tail_round,
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.of_refined_grid
Navier.CyclicTail.Lattice.Relaxation.Transient.peak_extremizer #988163108 requires terminal
Navier.CyclicTail.Lattice.Relaxation.Transient.peak_subseq #1273270780 requires terminal, time, amp, unit,
    near
  parameters t, a, x
Navier.CyclicTail.Lattice.Relaxation.Transient.peak_optimizers_compact #2705945614 requires terminal
  uses Navier.CyclicTail.Lattice.Relaxation.Transient.peak_extremizer,
    Navier.CyclicTail.Lattice.Relaxation.Transient.peak_subseq
Navier.CyclicTail.Lattice.Relaxation.Transient.peak_optimizer_stationary #2221253368 requires terminal, h
  parameters t : Real(cauchy) #2459883004, a : Real(cauchy) #2459883004, x : Subtype(val, property)
    #3221104705
  uses Navier.CyclicTail.Lattice.Relaxation.Transient.peak_subseq
Navier.CyclicTail.Lattice.Relaxation.Transient.peak_stability #3367604371 requires terminal, ho, cover
  parameters U
  uses Navier.CyclicTail.Lattice.Relaxation.Transient.peak_subseq
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.stability_window #2463135788 requires nodes :
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes(signed, late, terminal) #2466333983, w :
    Navier.CyclicTail.Lattice.Relaxation.Transient.ForwardWitness(input, stop, coeff, budget, evaluation,
    output, scalar, margin) #2988741175, hε
  parameters d : Navier.CyclicTail.Lattice.Relaxation.Transient.ForwardData(c, r, y, yn, elo, evalerr,
    eps) #2750950974, ε : Real(cauchy) #2459883004
  uses Navier.CyclicTail.Lattice.Relaxation.Transient.peak_stability,
    Navier.CyclicTail.Lattice.Relaxation.Transient.ForwardWitness.lower,
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.enclosure
Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeak_strictConvex #988109231 requires node
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.rate_window #1964620163 requires nodes :
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes(signed, late, terminal) #2466333983, lower
  uses Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.enclosure
Obligations by consumer
domain amplitudes (1) Navier.CyclicTail.Lattice.Relaxation.Transient.peak_subseq.amp
replay cellAcceptance (1) Navier.CyclicTail.Lattice.Relaxation.Transient.peak_cell_sound.run
bound cellWidth (1) Navier.CyclicTail.Lattice.Relaxation.Transient.peak_cell_sound.width
domain checkerSymmetry (3) Navier.CyclicTail.Lattice.Relaxation.shear_metric_strict.comm,
    Navier.CyclicTail.Lattice.Relaxation.shear_metric_crossing_sq.comm,
    Navier.CyclicTail.Lattice.Relaxation.shear_metric_strict_of_core.comm
bound coarseGrid (5) Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.enclosure.h,
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.refined.h,
    Navier.CyclicTail.Lattice.Relaxation.Transient.cyclic_tail_round.h,
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.stability_window.nodes,
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.rate_window.nodes
domain cover (1) Navier.CyclicTail.Lattice.Relaxation.Transient.peak_stability.cover
bound crossingNorm (1) Navier.CyclicTail.Lattice.Relaxation.shear_metric_strict.bound
domain cutoff (2) Navier.CyclicTail.Lattice.Relaxation.shear_metric_strict.hN,
    Navier.CyclicTail.Lattice.Relaxation.shear_metric_strict_of_core.hN
bound endpointCap (2) Navier.CyclicTail.Lattice.Relaxation.Transient.peak_cell_sound.left,
    Navier.CyclicTail.Lattice.Relaxation.Transient.peak_cell_sound.right
bound endpointScale (1) Navier.CyclicTail.Lattice.Relaxation.Transient.peak_cell_sound.cap
domain exteriorIdentity (3) Navier.CyclicTail.Lattice.Relaxation.shear_metric_strict.outside,
    Navier.CyclicTail.Lattice.Relaxation.shear_metric_crossing_sq.outside,
    Navier.CyclicTail.Lattice.Relaxation.shear_metric_strict_of_core.outside
bound fineGrid (4) Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.of_refined_grid.fine,
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.refined.fine,
    Navier.CyclicTail.Lattice.Relaxation.Transient.cyclic_tail_round.fine,
    Navier.CyclicTail.Lattice.Relaxation.Transient.cyclic_tail_reduced.fine
witness forwardPolynomial (4) Navier.CyclicTail.Lattice.Relaxation.Transient.ForwardWitness.lower.w,
    Navier.CyclicTail.Lattice.Relaxation.Transient.cyclic_tail_round.w,
    Navier.CyclicTail.Lattice.Relaxation.Transient.cyclic_tail_reduced.w,
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.stability_window.w
domain insideCell (1) Navier.CyclicTail.Lattice.Relaxation.Transient.peak_cell_sound.ht
replay inversePass (2) Navier.SteadyInverseFixture.Archive.replay_of_scan.ha,
    Navier.SteadyInverseFixture.physicalInverse_of_scan.ha
bound lateGrid (2) Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.of_refined_grid.late,
    Navier.CyclicTail.Lattice.Relaxation.Transient.cyclic_tail_reduced.late
bound lossFloor (1) Navier.CyclicTail.Lattice.Relaxation.OrbitBlock.shear_metric_four.loss
bound lowerSample (2) Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.enclosure.lower,
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.rate_window.lower
witness matrixReplay (1) Navier.SteadyInverseFixture.physicalInverse_of_archiveReplay.replay
domain maximizingSequence (1) Navier.CyclicTail.Lattice.Relaxation.Transient.peak_subseq.near
bound metricScale (3) Navier.CyclicTail.Lattice.Relaxation.shear_metric_strict.scale,
    Navier.CyclicTail.Lattice.Relaxation.shear_metric_crossing_sq.scale,
    Navier.CyclicTail.Lattice.Relaxation.shear_metric_strict_of_core.scale
domain nonnegativeTimes (1) Navier.CyclicTail.Lattice.Relaxation.Transient.peak_subseq.time
domain nonzeroInput (1) Navier.CyclicTail.Lattice.Relaxation.OrbitBlock.shear_metric_four.hx
domain openSet (1) Navier.CyclicTail.Lattice.Relaxation.Transient.peak_stability.ho
domain optimizer (1) Navier.CyclicTail.Lattice.Relaxation.Transient.peak_optimizer_stationary.h
domain orbitMetric (2) Navier.CyclicTail.Lattice.Relaxation.OrbitBlock.shear_metric_four.h,
    Navier.CyclicTail.Lattice.Relaxation.OrbitBlock.shear_metric_finite.h
bound outerGrid (2) Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.of_refined_grid.outer,
    Navier.CyclicTail.Lattice.Relaxation.Transient.cyclic_tail_reduced.outer
domain positiveTolerance (1) Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.stability_window.hε
domain positiveUnit (1) Navier.CyclicTail.Lattice.Relaxation.Transient.peak_cell_sound.hu
witness rationalMoments (1) Navier.CyclicTail.Lattice.Relaxation.OrbitBlock.shear_metric_finite.cert
replay residualPass (2) Navier.SteadyInverseFixture.Archive.replay_of_scan.he,
    Navier.SteadyInverseFixture.physicalInverse_of_scan.he
bound responseCap (1) Navier.CyclicTail.Lattice.Relaxation.OrbitBlock.shear_metric_four.cap
domain retainedInput (1) Navier.CyclicTail.Lattice.Relaxation.shear_metric_crossing_sq.hp
bound schurMargin (3) Navier.CyclicTail.Lattice.Relaxation.shear_metric_strict.core,
    Navier.CyclicTail.Lattice.Relaxation.shear_metric_crossing_sq.core,
    Navier.CyclicTail.Lattice.Relaxation.shear_metric_strict_of_core.core
domain selfAdjoint (3) Navier.CyclicTail.Lattice.Relaxation.shear_metric_strict.hs,
    Navier.CyclicTail.Lattice.Relaxation.shear_metric_crossing_sq.hs,
    Navier.CyclicTail.Lattice.Relaxation.shear_metric_strict_of_core.hs
bound strictContraction (5) Navier.CyclicTail.Lattice.Relaxation.Transient.peak_extremizer.terminal,
    Navier.CyclicTail.Lattice.Relaxation.Transient.peak_subseq.terminal,
    Navier.CyclicTail.Lattice.Relaxation.Transient.peak_optimizers_compact.terminal,
    Navier.CyclicTail.Lattice.Relaxation.Transient.peak_optimizer_stationary.terminal,
    Navier.CyclicTail.Lattice.Relaxation.Transient.peak_stability.terminal
bound terminalCap (3) Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.of_refined_grid.terminal,
    Navier.CyclicTail.Lattice.Relaxation.Transient.cyclic_tail_reduced.terminal,
    Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeak_strictConvex.node
domain unitInputs (1) Navier.CyclicTail.Lattice.Relaxation.Transient.peak_subseq.unit
-/
#guard_msgs (info, whitespace := lax) in
run_cmd liftTermElabM do
  logInfo (← report)

end Navier.Evidence.Fourier
