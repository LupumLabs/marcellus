import Navier.Evidence.Obligations
import Navier.CyclicTail.PeakComplexity
import Navier.CyclicTail.PeakLedger
import Navier.CyclicTail.PeakSensitivity
import Navier.CyclicTail.PeakTimes
import Navier.CyclicTail.SectorPeak

/-!
# Peak times and common norms for the weighted relaxation

The orbit norm uses a supremum. A quadratic maximum requires an active
piece at every input. The open ray allows the finite index set to vary.
For one fixed finite set the closed ray also requires feasibility.

Strict contraction at time 7/10 suffices for finiteness of the winning
times. For continuation, the concrete sector uses projected nodes and
outer heights in addition to local curvature.
The explicit cost 1.017 uses the stronger upper grid in `PeakNodes`.
-/

namespace Navier.Evidence.Peak

open Lean Elab Command Obligations
open Navier.CyclicTail.Lattice.Relaxation.Transient

set_option autoImplicit false

private def contraction : Input := ⟨`terminal, .bound, `strictContraction⟩
private def grid : Input := ⟨`h, .bound, `coarseGrid⟩
private def gauge : Input := ⟨`h, .domain, `commonGauge⟩
private def sharp : Input := ⟨`hp, .domain, `sharpGauge⟩
private def countable : Input := ⟨`countable, .domain, `countablePieces⟩
private def finite : Input := ⟨`finite, .domain, `finitePieces⟩
private def nonzero : Input := ⟨`nonzero, .domain, `nonzeroSteps⟩

def claims : List Claim := [
  ⟨``PeakGauge.peak_le, [gauge]⟩,
  ⟨``orbitGauge_minimal, [
    ⟨`lower, .bound, `gaugeDomination⟩, ⟨`contract, .bound, `gainContraction⟩]⟩,
  ⟨``orbitGauge_attained, [contraction]⟩,
  ⟨``orbitGauge_countable, [contraction]⟩,
  ⟨``orbitGauge_spec, [contraction]⟩,
  ⟨``weightedFlow_apply_analytic, []⟩,
  ⟨``SharpGauge.plateau, [sharp, contraction]⟩,
  ⟨``SharpGauge.analytic_gap, [countable, sharp, contraction,
    ⟨`mono, .domain, `strictRescaling⟩, ⟨`analytic, .domain, `analyticPieces⟩,
    ⟨`below, .bound, `analyticMinorants⟩]⟩,
  ⟨``SharpGauge.quadratic_gap, [countable, sharp, contraction,
    ⟨`below, .bound, `quadraticMinorants⟩]⟩,
  ⟨``eulerFamily_spec, [contraction, nonzero, ⟨`small, .bound, `stepSize⟩,
    ⟨`hε, .domain, `nonnegativeTolerance⟩, ⟨`slack, .bound, `terminalSlack⟩,
    ⟨`budget, .bound, `eulerError⟩]⟩,
  ⟨``eventually_eulerFamily, [contraction, ⟨`cost, .domain, `abovePeak⟩]⟩,
  ⟨``envelope_quadratic, [⟨`nonempty, .domain, `nonemptyEnvelope⟩]⟩,
  ⟨``PeakGauge.strict_of_quadratic, [gauge, contraction, countable,
    ⟨`repr, .witness, `quadraticRepresentation⟩]⟩,
  ⟨``finite_quadratic_iff, [contraction]⟩,
  ⟨``PeakNodes.euler_bound, [grid, nonzero, ⟨`size, .domain, `sufficientSteps⟩]⟩,
  ⟨``PeakNodes.envelope_gap, [grid]⟩,
  ⟨``quadraticCosts_compact, [⟨`nonempty, .domain, `nonemptyCostIndex⟩]⟩,
  ⟨``quadraticCosts_ray, [contraction, finite, ⟨`feasible, .witness, `feasibleCost⟩]⟩,
  ⟨``fixed_piece_gap, [contraction, finite]⟩,
  ⟨``pieces_tendsto_atTop, [contraction, ⟨`finite, .domain, `finitePieceSequence⟩,
    ⟨`cost, .witness, `feasibleCosts⟩, ⟨`lim, .domain, `costsApproachPeak⟩]⟩,
  ⟨``ratePeakTimes_finite, [
    ⟨`pos, .domain, `positiveHorizon⟩, ⟨`term, .bound, `negativeTerminalScore⟩]⟩,
  ⟨``peakTimes_finite, [contraction]⟩,
  ⟨``PeakNodes.unique_of_sector, [grid, ⟨`cell, .bound, `sectorCurvature⟩,
    ⟨`high, .bound, `sectorHeight⟩, ⟨`positive, .domain, `positiveSectorGain⟩,
    ⟨`included, .bound, `sectorInclusion⟩, ⟨`rivals, .bound, `rivalExclusion⟩,
    ⟨`outside, .bound, `sectorExclusion⟩]⟩,
  ⟨``Symmetry.norm_flow, []⟩,
  ⟨``ratePeak_strongConvex, [⟨`node, .bound, `terminalCap⟩]⟩,
  ⟨``RivalNodes.ceiling, [⟨`h, .bound, `rivalNodes⟩, ⟨`ht, .domain, `comparisonWindow⟩]⟩,
  ⟨``HeightTest.bound, [⟨`h, .bound, `heightTest⟩]⟩,
  ⟨``PeakNodes.continuation_of_heights, [grid, ⟨`nodes, .bound, `rivalNodes⟩,
    ⟨`outer, .bound, `outerHeights⟩, ⟨`cell, .bound, `fixedSectorCurvature⟩,
    ⟨`lower, .bound, `logCurvatureFloor⟩, ⟨`rate, .domain, `continuationRate⟩]⟩]

def definitions : List Name :=
  [``gainMap, ``orbitGauge, ``Navier.Analysis.envelope, ``Navier.Analysis.powerFamily,
    ``eulerFamily, ``QuadraticMaximum, ``quadraticCosts, ``rateScore, ``RatePeakTime, ``logRatePeak,
    ``Symmetry.candidate, ``Symmetry.rivals, ``RivalNodes, ``candidateFlow, ``candidateGainSq,
    ``HeightTest]

def report : MetaM String := do
  let rows ← definitions.mapM fun n => definitionRow n
  return "\n".intercalate (rows ++ [← inventory claims])

/--
info: Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap #3292530025
Navier.CyclicTail.Lattice.Relaxation.Transient.orbitGauge #1415679890
Navier.Analysis.envelope #4030164454
Navier.Analysis.powerFamily #3127068927
Navier.CyclicTail.Lattice.Relaxation.Transient.eulerFamily #3702220292
Navier.CyclicTail.Lattice.Relaxation.Transient.QuadraticMaximum #3059944133
Navier.CyclicTail.Lattice.Relaxation.Transient.quadraticCosts #228073734
Navier.CyclicTail.Lattice.Relaxation.Transient.rateScore #710896466
Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime #1602138272
Navier.CyclicTail.Lattice.Relaxation.Transient.logRatePeak #3991120376
Navier.CyclicTail.Lattice.Relaxation.Transient.Symmetry.candidate #696910261
Navier.CyclicTail.Lattice.Relaxation.Transient.Symmetry.rivals #3964466814
Navier.CyclicTail.Lattice.Relaxation.Transient.RivalNodes #1372173617
Navier.CyclicTail.Lattice.Relaxation.Transient.candidateFlow #1870774951
Navier.CyclicTail.Lattice.Relaxation.Transient.candidateGainSq #1935675983
Navier.CyclicTail.Lattice.Relaxation.Transient.HeightTest #2905987058
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakGauge.peak_le #3107718491 requires h :
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakGauge(lower, upper, add, smul, contract)
    #1577995275
  parameters p, C : Real(cauchy) #2459883004
Navier.CyclicTail.Lattice.Relaxation.Transient.orbitGauge_minimal #4112606188 requires lower, contract
  parameters p, x : Subtype(val, property) #3221104705
Navier.CyclicTail.Lattice.Relaxation.Transient.orbitGauge_attained #3155521690 requires terminal
  parameters x : Subtype(val, property) #3221104705
Navier.CyclicTail.Lattice.Relaxation.Transient.orbitGauge_countable #2626194195 requires terminal
  uses Navier.CyclicTail.Lattice.Relaxation.Transient.orbitGauge_attained
Navier.CyclicTail.Lattice.Relaxation.Transient.orbitGauge_spec #598210824 requires terminal
  uses Navier.CyclicTail.Lattice.Relaxation.Transient.orbitGauge_attained
Navier.CyclicTail.Lattice.Relaxation.Transient.weightedFlow_apply_analytic #2942200338 requires none
  parameters x : Subtype(val, property) #3221104705, t : Real(cauchy) #2459883004
Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge.plateau #2561339365 requires hp :
    Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge(lower, upper, noninc) #1681207434, terminal
  parameters p
Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge.analytic_gap #2474194970 requires countable :
    Countable(exists_injective_nat') #343770421, hp :
    Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge(lower, upper, noninc) #1681207434,
    terminal, mono, analytic, below
  parameters p, ι, φ, f
  uses Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge.plateau
Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge.quadratic_gap #3869562657 requires countable :
    Countable(exists_injective_nat') #343770421, hp :
    Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge(lower, upper, noninc) #1681207434,
    terminal, below
  parameters p, ι, M
  uses Navier.CyclicTail.Lattice.Relaxation.Transient.weightedFlow_apply_analytic,
    Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge.analytic_gap
Navier.CyclicTail.Lattice.Relaxation.Transient.eulerFamily_spec #3582396336 requires terminal, nonzero :
    NeZero(out) #3403477986, small, hε, slack, budget
  parameters n, ε : Real(cauchy) #2459883004
  uses Navier.CyclicTail.Lattice.Relaxation.Transient.orbitGauge_minimal,
    Navier.CyclicTail.Lattice.Relaxation.Transient.orbitGauge_spec
Navier.CyclicTail.Lattice.Relaxation.Transient.eventually_eulerFamily #2703376735 requires terminal,
    cost
  parameters C : Real(cauchy) #2459883004
  uses Navier.CyclicTail.Lattice.Relaxation.Transient.eulerFamily_spec
Navier.CyclicTail.Lattice.Relaxation.Transient.envelope_quadratic #2620374701 requires nonempty
  parameters ι, indices : Fintype(elems, complete) #1170410238, F
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakGauge.strict_of_quadratic #3232278123 requires h :
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakGauge(lower, upper, add, smul, contract)
    #1577995275, terminal, countable : Countable(exists_injective_nat') #343770421, repr
  parameters p, C : Real(cauchy) #2459883004, ι
  uses Navier.CyclicTail.Lattice.Relaxation.Transient.PeakGauge.peak_le,
    Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge.quadratic_gap
Navier.CyclicTail.Lattice.Relaxation.Transient.finite_quadratic_iff #3177205053 requires terminal
  parameters C : Real(cauchy) #2459883004
  uses Navier.CyclicTail.Lattice.Relaxation.Transient.envelope_quadratic,
    Navier.CyclicTail.Lattice.Relaxation.Transient.eventually_eulerFamily,
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakGauge.strict_of_quadratic
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.euler_bound #3004176234 requires h :
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes(signed, late, terminal) #2466333983, nonzero
    : NeZero(out) #3403477986, size
  parameters n
  uses Navier.CyclicTail.Lattice.Relaxation.Transient.eulerFamily_spec
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.envelope_gap #78374716 requires h :
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes(signed, late, terminal) #2466333983 (nested
    proof binders: 1)
  uses Navier.CyclicTail.Lattice.Relaxation.Transient.envelope_quadratic,
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.euler_bound
Navier.CyclicTail.Lattice.Relaxation.Transient.quadraticCosts_compact #1152908433 requires nonempty
  parameters ι, indices : Fintype(elems, complete) #1170410238, K : Real(cauchy) #2459883004
Navier.CyclicTail.Lattice.Relaxation.Transient.quadraticCosts_ray #3391003073 requires terminal, finite,
    feasible
  parameters ι
  uses Navier.CyclicTail.Lattice.Relaxation.Transient.quadraticCosts_compact,
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakGauge.peak_le,
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakGauge.strict_of_quadratic
Navier.CyclicTail.Lattice.Relaxation.Transient.fixed_piece_gap #4005867173 requires terminal, finite
  parameters ι
  uses Navier.CyclicTail.Lattice.Relaxation.Transient.quadraticCosts_ray
Navier.CyclicTail.Lattice.Relaxation.Transient.pieces_tendsto_atTop #295737480 requires terminal,
    finite, cost, lim
  parameters I, C
  uses Navier.CyclicTail.Lattice.Relaxation.Transient.fixed_piece_gap
Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeakTimes_finite #1803931852 requires pos, term
  parameters r : Real(cauchy) #2459883004, T : Real(cauchy) #2459883004
Navier.CyclicTail.Lattice.Relaxation.Transient.peakTimes_finite #3608149168 requires terminal
  uses Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeakTimes_finite
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.unique_of_sector #3499151951 requires h :
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes(signed, late, terminal) #2466333983,
    cell : Navier.Analysis.PeakCell.Certificate(center, positive, smooth, smooth', curvature, slope,
    margin) #4180238298, high, positive, included, rivals, outside
  parameters μ
Navier.CyclicTail.Lattice.Relaxation.Transient.Symmetry.norm_flow #2032685254 requires none
  parameters t : Real(cauchy) #2459883004
Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeak_strongConvex #4215896567 requires node
Navier.CyclicTail.Lattice.Relaxation.Transient.RivalNodes.ceiling #3078987781 requires h, ht
  parameters t : Real(cauchy) #2459883004
Navier.CyclicTail.Lattice.Relaxation.Transient.HeightTest.bound #3588444097 requires h
  parameters t : Real(cauchy) #2459883004, L : Real(cauchy) #2459883004
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.continuation_of_heights #2211887874 requires h
    : Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes(signed, late, terminal) #2466333983,
    nodes, outer : Navier.CyclicTail.Lattice.Relaxation.Transient.OuterHeights(early, center, left,
    right) #2844796296, cell : Navier.Analysis.PeakCell.Certificate(center, positive, smooth, smooth',
    curvature, slope, margin) #4180238298, lower, rate
  parameters r : Real(cauchy) #2459883004
Obligations by consumer
domain abovePeak (1) Navier.CyclicTail.Lattice.Relaxation.Transient.eventually_eulerFamily.cost
bound analyticMinorants (1) Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge.analytic_gap.below
domain analyticPieces (1)
    Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge.analytic_gap.analytic
bound coarseGrid (4) Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.euler_bound.h,
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.envelope_gap.h,
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.unique_of_sector.h,
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.continuation_of_heights.h
domain commonGauge (2) Navier.CyclicTail.Lattice.Relaxation.Transient.PeakGauge.peak_le.h,
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakGauge.strict_of_quadratic.h
domain comparisonWindow (1) Navier.CyclicTail.Lattice.Relaxation.Transient.RivalNodes.ceiling.ht
domain continuationRate (1)
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.continuation_of_heights.rate
domain costsApproachPeak (1) Navier.CyclicTail.Lattice.Relaxation.Transient.pieces_tendsto_atTop.lim
domain countablePieces (3)
    Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge.analytic_gap.countable,
    Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge.quadratic_gap.countable,
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakGauge.strict_of_quadratic.countable
bound eulerError (1) Navier.CyclicTail.Lattice.Relaxation.Transient.eulerFamily_spec.budget
witness feasibleCost (1) Navier.CyclicTail.Lattice.Relaxation.Transient.quadraticCosts_ray.feasible
witness feasibleCosts (1) Navier.CyclicTail.Lattice.Relaxation.Transient.pieces_tendsto_atTop.cost
domain finitePieceSequence (1)
    Navier.CyclicTail.Lattice.Relaxation.Transient.pieces_tendsto_atTop.finite
domain finitePieces (2) Navier.CyclicTail.Lattice.Relaxation.Transient.quadraticCosts_ray.finite,
    Navier.CyclicTail.Lattice.Relaxation.Transient.fixed_piece_gap.finite
bound fixedSectorCurvature (1)
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.continuation_of_heights.cell
bound gainContraction (1) Navier.CyclicTail.Lattice.Relaxation.Transient.orbitGauge_minimal.contract
bound gaugeDomination (1) Navier.CyclicTail.Lattice.Relaxation.Transient.orbitGauge_minimal.lower
bound heightTest (1) Navier.CyclicTail.Lattice.Relaxation.Transient.HeightTest.bound.h
bound logCurvatureFloor (1)
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.continuation_of_heights.lower
bound negativeTerminalScore (1)
    Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeakTimes_finite.term
domain nonemptyCostIndex (1)
    Navier.CyclicTail.Lattice.Relaxation.Transient.quadraticCosts_compact.nonempty
domain nonemptyEnvelope (1) Navier.CyclicTail.Lattice.Relaxation.Transient.envelope_quadratic.nonempty
domain nonnegativeTolerance (1) Navier.CyclicTail.Lattice.Relaxation.Transient.eulerFamily_spec.hε
domain nonzeroSteps (2) Navier.CyclicTail.Lattice.Relaxation.Transient.eulerFamily_spec.nonzero,
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.euler_bound.nonzero
bound outerHeights (1)
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.continuation_of_heights.outer
domain positiveHorizon (1) Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeakTimes_finite.pos
domain positiveSectorGain (1)
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.unique_of_sector.positive
bound quadraticMinorants (1)
    Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge.quadratic_gap.below
witness quadraticRepresentation (1)
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakGauge.strict_of_quadratic.repr
bound rivalExclusion (1)
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.unique_of_sector.rivals
bound rivalNodes (2) Navier.CyclicTail.Lattice.Relaxation.Transient.RivalNodes.ceiling.h,
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.continuation_of_heights.nodes
bound sectorCurvature (1)
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.unique_of_sector.cell
bound sectorExclusion (1)
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.unique_of_sector.outside
bound sectorHeight (1)
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.unique_of_sector.high
bound sectorInclusion (1)
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.unique_of_sector.included
domain sharpGauge (3) Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge.plateau.hp,
    Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge.analytic_gap.hp,
    Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge.quadratic_gap.hp
bound stepSize (1) Navier.CyclicTail.Lattice.Relaxation.Transient.eulerFamily_spec.small
bound strictContraction (14)
    Navier.CyclicTail.Lattice.Relaxation.Transient.orbitGauge_attained.terminal,
    Navier.CyclicTail.Lattice.Relaxation.Transient.orbitGauge_countable.terminal,
    Navier.CyclicTail.Lattice.Relaxation.Transient.orbitGauge_spec.terminal,
    Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge.plateau.terminal,
    Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge.analytic_gap.terminal,
    Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge.quadratic_gap.terminal,
    Navier.CyclicTail.Lattice.Relaxation.Transient.eulerFamily_spec.terminal,
    Navier.CyclicTail.Lattice.Relaxation.Transient.eventually_eulerFamily.terminal,
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakGauge.strict_of_quadratic.terminal,
    Navier.CyclicTail.Lattice.Relaxation.Transient.finite_quadratic_iff.terminal,
    Navier.CyclicTail.Lattice.Relaxation.Transient.quadraticCosts_ray.terminal,
    Navier.CyclicTail.Lattice.Relaxation.Transient.fixed_piece_gap.terminal,
    Navier.CyclicTail.Lattice.Relaxation.Transient.pieces_tendsto_atTop.terminal,
    Navier.CyclicTail.Lattice.Relaxation.Transient.peakTimes_finite.terminal
domain strictRescaling (1) Navier.CyclicTail.Lattice.Relaxation.Transient.SharpGauge.analytic_gap.mono
domain sufficientSteps (1) Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.euler_bound.size
bound terminalCap (1) Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeak_strongConvex.node
bound terminalSlack (1) Navier.CyclicTail.Lattice.Relaxation.Transient.eulerFamily_spec.slack
-/
#guard_msgs (info, whitespace := lax) in
run_cmd liftTermElabM do
  logInfo (← report)

end Navier.Evidence.Peak
