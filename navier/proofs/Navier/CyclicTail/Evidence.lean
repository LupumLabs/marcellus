import Navier.Evidence.Audit
import Navier.CyclicTail.Capture.Curvature
import Navier.CyclicTail.Capture.MeasuredPeak
import Navier.CyclicTail.Capture.Metric
import Navier.CyclicTail.Capture.Peak
import Navier.CyclicTail.Capture.PeakResponse
import Navier.CyclicTail.Capture.Recovery
import Navier.CyclicTail.Capture.SeedResponse
import Navier.CyclicTail.CompressionReplay
import Navier.CyclicTail.MetricMargin
import Navier.CyclicTail.FiveBudget
import Navier.CyclicTail.ObservationCompression
import Navier.CyclicTail.PeakCompactness
import Navier.CyclicTail.PeakDefect
import Navier.CyclicTail.PeakPoint
import Navier.CyclicTail.PeakSeedEscape
import Navier.CyclicTail.Return
import Navier.CyclicTail.SignedObservation
import Navier.CyclicTail.StrongBudget
import Navier.CyclicTail.StrongReplay
import Navier.CyclicTail.TrialOptimality
import Navier.CyclicTail.TwoColorCapture

/-!
# Cyclic-tail certificate claims

`status` gives the complete return status. `acceptanceIff` characterizes success and
`forward` gives a necessary condition. `meaning` consumes success. The slab step instead
produces a value, characterized by `valueIff` and used in `valueMeaning`.

A closed arithmetic claim can still feed a conditional mathematical claim. In particular
the probe and strong budget do not construct the retained test operator. Even at amplitude
twenty, discharging acceptance leaves its norm, defect and boundary estimates outstanding.
For the three inverse budget theorems, `hg` is positivity of the physical grid and
`hν`, `ha`, `he` enclose viscosity, amplitude and the remainder on that same grid.
Two sparse inequalities or eight finite Gram certificates can supply the
strong inverse test estimates. The Python replay supplies no Lean premise.
The metric exclusion needs two outward enclosures on the same grid.
Only a midpoint exterior scalar permits omitting the absolute exterior trace.
The finite orbit-block route needs rational comparisons on the entire shifted image.
Peak cell acceptance needs two endpoint caps, a width bound and a common positive unit.
Curvature acceptance requires an eigenbranch, a true complement gap, and outward
operator and trial solve bounds in a common positive unit. The measured
route uses center actions and a center cap. The lattice supplies derivative bounds.
The raw orbit route uses a positive mass, static polynomial checks and the same cap.
The global result still consumes the grid, rival nodes and outer heights.
PeakNodes requires the actual signed, late and terminal operator bounds. The lower
witness is independent of those bounds.
For the two row-major theorems, `run` is acceptance by the separate Fourier Schur capture,
`hm` and `hz` match the arrays, and `hn` fixes their order size. The order itself is a
bijection supplied as data to `of_replay`. The stencil discharges `symm`, leaving `rounding`.
The checked layouts instantiate that bijection for both the inverse and the common
metric. For the two-color metric the rational reconstruction is proved.
The panel route needs every ordered row with the same factor. Its shifted
variant charges an absolute error sum against a separate diagonal deduction.
The compressed node also needs an energy bound, a reconstruction charge and
a reserve at that same node. Its coordinate margin never enters the gain ledger.
The captured route still needs the actual slices, rounding checks and execution.
The direct route instead needs a packed factor passing every row of each form.
The guard inventories the extracted Lean module. Verifying the Rust capture
configuration is a separate step.
-/

namespace Navier.CyclicTail.Evidence

open Lean Elab Command Navier.Evidence
open NavierCyclicTailCapture hom_poly.cyclic hom_poly.kernel

set_option autoImplicit false

private def outcome : Outcome := ⟨``Aeneas.Std.Result.ok, ``HomStatus.Ok⟩

private def subjects : List Subject := [
  ⟨``check_cyclic_tail_floor, [
    (.forward, ``check_cyclic_tail_floor_sound),
    (.meaning, ``Lattice.inverse_of_capture)]⟩,
  ⟨``slab_energy_step, [
    (.valueIff, ``slab_energy_exact),
    (.valueMeaning, ``Lattice.slab_energy_sound)]⟩,
  ⟨``check_perturbed_floor, [
    (.status, ``check_perturbed_floor_exact),
    (.acceptanceIff, ``check_perturbed_floor_iff),
    (.meaning, ``Lattice.inverse_of_budget)]⟩,
  ⟨``check_direct_floor, [
    (.status, ``check_direct_floor_exact),
    (.acceptanceIff, ``check_direct_floor_iff),
    (.meaning, ``Lattice.inverse_of_direct_budget)]⟩,
  ⟨``check_cube20_return, [
    (.acceptanceIff, ``check_cube20_return_iff),
    (.meaning, ``Lattice.cube20_return_sound),
    (.meaning, ``Lattice.cube20_block_sound)]⟩,
  ⟨``check_velocity_loss, [
    (.status, ``check_velocity_loss_exact),
    (.acceptanceIff, ``check_velocity_loss_iff),
    (.meaning, ``velocity_loss_bound),
    (.meaning, ``floor_of_velocity_loss)]⟩,
  ⟨``check_strong_probe, [
    (.status, ``check_strong_probe_exact),
    (.acceptanceIff, ``check_strong_probe_iff),
    (.meaning, ``check_strong_probe_lower),
    (.meaning, ``Lattice.inverse_of_strong_probe)]⟩,
  ⟨``check_strong_budget, [
    (.status, ``check_strong_budget_exact),
    (.acceptanceIff, ``check_strong_budget_iff),
    (.meaning, ``Lattice.StrongTest.Record.inverse_of_strong_budget)]⟩,
  ⟨``check_metric_exclusion, [
    (.status, ``check_metric_exclusion_exact),
    (.acceptanceIff, ``check_metric_exclusion_iff),
    (.meaning, ``Lattice.Relaxation.CommonMetric.centered_exclusion),
    (.meaning, ``Lattice.Relaxation.CommonMetric.scalar_exclusion)]⟩,
  ⟨``check_peak_cell, [
    (.status, ``check_peak_cell_exact),
    (.acceptanceIff, ``check_peak_cell_iff),
    (.meaning, ``Lattice.Relaxation.Transient.peak_cell_sound)]⟩,
  ⟨``check_peak_curvature, [
    (.status, ``check_peak_curvature_exact),
    (.acceptanceIff, ``check_peak_curvature_iff),
    (.meaning, ``peak_curvature_sound)]⟩]

/-- The capture also contains a shared budget helper and a generated scan loop. -/
private def checkCoverage (env : Environment) (roots : List Name) : MetaM Unit := do
  let some i := env.getModuleIdx? `Navier.CyclicTail.Capture.Funs
    | throwError "missing cyclic-tail capture"
  let helpers := [``check_budget, ``check_cyclic_tail_floor_loop]
  for n in env.header.moduleData[i.toNat]!.constNames do
    let .str `NavierCyclicTailCapture.hom_poly.cyclic s := n | continue
    unless s.startsWith "check_" || n == ``slab_energy_step do continue
    unless helpers.contains n || roots.contains n do throwError "unreviewed capture {n}"

-- A strong probe cannot be presented as a consequence of acceptance alone.
/--
error: Navier.CyclicTail.check_strong_probe_lower does not match forward for
NavierCyclicTailCapture.hom_poly.cyclic.check_strong_probe
-/
#guard_msgs (whitespace := lax) in
run_cmd liftTermElabM do
  discard <| inspect ``check_strong_probe_lower (some (outcome, ``check_strong_probe, .forward))

-- Removing an extracted check must leave a visible gap even with a new snapshot.
/-- error: unreviewed capture NavierCyclicTailCapture.hom_poly.cyclic.check_strong_budget -/
#guard_msgs in
run_cmd liftTermElabM do
  checkCoverage (← getEnv) ((subjects.map (·.root)).erase ``check_strong_budget)

/--
info: NavierCyclicTailCapture.hom_poly.cyclic.check_cyclic_tail_floor #3252782570
  forward Navier.CyclicTail.check_cyclic_tail_floor_sound #2309239507 requires acceptance
  meaning Navier.CyclicTail.Lattice.inverse_of_capture #1893388850 requires acceptance
NavierCyclicTailCapture.hom_poly.cyclic.slab_energy_step #3127747130
  valueIff Navier.CyclicTail.slab_energy_exact #3870988132 requires none
  valueMeaning Navier.CyclicTail.Lattice.slab_energy_sound #911814632 requires hg, ha, h
NavierCyclicTailCapture.hom_poly.cyclic.check_perturbed_floor #1654113684
  status Navier.CyclicTail.check_perturbed_floor_exact #2911047436 requires none
  acceptanceIff Navier.CyclicTail.check_perturbed_floor_iff #62963734 requires none
  meaning Navier.CyclicTail.Lattice.inverse_of_budget #3718504952 requires acceptance, hg, hν, ha, he
NavierCyclicTailCapture.hom_poly.cyclic.check_direct_floor #1887310648
  status Navier.CyclicTail.check_direct_floor_exact #892759266 requires none
  acceptanceIff Navier.CyclicTail.check_direct_floor_iff #3030226851 requires none
  meaning Navier.CyclicTail.Lattice.inverse_of_direct_budget #1118586914 requires acceptance, hg, hν, ha, he
NavierCyclicTailCapture.hom_poly.cyclic.check_cube20_return #2370382866
  acceptanceIff Navier.CyclicTail.check_cube20_return_iff #1465698486 requires none
  meaning Navier.CyclicTail.Lattice.cube20_return_sound #3412919140
    requires acceptance, hg, hE, hx, hr, ha, ho
  meaning Navier.CyclicTail.Lattice.cube20_block_sound #4187310778
    requires acceptance, hg, hE, hx, hr, ha, ho
NavierCyclicTailCapture.hom_poly.cyclic.check_velocity_loss #2249034988
  status Navier.CyclicTail.check_velocity_loss_exact #135266398 requires none
  acceptanceIff Navier.CyclicTail.check_velocity_loss_iff #1337017964 requires none
  meaning Navier.CyclicTail.velocity_loss_bound #1296084244 requires acceptance, hL, hH, low, total
  meaning Navier.CyclicTail.floor_of_velocity_loss #3352424886 requires acceptance,
    ref : Navier.CyclicTail.RemoteLoss.Reference(split, orthogonal, symmetric, unit, eigen, localized,
    spatial) #1254383232,
    pert : Navier.CyclicTail.RemoteLoss.Perturbation(symmetric, retained, exit, high, sensitivity)
    #2686566050, hL, hH, low, total, charge
NavierCyclicTailCapture.hom_poly.cyclic.check_strong_probe #2219631595
  status Navier.CyclicTail.check_strong_probe_exact #2086466073 requires none
  acceptanceIff Navier.CyclicTail.check_strong_probe_iff #623431662 requires none
  meaning Navier.CyclicTail.check_strong_probe_lower #1610669455 requires acceptance, h :
    Navier.CyclicTail.Lattice.StrongTest.Record(norm, defect, cross) #343495722
  meaning Navier.CyclicTail.Lattice.inverse_of_strong_probe #2484351689 requires acceptance, record :
    Navier.CyclicTail.Lattice.StrongTest.Record(norm, defect, cross) #343495722
NavierCyclicTailCapture.hom_poly.cyclic.check_strong_budget #1103839093
  status Navier.CyclicTail.check_strong_budget_exact #666833216 requires none
  acceptanceIff Navier.CyclicTail.check_strong_budget_iff #1917703037 requires none
  meaning Navier.CyclicTail.Lattice.StrongTest.Record.inverse_of_strong_budget #2581134058 requires
    acceptance, h : Navier.CyclicTail.Lattice.StrongTest.Record(norm, defect, cross) #343495722,
    hg, hν, ha, he
NavierCyclicTailCapture.hom_poly.cyclic.check_metric_exclusion #570303338
  status Navier.CyclicTail.check_metric_exclusion_exact #2172573975 requires none
  acceptanceIff Navier.CyclicTail.check_metric_exclusion_iff #3791377320 requires none
  meaning Navier.CyclicTail.Lattice.Relaxation.CommonMetric.centered_exclusion #4250289440 requires
    acceptance, h : Navier.CyclicTail.Lattice.Relaxation.CommonMetric(positive, ordered, selfAdjoint,
    scale, dissipation) #1249676405, hu, radius, outside, loss, cap
  meaning Navier.CyclicTail.Lattice.Relaxation.CommonMetric.scalar_exclusion #3197322591 requires
    acceptance, h : Navier.CyclicTail.Lattice.Relaxation.CommonMetric(positive, ordered, selfAdjoint,
    scale, dissipation) #1249676405, hu, radius, outside, loss, cap
NavierCyclicTailCapture.hom_poly.cyclic.check_peak_cell #2326116280
  status Navier.CyclicTail.check_peak_cell_exact #1934392231 requires none
  acceptanceIff Navier.CyclicTail.check_peak_cell_iff #3126942841 requires none
  meaning Navier.CyclicTail.Lattice.Relaxation.Transient.peak_cell_sound #1077479357 requires
    acceptance, hu, width, left, right, cap, ht
NavierCyclicTailCapture.hom_poly.cyclic.check_peak_curvature #3608704737
  status Navier.CyclicTail.check_peak_curvature_exact #3434133167 requires none
  acceptanceIff Navier.CyclicTail.check_peak_curvature_iff #953554065 requires none
  meaning Navier.CyclicTail.peak_curvature_sound #566827583 requires
    acceptance, hu, h, dd, pos, gap, fixed, target, trial, err
Mathematical results
Navier.CyclicTail.optimalFloor_interval #1291317688 requires none
Navier.CyclicTail.Lattice.five_inverse #1993496516 requires none
Navier.CyclicTail.Lattice.measured_floor #3893155101 requires
    ref : Navier.CyclicTail.RemoteLoss.Reference(split, orthogonal, symmetric, unit, eigen, localized,
    spatial) #1254383232,
    pert : Navier.CyclicTail.RemoteLoss.Perturbation(symmetric, retained, exit, high, sensitivity)
    #2686566050, hL, hH, low, total, charge
Navier.CyclicTail.Lattice.inverse_twenty #3270968975 requires record :
    Navier.CyclicTail.Lattice.StrongTest.Record(norm, defect, cross) #343495722
Navier.CyclicTail.Lattice.StrongTest.Sparse.record #168335284 requires h :
    Navier.CyclicTail.Lattice.StrongTest.Sparse(norm, cross) #1268848834
Navier.CyclicTail.Lattice.StrongTest.Witness.record #1982249263 requires h
Navier.FourierSchurCapture.check_direct_gram_sound #430436399 requires hm, hz, hn, symm, rounding, run
Navier.CyclicTail.Lattice.StrongTest.Witness.Certified.of_replay #3976428094 requires
    hm, hz, hn, rounding, run
Navier.CyclicTail.Lattice.StrongTest.Witness.Certified.positive #2432666380 requires h
Navier.CyclicTail.Lattice.StrongTest.Witness.inverse_of_factors #1650819935 requires checks, ha
Navier.CyclicTail.Lattice.StrongTest.Witness.inverse_of_replay #1886869170 requires checks, ha
Navier.FourierSchurCapture.check_direct_gram_rows #2420758030 requires hm, hz, hn, run
Navier.FourierSchurCapture.check_direct_gram_panel_rows #315183978 requires hm, hz, hn, order, run
Navier.FourierSchurCapture.PanelCover.gram #3909190037 requires panels, hz, hn, symm, rounding
Navier.FourierSchurCapture.PanelCover.nonneg #4135691599 requires panels, hz, hn, symm, mirror,
    error
Navier.CyclicTail.Lattice.Relaxation.Transient.signed_observation_of_matrix #1049996308 requires _ :
    CompleteSpace(complete) #1104353737, _ : CompleteSpace(complete) #1104353737, _ :
    CompleteSpace(complete) #1104353737, ha, span, positive
Navier.CyclicTail.Lattice.Five.Replayed.gram #3563220043 requires h, symm
Navier.CyclicTail.Lattice.Relaxation.five_sector_decay #1642280615 requires
    hR, hr, gap, hm, hm', hb, checks, hT, ha
Navier.CyclicTail.Lattice.Relaxation.MetricReplay.decay #1108487108 requires
    checks, hR, hr, gap, hm, hm', hb, hT, ha
Navier.CyclicTail.Lattice.Relaxation.primary_decay #2115775503 requires checks, hT, ha
Navier.CyclicTail.Lattice.Relaxation.MetricReplay.common #2650467877 requires
    checks, hR, gap, hm, hm', hb
Navier.CyclicTail.Lattice.Relaxation.eighth_frequency #1409678952 requires checks, ha
Navier.CyclicTail.Lattice.Relaxation.SectorCandidate.of_replay #2156251973 requires
    candidate : Navier.CyclicTail.Lattice.Relaxation.SectorCandidate(selfAdjoint, outside, deleted,
    even, transport) #1567993486, checks, gap, hm, hm', hb
Navier.CyclicTail.Lattice.Relaxation.two_color_decay #3850712913 requires
    candidate : Navier.CyclicTail.Lattice.Relaxation.SectorCandidate(selfAdjoint, outside, deleted,
    even, transport) #1567993486, checks, hT, ha
Navier.CyclicTail.Lattice.Relaxation.TwoColor.replayed #630578890 requires hm, hz, hn, mirror, fit, run
Navier.CyclicTail.Lattice.Relaxation.TwoColor.captured_decay #3058418825 requires checks, hT, ha
Navier.CyclicTail.Lattice.Relaxation.TwoColor.decay #2176853697 requires h, hT, ha
Navier.CyclicTail.Lattice.Relaxation.OrbitBlock.shear_metric_four #807258842 requires h :
    Navier.CyclicTail.Lattice.Relaxation.CommonMetric(positive, ordered, selfAdjoint, scale,
    dissipation) #1249676405, hx, loss, cap
Navier.CyclicTail.Lattice.Relaxation.OrbitBlock.shear_metric_finite #2965868012 requires h :
    Navier.CyclicTail.Lattice.Relaxation.CommonMetric(positive, ordered, selfAdjoint, scale,
    dissipation) #1249676405, cert :
    Navier.CyclicTail.Lattice.Relaxation.FullImage.Certificate(positive, deficit, bounds) #3610786090
Navier.CyclicTail.Lattice.Relaxation.shear_metric_strict #3499526654 requires hN, hs, outside, comm, scale,
    core, bound (nested proof binders: 2)
Navier.CyclicTail.Lattice.Relaxation.Transient.signed_observation_of_gram #2176215632 requires _ :
    CompleteSpace(complete) #1104353737, _ : CompleteSpace(complete) #1104353737, _ :
    CompleteSpace(complete) #1104353737, ha, span, gram : Navier.CyclicTail.DirectGram(symmetric,
    rounding, residual) #749829835
Navier.CyclicTail.Lattice.Relaxation.Transient.signed_observation_of_residual #1170664365 requires _
    : CompleteSpace(complete) #1104353737, _ : CompleteSpace(complete) #1104353737, _ :
    CompleteSpace(complete) #1104353737, _ : CompleteSpace(complete) #1104353737, ha, residual
Navier.CyclicTail.Lattice.Relaxation.Transient.compressed_observation_of_matrix #610589557 requires
    _ : CompleteSpace(complete) #1104353737, _ : CompleteSpace(complete) #1104353737, _ :
    CompleteSpace(complete) #1104353737, _ : CompleteSpace(complete) #1104353737, ha, columns, span,
    positive
Navier.CyclicTail.Lattice.Relaxation.Transient.compressed_observation_of_gram #2103873351 requires _
    : CompleteSpace(complete) #1104353737, _ : CompleteSpace(complete) #1104353737, _ :
    CompleteSpace(complete) #1104353737, _ : CompleteSpace(complete) #1104353737, ha, columns, span,
    gram : Navier.CyclicTail.DirectGram(symmetric, rounding, residual) #749829835
Navier.CyclicTail.Lattice.Relaxation.Transient.pilot_budgets #3504366718 requires none
Navier.CyclicTail.Lattice.Relaxation.Transient.compression_trace_enclosure #3283935880 requires
    coeff, trace
Navier.CyclicTail.Lattice.Relaxation.Transient.compressedTrial_upper #3104469879 requires _ :
    CompleteSpace(complete) #1104353737, _ : CompleteSpace(complete) #1104353737, _ :
    CompleteSpace(complete) #1104353737, hc, coercive
Navier.CyclicTail.Lattice.Relaxation.Transient.compressedTrial_upper_of_lift #711184688 requires _
    : CompleteSpace(complete) #1104353737, _ : CompleteSpace(complete) #1104353737, _ :
    CompleteSpace(complete) #1104353737, ha, lift
Navier.FourierSchurCapture.mirrored_trial_error #394689935 requires symm, rows, cols, rounding,
    words, shift, budget
Navier.FourierSchurCapture.PanelCover.of_full #3010081952 requires hm, hn, run
Navier.FourierSchurCapture.PanelCover.lower #3777054614 requires panels, hz, hn, symm, mirror,
    error
Navier.CyclicTail.Lattice.Relaxation.Transient.compressed_node_of_replay #3962982529 requires _ :
    CompleteSpace(complete) #1104353737, _ : CompleteSpace(complete) #1104353737, _ :
    CompleteSpace(complete) #1104353737, _ : CompleteSpace(complete) #1104353737, hc, ha, energy,
    budget, columns, span, panels, hz, hn, mirror, margin, error
Navier.CyclicTail.Lattice.Relaxation.Transient.signed_node_bound #2364521502 requires _ :
    CompleteSpace(complete) #1104353737, _ : CompleteSpace(complete) #1104353737, _ :
    CompleteSpace(complete) #1104353737, hc, energy, budget, signed
Navier.CyclicTail.Lattice.Relaxation.Transient.drift_tail #3395186189 requires none
Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_finite_iff #880759995 requires none
Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap_attained #1945772702 requires none
Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeak_zero_iff #641818069 requires none
Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeak_strictConvex #988109231 requires node
Navier.CyclicTail.Lattice.Relaxation.Transient.ratePeak_differentiable_iff #125107885 requires pos,
    term
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.rate_window #1964620163 requires nodes :
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes(signed, late, terminal) #2466333983,
    lower
Navier.CyclicTail.Lattice.Relaxation.Transient.peak_extremizer #988163108 requires terminal
Navier.CyclicTail.Lattice.Relaxation.Transient.peak_subseq #1273270780 requires terminal, time, amp,
    unit, near
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.attained #1705428523 requires h :
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes(signed, late, terminal) #2466333983
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.metric_gap #1509115044 requires h :
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes(signed, late, terminal) #2466333983,
    metric : Navier.CyclicTail.Lattice.Relaxation.CommonMetric(positive, ordered, selfAdjoint,
    scale, dissipation) #1249676405
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.enclosure #1793587850 requires h :
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes(signed, late, terminal) #2466333983,
    lower (nested proof binders: 3)
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.refined #4036395753 requires h :
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes(signed, late, terminal) #2466333983,
    fine
Navier.CyclicTail.Lattice.Relaxation.Transient.cyclic_tail_round #3290366107 requires h :
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes(signed, late, terminal) #2466333983, w
    : Navier.CyclicTail.Lattice.Relaxation.Transient.ForwardWitness(input, stop, coeff, budget,
    evaluation, output, scalar, margin) #2988741175, fine (nested proof binders: 3)
Navier.CyclicTail.curvature_budget_example #1250598196 requires none
Navier.CyclicTail.sector_peak_cell #1759207092 requires
    branch, dd, high, cap, fixed, upper, solve, slope
Navier.CyclicTail.Lattice.Relaxation.Transient.measured_cell #403341587 requires m :
    Navier.Analysis.MeasuredOrbit.Measurements(toCenterActions, cap, speed, accel, jerk) #3967290658
    (nested proof binders: 1)
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.continuation_of_measurements #1657523587
    requires h : Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes(signed, late, terminal)
    #2466333983, nodes, outer : Navier.CyclicTail.Lattice.Relaxation.Transient.OuterHeights(early,
    center, left, right) #2844796296, m :
    Navier.Analysis.MeasuredOrbit.Measurements(toCenterActions, cap, speed, accel, jerk)
    #3967290658, rate
Navier.CyclicTail.Lattice.Relaxation.Transient.candidateGram_caps #2678217529 requires ht
Navier.CyclicTail.Lattice.Relaxation.Transient.measurements_of_deleted #1057590618 requires input,
    correction, actions : Navier.Analysis.MeasuredOrbit.CenterActions(unit, value, residual, slope,
    first, second, fixed, size, energy, solve) #4085620120, count
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.continuation_of_center #38212456 requires h
    : Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes(signed, late, terminal) #2466333983,
    nodes, outer : Navier.CyclicTail.Lattice.Relaxation.Transient.OuterHeights(early, center, left,
    right) #2844796296, input, correction, actions :
    Navier.Analysis.MeasuredOrbit.CenterActions(unit, value, residual, slope, first, second, fixed,
    size, energy, solve) #4085620120, count, rate
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.GramPass.bound #2743025044 requires
    none
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.Point.actions #1523873820 requires
    unit, h : Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.Point.Checks(base,
    once, twice, correction, value, residual, slope, first, second, fixed, size, energy, solve)
    #4186222185
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.measurements_of_seed #1185242543
    requires mass, checks :
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.Point.Checks(base, once, twice,
    correction, value, residual, slope, first, second, fixed, size, energy, solve) #4186222185,
    count
Navier.CyclicTail.Lattice.Relaxation.Transient.candidateGram_third #1562196356 requires none
Navier.CyclicTail.Lattice.Relaxation.Transient.candidate_directional #1916068313 requires m :
    Navier.Analysis.MeasuredOrbit.Measurements(toCenterActions, cap, speed, accel, jerk)
    #3967290658, ht
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.acceleration #1039942586 requires h :
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes(signed, late, terminal) #2466333983,
    nodes, outer : Navier.CyclicTail.Lattice.Relaxation.Transient.OuterHeights(early, center, left,
    right) #2844796296, m : Navier.Analysis.MeasuredOrbit.Measurements(toCenterActions, cap, speed,
    accel, jerk) #3967290658, rate
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.linear_prediction #2879326152 requires h :
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes(signed, late, terminal) #2466333983,
    nodes, outer : Navier.CyclicTail.Lattice.Relaxation.Transient.OuterHeights(early, center, left,
    right) #2844796296, m : Navier.Analysis.MeasuredOrbit.Measurements(toCenterActions, cap, speed,
    accel, jerk) #3967290658, hr, hq
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Stencil.row_cast #3194687869 requires none
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.defect_mass #2136596027 requires
    cover, pad, table
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Replay.checks_iff #4001037270 requires
    cover, pad
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Replay.measurements #997000142 requires
    cover, pad, nonzero, checks, count
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.Point.signedCenter #233218093
    requires input, correction, h :
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.Point.Checks(base, once, twice,
    correction, value, residual, slope, first, second, fixed, size, energy, solve) #4186222185, gen,
    par, test
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Replay.signedCenter #2806727139 requires
    cover, pad, zpad, checks, gen, par, test
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.signed_acceleration #1171847411 requires h
    : Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes(signed, late, terminal) #2466333983,
    nodes, outer : Navier.CyclicTail.Lattice.Relaxation.Transient.OuterHeights(early, center, left,
    right) #2844796296, m : Navier.Analysis.MeasuredOrbit.Measurements(toCenterActions, cap, speed,
    accel, jerk) #3967290658, data : Navier.Analysis.PeakFrontier.SignedCenter(generator, parallel,
    variation) #355432071, rate
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.strictConcave_time #1692948295 requires h :
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes(signed, late, terminal) #2466333983,
    nodes, outer : Navier.CyclicTail.Lattice.Relaxation.Transient.OuterHeights(early, center, left,
    right) #2844796296, m : Navier.Analysis.MeasuredOrbit.Measurements(toCenterActions, cap, speed,
    accel, jerk) #3967290658, data : Navier.Analysis.PeakFrontier.SignedCenter(generator, parallel,
    variation) #355432071
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.tangent_error #1044874578 requires h :
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes(signed, late, terminal) #2466333983,
    nodes, outer : Navier.CyclicTail.Lattice.Relaxation.Transient.OuterHeights(early, center, left,
    right) #2844796296, m : Navier.Analysis.MeasuredOrbit.Measurements(toCenterActions, cap, speed,
    accel, jerk) #3967290658, data : Navier.Analysis.PeakFrontier.SignedCenter(generator, parallel,
    variation) #355432071, hr, hq
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant.dimensions #2609609756 requires none
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant.covers #1263120498 requires none
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.row_backward #1562220576 requires none
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.Index.squares #957907873 requires cover,
    pad
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.checks #1237167887 requires none
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.signed #110831015 requires none
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant.sharp_shells #426972829 requires h
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.lattice #3366519624 requires none
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.generator #839670531 requires none
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.escape_times #3102310859 requires none
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.output #1806107951 requires
    none
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.ray_interval #3984436735
    requires none
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.Finite.interval #1239186625
    requires cover
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.center_lower #3387987977 requires low
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.center_upper #2372652828 requires count,
    high
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.center_data #4165458608 requires tests,
    count
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes.response_of_seed #1554289060 requires grid :
    Navier.CyclicTail.Lattice.Relaxation.Transient.PeakNodes(signed, late, terminal) #2466333983, nodes,
    outer : Navier.CyclicTail.Lattice.Relaxation.Transient.OuterHeights(early, center, left, right)
    #2844796296, tests, count (nested proof binders: 2)
-/
#guard_msgs (info, whitespace := lax) in
run_cmd do
  liftTermElabM do
    checkCoverage (← getEnv) (subjects.map (·.root))
    let report ← audit outcome subjects
    let facts := [``optimalFloor_interval, ``Lattice.five_inverse, ``Lattice.measured_floor,
      ``Lattice.inverse_twenty, ``Lattice.StrongTest.Sparse.record,
      ``Lattice.StrongTest.Witness.record, ``Navier.FourierSchurCapture.check_direct_gram_sound,
      ``Lattice.StrongTest.Witness.Certified.of_replay, ``Lattice.StrongTest.Witness.Certified.positive,
      ``Lattice.StrongTest.Witness.inverse_of_factors, ``Lattice.StrongTest.Witness.inverse_of_replay,
      ``Navier.FourierSchurCapture.check_direct_gram_rows,
      ``Navier.FourierSchurCapture.check_direct_gram_panel_rows,
      ``Navier.FourierSchurCapture.PanelCover.gram, ``Navier.FourierSchurCapture.PanelCover.nonneg,
      ``Lattice.Relaxation.Transient.signed_observation_of_matrix, ``Lattice.Five.Replayed.gram,
      ``Lattice.Relaxation.five_sector_decay, ``Lattice.Relaxation.MetricReplay.decay,
      ``Lattice.Relaxation.primary_decay, ``Lattice.Relaxation.MetricReplay.common,
      ``Lattice.Relaxation.eighth_frequency, ``Lattice.Relaxation.SectorCandidate.of_replay,
      ``Lattice.Relaxation.two_color_decay, ``Lattice.Relaxation.TwoColor.replayed,
      ``Lattice.Relaxation.TwoColor.captured_decay, ``Lattice.Relaxation.TwoColor.decay,
      ``Lattice.Relaxation.OrbitBlock.shear_metric_four, ``Lattice.Relaxation.OrbitBlock.shear_metric_finite,
      ``Lattice.Relaxation.shear_metric_strict,
      ``Lattice.Relaxation.Transient.signed_observation_of_gram,
      ``Lattice.Relaxation.Transient.signed_observation_of_residual,
      ``Lattice.Relaxation.Transient.compressed_observation_of_matrix,
      ``Lattice.Relaxation.Transient.compressed_observation_of_gram,
      ``Lattice.Relaxation.Transient.pilot_budgets,
      ``Lattice.Relaxation.Transient.compression_trace_enclosure,
      ``Lattice.Relaxation.Transient.compressedTrial_upper,
      ``Lattice.Relaxation.Transient.compressedTrial_upper_of_lift,
      ``Navier.FourierSchurCapture.mirrored_trial_error,
      ``Navier.FourierSchurCapture.PanelCover.of_full,
      ``Navier.FourierSchurCapture.PanelCover.lower,
      ``Lattice.Relaxation.Transient.compressed_node_of_replay,
      ``Lattice.Relaxation.Transient.signed_node_bound,
      ``Lattice.Relaxation.Transient.drift_tail,
      ``Lattice.Relaxation.Transient.gainMap_finite_iff,
      ``Lattice.Relaxation.Transient.gainMap_attained,
      ``Lattice.Relaxation.Transient.ratePeak_zero_iff,
      ``Lattice.Relaxation.Transient.ratePeak_strictConvex,
      ``Lattice.Relaxation.Transient.ratePeak_differentiable_iff,
      ``Lattice.Relaxation.Transient.PeakNodes.rate_window,
      ``Lattice.Relaxation.Transient.peak_extremizer,
      ``Lattice.Relaxation.Transient.peak_subseq,
      ``Lattice.Relaxation.Transient.PeakNodes.attained,
      ``Lattice.Relaxation.Transient.PeakNodes.metric_gap,
      ``Lattice.Relaxation.Transient.PeakNodes.enclosure,
      ``Lattice.Relaxation.Transient.PeakNodes.refined, ``Lattice.Relaxation.Transient.cyclic_tail_round,
      ``curvature_budget_example, ``sector_peak_cell,
      ``Lattice.Relaxation.Transient.measured_cell,
      ``Lattice.Relaxation.Transient.PeakNodes.continuation_of_measurements,
      ``Lattice.Relaxation.Transient.candidateGram_caps,
      ``Lattice.Relaxation.Transient.measurements_of_deleted,
      ``Lattice.Relaxation.Transient.PeakNodes.continuation_of_center,
      ``Lattice.Relaxation.Transient.PeakPropagation.GramPass.bound,
      ``Lattice.Relaxation.Transient.PeakPropagation.Point.actions,
      ``Lattice.Relaxation.Transient.PeakPropagation.measurements_of_seed,
      ``Lattice.Relaxation.Transient.candidateGram_third,
      ``Lattice.Relaxation.Transient.candidate_directional,
      ``Lattice.Relaxation.Transient.PeakNodes.acceleration,
      ``Lattice.Relaxation.Transient.PeakNodes.linear_prediction,
      ``Lattice.Relaxation.Transient.PeakSeed.Stencil.row_cast,
      ``Lattice.Relaxation.Transient.PeakSeed.Frame.defect_mass,
      ``Lattice.Relaxation.Transient.PeakSeed.Replay.checks_iff,
      ``Lattice.Relaxation.Transient.PeakSeed.Replay.measurements,
      ``Lattice.Relaxation.Transient.PeakPropagation.Point.signedCenter,
      ``Lattice.Relaxation.Transient.PeakSeed.Replay.signedCenter,
      ``Lattice.Relaxation.Transient.PeakNodes.signed_acceleration,
      ``Lattice.Relaxation.Transient.PeakNodes.strictConcave_time,
      ``Lattice.Relaxation.Transient.PeakNodes.tangent_error,
      ``Lattice.Relaxation.Transient.PeakSeed.Octant.dimensions,
      ``Lattice.Relaxation.Transient.PeakSeed.Octant.covers,
      ``Lattice.Relaxation.Transient.PeakSeed.Sparse.row_backward,
      ``Lattice.Relaxation.Transient.PeakSeed.Sparse.Index.squares,
      ``Lattice.Relaxation.Transient.PeakSeed.Gauge.checks,
      ``Lattice.Relaxation.Transient.PeakSeed.Gauge.signed,
      ``Lattice.Relaxation.Transient.PeakSeed.Octant.sharp_shells,
      ``Lattice.Relaxation.Transient.PeakSeed.Seed.lattice,
      ``Lattice.Relaxation.Transient.PeakSeed.Seed.generator,
      ``Lattice.Relaxation.Transient.PeakSeed.Seed.escape_times,
      ``Lattice.Relaxation.Transient.PeakPropagation.DualDefect.output,
      ``Lattice.Relaxation.Transient.PeakPropagation.DualDefect.ray_interval,
      ``Lattice.Relaxation.Transient.PeakPropagation.DualDefect.Finite.interval,
      ``Lattice.Relaxation.Transient.PeakSeed.Seed.center_lower,
      ``Lattice.Relaxation.Transient.PeakSeed.Seed.center_upper,
      ``Lattice.Relaxation.Transient.PeakSeed.Seed.center_data,
      ``Lattice.Relaxation.Transient.PeakNodes.response_of_seed]
    let rows ← facts.mapM fun n => inspect n
    logInfo ("\n".intercalate (report :: "Mathematical results" :: rows))

-- Theorem types can stay fixed when the trial, objective or optimizer changes.
open Lattice.Relaxation.Transient Navier.Analysis.ReducedCurvature in
/--
info: Navier.CyclicTail.Lattice.Relaxation.Transient.compressedTrial #41660171
Navier.CyclicTail.Lattice.Relaxation.Transient.trialScout #4055618313
Navier.CyclicTail.Lattice.Relaxation.Transient.trialResidual #1491542218
Navier.CyclicTail.Lattice.Relaxation.Transient.gainMap #3292530025
Navier.CyclicTail.Lattice.Relaxation.Transient.topInputs #3421577571
Navier.CyclicTail.Lattice.Relaxation.Transient.rateScore #710896466
Navier.CyclicTail.Lattice.Relaxation.Transient.RatePeakTime #1602138272
Navier.CyclicTail.Lattice.Relaxation.Transient.logRatePeak #3991120376
Navier.Analysis.ReducedCurvature.trialEnergy #3285597956
Navier.Analysis.ReducedCurvature.forcing #837658470
Navier.Analysis.ReducedCurvature.shift #3055438134
Navier.CyclicTail.Lattice.Relaxation.Transient.candidateGram #1822082541
Navier.Analysis.MeasuredOrbit.ray #2621674692
Navier.Analysis.MeasuredOrbit.cell #3906235984
Navier.Analysis.MeasuredOrbit.center #3997786300
Navier.CyclicTail.Lattice.Relaxation.Transient.flowGram #2878741813
Navier.CyclicTail.Lattice.Relaxation.Transient.deletedFixed #55890249
Navier.CyclicTail.Lattice.Relaxation.Transient.CenterCount #1007517171
Navier.CyclicTail.Lattice.Relaxation.Transient.weightedGenerator #2774103168
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.B #2815333231
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.Path.defect #3778208744
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.Path.endpoint #882459007
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.Path.error #3444192297
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.GramPass.error #3601216049
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.GramPass.value #3656500784
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.combine #2302932115
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.Point.first #4047149749
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.Point.second #869506131
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.Point.estimate #2123653211
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.Point.rhs #2286150799
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.signature #2599269349
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.compatible #2859411331
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.atom #3131704243
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.gamma #1484203604
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.mass #1908178237
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.synth #668642479
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.unitSeed #211634827
Navier.Analysis.PeakFrontier.DirectionalBound #1351554201
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.cubeKeys #2231530833
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.Covers #2683331900
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.raw #1978581536
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.forward #117200858
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.backward #2863013085
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Stencil.lookup #877641436
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Stencil.entry #2594521021
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Stencil.row #1623091450
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.table #989917480
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.length #2831272370
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Frame.dot #4247284253
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Series.value #2749702379
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Series.error #3730823444
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Pair.error #31225364
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Replay.first #1930578268
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Replay.second #1280259184
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Replay.Checks #4266268671
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.Point.signedValue #504545578
Navier.Analysis.PeakFrontier.ThirdIdentity #2139562648
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant.live #1507331232
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant.key #1020478271
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant.frame #3572527090
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Octant.find #3029275412
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.reverseEntry #2353910341
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.Index.term #1706639853
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.Index.forward #863181437
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Sparse.Index.backward #2229271977
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Gauge.signedValue #612903827
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.trial #1970915923
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.correction #173423084
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.scaled #2497179567
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.u #3286130588
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakSeed.Seed.Remaining #1590516576
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.moment #349259153
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.tested #1376856557
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.mixed #325495527
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.Finite.value #2153385934
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.Finite.radius #830940460
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.Finite.lower #3742841661
Navier.CyclicTail.Lattice.Relaxation.Transient.PeakPropagation.DualDefect.Finite.upper #2783037304
-/
#guard_msgs (info, whitespace := lax) in
run_cmd liftTermElabM do
  let definitions := [``compressedTrial, ``trialScout, ``trialResidual, ``gainMap, ``topInputs,
    ``rateScore, ``RatePeakTime, ``logRatePeak, ``trialEnergy, ``forcing, ``shift, ``candidateGram,
    ``Navier.Analysis.MeasuredOrbit.ray, ``Navier.Analysis.MeasuredOrbit.cell,
    ``Navier.Analysis.MeasuredOrbit.center, ``flowGram, ``deletedFixed, ``CenterCount,
    ``weightedGenerator, ``PeakPropagation.B, ``PeakPropagation.Path.defect,
    ``PeakPropagation.Path.endpoint, ``PeakPropagation.Path.error, ``PeakPropagation.GramPass.error,
    ``PeakPropagation.GramPass.value, ``PeakPropagation.combine, ``PeakPropagation.Point.first,
    ``PeakPropagation.Point.second, ``PeakPropagation.Point.estimate, ``PeakPropagation.Point.rhs,
    ``PeakSeed.signature, ``PeakSeed.compatible, ``PeakSeed.Frame.atom, ``PeakSeed.Frame.gamma,
    ``PeakSeed.Frame.mass, ``PeakSeed.Frame.synth, ``PeakSeed.Frame.unitSeed,
    ``Navier.Analysis.PeakFrontier.DirectionalBound,
    ``PeakSeed.cubeKeys, ``PeakSeed.Frame.Covers, ``PeakSeed.Frame.raw, ``PeakSeed.Frame.forward,
    ``PeakSeed.Frame.backward, ``PeakSeed.Stencil.lookup, ``PeakSeed.Stencil.entry,
    ``PeakSeed.Stencil.row, ``PeakSeed.Frame.table, ``PeakSeed.Frame.length, ``PeakSeed.Frame.dot,
    ``PeakSeed.Series.value, ``PeakSeed.Series.error, ``PeakSeed.Pair.error, ``PeakSeed.Replay.first,
    ``PeakSeed.Replay.second, ``PeakSeed.Replay.Checks,
    ``PeakPropagation.Point.signedValue, ``Navier.Analysis.PeakFrontier.ThirdIdentity,
    ``PeakSeed.Octant.live, ``PeakSeed.Octant.key, ``PeakSeed.Octant.frame, ``PeakSeed.Octant.find,
    ``PeakSeed.Sparse.reverseEntry, ``PeakSeed.Sparse.Index.term, ``PeakSeed.Sparse.Index.forward,
    ``PeakSeed.Sparse.Index.backward, ``PeakSeed.Gauge.signedValue, ``PeakSeed.Seed.trial,
    ``PeakSeed.Seed.correction, ``PeakSeed.Seed.scaled, ``PeakSeed.Seed.u,
    ``PeakSeed.Seed.Remaining, ``PeakPropagation.DualDefect.moment,
    ``PeakPropagation.DualDefect.tested, ``PeakPropagation.DualDefect.mixed,
    ``PeakPropagation.DualDefect.Finite.value, ``PeakPropagation.DualDefect.Finite.radius,
    ``PeakPropagation.DualDefect.Finite.lower, ``PeakPropagation.DualDefect.Finite.upper]
  logInfo ("\n".intercalate (← definitions.mapM fun n => definitionRow n))

-- A simultaneous sign flip at one slot preserves all three weighted
-- moments. Pin the ordered decoded pairs as well. This is a regression
-- check, independent of the source archive and the compiler's hashes.
open Lattice.Relaxation.Transient.PeakSeed in
private def seedResidue (x z : Octant.Code → ℤ) : ℤ :=
  Nat.rec 0 (fun i h =>
    let p := (i / 144, i / 12 % 12, i % 12)
    (h * 2 ^ 256 + x p * 2 ^ 128 + z p) % (2 ^ 255 - 19)) (12 ^ 3)

open Lattice.Relaxation.Transient.PeakSeed in
set_option maxRecDepth 4096 in
example : seedResidue Seed.trial Seed.correction =
    14547658211464219709746934795067235786365191873659060564078903632759785303829 := by
  decide +kernel

end Navier.CyclicTail.Evidence
