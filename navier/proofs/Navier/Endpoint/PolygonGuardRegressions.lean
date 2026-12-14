import Navier.Endpoint.PolygonGuard
import Mathlib.Tactic.FinCases

/-! Exact inherited-family, strictness, zero-cut and shared-node regressions. -/

namespace Navier.Endpoint.PolygonGuardRegressions

open Aeneas Aeneas.Std Navier.SourceProofs Navier.Semantics Set
open scoped NNReal

noncomputable section

private def zero : NonnegativeWord :=
  ⟨0#u64, by norm_num [Word.Admitted, Word.exponent, Word.fraction]⟩

private def unit : NonnegativeWord :=
  ⟨4607182418800017408#u64, by norm_num [Word.Admitted, Word.exponent, Word.fraction]⟩

private theorem zero_decode : decode zero.val = 0 := by
  norm_num [decode, zero, Word.magnitude, Word.exponent, Word.fraction]

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 4096 in
private theorem unit_decode : decode unit.val = 1 := by
  norm_num [decode, unit, Word.magnitude, Word.exponent, Word.fraction]

private abbrev zeroRing : Ring := ⟨3, le_rfl, by decide, zero, zero⟩
private abbrev unitRing : Ring := ⟨3, le_rfl, by decide, unit, zero⟩
private def first : State unitRing := ![1, 0, 0]
private def middle : State unitRing := ![7 / 8, 1 / 8, 0]
private def last : State unitRing := ![49 / 64, 7 / 32, 1 / 64]
private def coefficients : State unitRing := ![0, 1, 0]
private def uncertain : State zeroRing := ![0, 1 / 4, 0]

private theorem zero_generator : zeroRing.generator = 0 := by
  apply zeroRing.generator_zero_rates <;>
    norm_num [zeroRing, zero, Word.magnitude, Word.exponent, Word.fraction]

private theorem first_generator : unitRing.generator first = ![-1, 1, 0] := by
  ext i
  fin_cases i <;>
    norm_num [Ring.generator_apply, Ring.outgoing, unitRing, first,
      unit_decode, zero_decode, finRotate_symm_apply] <;> rfl

private theorem middle_generator : unitRing.generator middle = ![-7 / 8, 3 / 4, 1 / 8] := by
  ext i
  fin_cases i <;>
    norm_num [Ring.generator_apply, Ring.outgoing, unitRing, middle,
      unit_decode, zero_decode, finRotate_symm_apply] <;> rfl

private theorem last_generator : unitRing.generator last = ![-3 / 4, 35 / 64, 13 / 64] := by
  ext i
  fin_cases i <;>
    norm_num [Ring.generator_apply, Ring.outgoing, unitRing, last,
      unit_decode, zero_decode, finRotate_symm_apply, Fin.sub_def]
  change (1 / 64 : ℝ) - 49 / 64 = -(3 / 4)
  norm_num

theorem zero_rates_charge (ring : Ring) (start finish : State ring) (duration : ℝ)
    (right : Word.magnitude ring.right.val = 0) (left : Word.magnitude ring.left.val = 0) :
    ring.polygonCharge start finish duration = distance start finish := by
  rw [Ring.polygonCharge, ring.polygonResidual_first, ring.polygonResidual_last,
    ring.generator_zero_rates right left]
  simp only [zero_apply, smul_zero, sub_zero]
  change (distance finish start + distance finish start) / 2 = distance start finish
  rw [distance_symm finish start]
  ring

theorem zero_cut_retains_inherited :
    zeroRing.polygonCharge 0 0 0 = 0 ∧
      ∀ parameter ∈ Icc (0 : ℝ) 1,
        distance (PolygonTransport.path (0 : State zeroRing) 0 parameter)
          (zeroRing.endpoint 0 uncertain) = 1 / 4 := by
  refine ⟨zeroRing.polygonCharge_zero_duration 0, ?_⟩
  intro parameter _
  norm_num [PolygonTransport.path_same, zeroRing.endpoint_zero, distance,
    uncertain, Fin.sum_univ_succ]

theorem unequal_nodes_cannot_be_a_zero_time_path :
    ¬∃ physical : ℝ → State zeroRing,
      ∀ parameter ∈ Icc (0 : ℝ) 1,
        PolygonTransport.path (0 : State zeroRing) (fun _ => 1) parameter =
          physical (0 * parameter) := by
  rintro ⟨physical, represents⟩
  have same := PolygonTransport.zero_duration_factorization
    (0 : State zeroRing) (fun _ => 1) physical represents
  have coordinate := congrFun same 0
  norm_num at coordinate

private theorem first_residual : unitRing.polygonResidual first middle (1 / 8) 0 = 0 := by
  rw [unitRing.polygonResidual_first, first_generator]
  ext i
  fin_cases i <;> norm_num [first, middle]

private theorem middle_residual :
    unitRing.polygonResidual first middle (1 / 8) 1 = ![-1 / 64, 1 / 32, -1 / 64] := by
  rw [unitRing.polygonResidual_last, middle_generator]
  ext i
  fin_cases i <;> norm_num [first, middle]

theorem first_charge : unitRing.polygonCharge first middle (1 / 8) = 1 / 32 := by
  rw [Ring.polygonCharge, first_residual, middle_residual]
  norm_num [AmountComparison.amount, Fin.sum_univ_succ]

theorem sharper_half_parameter :
    (1 / 16 : ℝ) + PolygonTransport.budget
      (AmountComparison.amount (unitRing.polygonResidual first middle (1 / 8) 0))
      (AmountComparison.amount (unitRing.polygonResidual first middle (1 / 8) 1)) (1 / 2) =
        9 / 128 := by
  rw [first_residual, middle_residual]
  norm_num [PolygonTransport.budget, AmountComparison.amount, Fin.sum_univ_succ]

theorem inherited_nonzero_flow_guard (initial : State unitRing)
    (initialBound : distance first initial ≤ (1 / 16 : ℝ)) :
    ∀ time ∈ Icc (0 : ℝ) (1 / 8),
      affineObservation coefficients (unitRing.endpoint time initial) < 1 / 4 := by
  apply unitRing.polygon_observation_below first middle initial coefficients (1 / 16) 1
    (by norm_num) initialBound
  · intro i
    fin_cases i <;> norm_num [coefficients]
  · rw [first_charge]
    norm_num [affineObservation, first, middle, coefficients, Fin.sum_univ_succ]

theorem erasing_inherited_radius_is_unsound :
    distance (0 : State zeroRing) uncertain = 1 / 4 ∧
      zeroRing.polygonCharge 0 0 1 = 0 ∧
      ¬(0 : ℝ) + (1 / 4 + zeroRing.polygonCharge 0 0 1) < 1 / 8 ∧
      (0 : ℝ) + zeroRing.polygonCharge 0 0 1 < 1 / 8 ∧
      (1 / 8 : ℝ) < affineObservation coefficients (zeroRing.endpoint 1 uncertain) := by
  have fixed : zeroRing.endpoint 1 uncertain = uncertain := by
    apply zeroRing.endpoint_stationary
    rw [zero_generator]
    rfl
  have charge : zeroRing.polygonCharge 0 0 1 = 0 := by
    simp [Ring.polygonCharge, Ring.polygonResidual_first, Ring.polygonResidual_last,
      zero_generator, AmountComparison.amount]
  rw [fixed, charge]
  norm_num [distance, uncertain, affineObservation, coefficients, Fin.sum_univ_succ]

theorem equality_is_not_strict_separation :
    max (affineObservation coefficients uncertain) (affineObservation coefficients uncertain) +
      (1 : ℝ) * (0 + zeroRing.polygonCharge uncertain uncertain 1) = 1 / 4 ∧
      ¬max (affineObservation coefficients uncertain) (affineObservation coefficients uncertain) +
        (1 : ℝ) * (0 + zeroRing.polygonCharge uncertain uncertain 1) < 1 / 4 ∧
      affineObservation coefficients (zeroRing.endpoint 1 uncertain) = 1 / 4 := by
  have fixed : zeroRing.endpoint 1 uncertain = uncertain := by
    apply zeroRing.endpoint_stationary
    rw [zero_generator]
    rfl
  have charge : zeroRing.polygonCharge uncertain uncertain 1 = 0 := by
    simp [Ring.polygonCharge, Ring.polygonResidual_first, Ring.polygonResidual_last,
      zero_generator, AmountComparison.amount]
  rw [fixed, charge]
  norm_num [affineObservation, coefficients, uncertain, Fin.sum_univ_succ]

private theorem second_first_residual :
    unitRing.polygonResidual middle last (1 / 8) 0 = 0 := by
  rw [unitRing.polygonResidual_first, middle_generator]
  ext i
  fin_cases i <;> norm_num [middle, last]

private theorem second_last_residual :
    unitRing.polygonResidual middle last (1 / 8) 1 = ![-1 / 64, 13 / 512, -5 / 512] := by
  rw [unitRing.polygonResidual_last, last_generator]
  ext i
  fin_cases i <;> norm_num [middle, last]

theorem second_charge : unitRing.polygonCharge middle last (1 / 8) = 13 / 512 := by
  rw [Ring.polygonCharge, second_first_residual, second_last_residual]
  norm_num [AmountComparison.amount, Fin.sum_univ_succ]

theorem two_slabs_shared_node_continuous :
    Continuous (unitRing.polygonTwoPath first middle last (1 / 8) (1 / 8)) ∧
      unitRing.polygonPath first middle (1 / 8) (1 / 8) = middle ∧
      unitRing.polygonPath middle last (1 / 8) 0 = middle := by
  exact ⟨unitRing.polygonTwoPath_continuous first middle last (by norm_num),
    unitRing.polygonPath_finish first middle (by norm_num),
    unitRing.polygonPath_start middle last (1 / 8)⟩

theorem two_slabs_whole_time (initial : State unitRing)
    (initialBound : distance first initial ≤ (1 / 16 : ℝ)) :
    ∀ time ∈ Icc (0 : ℝ) (1 / 4),
      distance (unitRing.polygonTwoPath first middle last (1 / 8) (1 / 8) time)
        (unitRing.endpoint time initial) ≤ 61 / 512 := by
  have bound := unitRing.polygon_two_slab_bound first middle last initial (1 / 16)
    (firstDuration := 1 / 8) (lastDuration := 1 / 8) (by norm_num) (by norm_num) initialBound
  rw [first_charge, second_charge] at bound
  norm_num at bound
  intro time within
  exact bound time within.1 within.2

theorem two_slabs_exact_trace (initial : State unitRing)
    (initialBound : distance first initial ≤ (1 / 16 : ℝ)) :
    ∃ trace : Trace unitRing first last,
      trace.elapsed = 1 / 4 ∧ trace.radius = 29 / 512 ∧
        distance last (unitRing.endpoint trace.elapsed initial) ≤ 61 / 512 := by
  let trace : Trace unitRing first last :=
    .cons (unitRing.polygonStep first middle (1 / 8) (by norm_num))
      (.cons (unitRing.polygonStep middle last (1 / 8) (by norm_num)) (.nil last))
  have elapsed : trace.elapsed = 1 / 4 := by
    norm_num [trace, Trace.elapsed, Ring.polygonStep]
  have radius : trace.radius = 29 / 512 := by
    apply NNReal.coe_injective
    change unitRing.polygonCharge first middle (1 / 8) +
      (unitRing.polygonCharge middle last (1 / 8) + 0) = (29 / 512 : ℝ)
    rw [first_charge, second_charge]
    norm_num
  refine ⟨trace, elapsed, radius, ?_⟩
  have bound := trace.propagates initial (1 / 16) initialBound
  rw [radius] at bound
  norm_num at bound
  exact bound

private def terminal : State unitRing := ![43 / 64, 147 / 512, 21 / 512]

private theorem terminal_generator :
    unitRing.generator terminal = ![-323 / 512, 197 / 512, 63 / 256] := by
  ext i
  fin_cases i <;>
    norm_num [Ring.generator_apply, Ring.outgoing, unitRing, terminal,
      unit_decode, zero_decode, finRotate_symm_apply, Fin.sub_def]
  change (21 / 512 : ℝ) - 43 / 64 = -(323 / 512)
  norm_num

private theorem third_first_residual :
    unitRing.polygonResidual last terminal (1 / 8) 0 = 0 := by
  rw [unitRing.polygonResidual_first, last_generator]
  ext i
  fin_cases i <;> norm_num [last, terminal]

private theorem third_last_residual :
    unitRing.polygonResidual last terminal (1 / 8) 1 = ![-61 / 4096, 83 / 4096, -11 / 2048] := by
  rw [unitRing.polygonResidual_last, terminal_generator]
  ext i
  fin_cases i <;> norm_num [last, terminal]

theorem third_charge : unitRing.polygonCharge last terminal (1 / 8) = 83 / 4096 := by
  rw [Ring.polygonCharge, third_first_residual, third_last_residual]
  norm_num [AmountComparison.amount, Fin.sum_univ_succ]

private def threeChain : PolygonChain unitRing first terminal :=
  .cons (middle := middle) (1 / 8) (by norm_num)
    (.cons (middle := last) (1 / 8) (by norm_num)
      (.cons (middle := terminal) (1 / 8) (by norm_num) (.nil terminal)))

theorem three_slabs_exact_totals :
    threeChain.length = 3 ∧ threeChain.elapsed = 3 / 8 ∧ threeChain.charge = 315 / 4096 := by
  refine ⟨by norm_num [threeChain, PolygonChain.length],
    by norm_num [threeChain, PolygonChain.elapsed], ?_⟩
  apply NNReal.coe_injective
  norm_num [threeChain, PolygonChain.charge, PolygonChain.slabCharge,
    first_charge, second_charge, third_charge]

theorem three_slabs_exact_joins :
    Continuous threeChain.path ∧ threeChain.path 0 = first ∧
      threeChain.path (1 / 8) = middle ∧ threeChain.path (1 / 4) = last ∧
      threeChain.path (3 / 8) = terminal := by
  refine ⟨threeChain.continuous_path, threeChain.path_start, ?_, ?_, ?_⟩
  all_goals norm_num [threeChain, PolygonChain.path, Ring.polygonPath,
    PolygonTransport.path_one]

theorem exact_joins_use_the_left_prefix :
    threeChain.activeCharge (1 / 8) = 1 / 32 ∧
      threeChain.activeCharge (1 / 4) = 29 / 512 ∧
      threeChain.activeCharge (3 / 8) = 315 / 4096 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals apply NNReal.coe_injective
  all_goals norm_num [threeChain, PolygonChain.activeCharge, PolygonChain.slabCharge,
    first_charge, second_charge, third_charge]

theorem three_slabs_inherited_whole_time (initial : State unitRing)
    (initialBound : distance first initial ≤ (1 / 16 : ℝ)) :
    ∀ time ∈ Icc (0 : ℝ) (3 / 8),
      distance (threeChain.path time) (unitRing.endpoint time initial) ≤ 571 / 4096 := by
  have bound := threeChain.uniform_bound initial (1 / 16) initialBound
  rw [three_slabs_exact_totals.2.1, three_slabs_exact_totals.2.2] at bound
  norm_num at bound
  intro time within
  exact bound time within.1 within.2

theorem three_slabs_endpoint_propagation (initial : State unitRing)
    (initialBound : distance first initial ≤ (1 / 16 : ℝ)) :
    distance terminal (unitRing.endpoint (3 / 8) initial) ≤ 571 / 4096 := by
  have bound := threeChain.endpoint_bound initial (1 / 16) initialBound
  rw [three_slabs_exact_totals.2.1, three_slabs_exact_totals.2.2] at bound
  norm_num at bound
  exact bound

theorem three_slabs_cell_guard (initial : State unitRing)
    (initialBound : distance first initial ≤ (1 / 16 : ℝ)) :
    ∀ time ∈ Icc (0 : ℝ) (3 / 8), unitRing.endpoint time initial 1 < 1 / 2 := by
  have guarded : threeChain.CellGuarded 1 (1 / 16) (1 / 2) := by
    norm_num [threeChain, PolygonChain.CellGuarded, PolygonChain.Guarded,
      PolygonChain.slabCharge, first_charge, second_charge, third_charge]
    norm_num [affineObservation, Pi.single_apply, Fin.sum_univ_succ, first, middle, last, terminal]
  have bound := threeChain.cell_below (by norm_num [threeChain, PolygonChain.length])
    initial (1 / 16) 1 (1 / 2) initialBound guarded
  rw [three_slabs_exact_totals.2.1] at bound
  norm_num at bound
  intro time within
  exact bound time within.1 within.2

theorem final_slab_equality_refuses :
    max (last 1) (terminal 1) + ((1 / 16 : ℝ≥0) + threeChain.charge : ℝ≥0) = (1747 / 4096 : ℝ) ∧
      ¬threeChain.CellGuarded 1 (1 / 16) (1747 / 4096) := by
  constructor
  · rw [three_slabs_exact_totals.2.2]
    norm_num [last, terminal]
  · norm_num [threeChain, PolygonChain.CellGuarded, PolygonChain.Guarded,
      PolygonChain.slabCharge, first_charge, second_charge, third_charge]
    norm_num [affineObservation, Pi.single_apply, Fin.sum_univ_succ, first, middle, last, terminal]

theorem terminal_contact_forces_refusal {ring : Ring} {start finish : State ring}
    (chain : PolygonChain ring start finish) (nonempty : 0 < chain.length)
    (initial : State ring) (inherited : ℝ≥0) (cell : Fin ring.cells) (threshold : ℝ)
    (initialBound : distance start initial ≤ inherited)
    (contact : ring.endpoint chain.elapsed initial cell = threshold) :
    ¬chain.CellGuarded cell inherited threshold := by
  intro guarded
  have strict := chain.cell_below nonempty initial inherited cell threshold initialBound guarded
    chain.elapsed ⟨chain.elapsed.property, le_rfl⟩
  rw [contact] at strict
  exact (lt_irrefl _) strict

theorem zero_time_chain_is_a_shared_node_cut {ring : Ring} {start finish : State ring}
    (chain : PolygonChain ring start finish) (zeroTime : chain.elapsed = 0) :
    chain.length = 0 ∧ start = finish := by
  constructor
  · apply Nat.eq_zero_of_not_pos
    intro nonempty
    have positive := chain.elapsed_positive_iff.mpr nonempty
    rw [zeroTime] at positive
    norm_num at positive
  · have terminalNode := chain.path_finish
    rw [zeroTime, NNReal.coe_zero, chain.path_start] at terminalNode
    exact terminalNode

private def zeroChain : PolygonChain zeroRing 0 0 :=
  .cons (middle := 0) (1 / 8) (by norm_num)
    (.cons (middle := 0) (1 / 8) (by norm_num) (.cons (middle := 0) (1 / 8) (by norm_num) (.nil 0)))

private theorem zero_charge (duration : ℝ) : zeroRing.polygonCharge 0 0 duration = 0 := by
  simp [Ring.polygonCharge, Ring.polygonResidual_first, Ring.polygonResidual_last,
    zero_generator, AmountComparison.amount]

theorem three_slabs_cannot_erase_inherited_error :
    (∀ time ∈ Icc (0 : ℝ) zeroChain.elapsed,
      distance (zeroChain.path time) (zeroRing.endpoint time uncertain) = 1 / 4) ∧
      ¬zeroChain.CellGuarded 1 (1 / 4) (1 / 8) ∧
      zeroChain.CellGuarded 1 0 (1 / 8) ∧
      (1 / 8 : ℝ) < zeroRing.endpoint zeroChain.elapsed uncertain 1 := by
  have fixed (time : ℝ) : zeroRing.endpoint time uncertain = uncertain := by
    apply zeroRing.endpoint_stationary
    rw [zero_generator]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro time _
    rw [fixed]
    norm_num [zeroChain, PolygonChain.path, Ring.polygonPath, PolygonTransport.path_same,
      distance, uncertain, Fin.sum_univ_succ]
  · norm_num [zeroChain, PolygonChain.CellGuarded, PolygonChain.Guarded,
      PolygonChain.slabCharge, zero_charge, affineObservation, Pi.single_apply]
  · norm_num [zeroChain, PolygonChain.CellGuarded, PolygonChain.Guarded,
      PolygonChain.slabCharge, zero_charge, affineObservation, Pi.single_apply]
  · rw [fixed]
    norm_num [uncertain]

end
end Navier.Endpoint.PolygonGuardRegressions

/-! Exact axiom reports for every public declaration in this module. -/

/-- info: 'Navier.Endpoint.PolygonGuardRegressions.zero_rates_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonGuardRegressions.zero_rates_charge

/-- info: 'Navier.Endpoint.PolygonGuardRegressions.zero_cut_retains_inherited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonGuardRegressions.zero_cut_retains_inherited

/-- info: 'Navier.Endpoint.PolygonGuardRegressions.unequal_nodes_cannot_be_a_zero_time_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonGuardRegressions.unequal_nodes_cannot_be_a_zero_time_path

/-- info: 'Navier.Endpoint.PolygonGuardRegressions.first_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonGuardRegressions.first_charge

/-- info: 'Navier.Endpoint.PolygonGuardRegressions.sharper_half_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonGuardRegressions.sharper_half_parameter

/-- info: 'Navier.Endpoint.PolygonGuardRegressions.inherited_nonzero_flow_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonGuardRegressions.inherited_nonzero_flow_guard

/-- info: 'Navier.Endpoint.PolygonGuardRegressions.erasing_inherited_radius_is_unsound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonGuardRegressions.erasing_inherited_radius_is_unsound

/-- info: 'Navier.Endpoint.PolygonGuardRegressions.equality_is_not_strict_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonGuardRegressions.equality_is_not_strict_separation

/-- info: 'Navier.Endpoint.PolygonGuardRegressions.second_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonGuardRegressions.second_charge

/-- info: 'Navier.Endpoint.PolygonGuardRegressions.two_slabs_shared_node_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonGuardRegressions.two_slabs_shared_node_continuous

/-- info: 'Navier.Endpoint.PolygonGuardRegressions.two_slabs_whole_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonGuardRegressions.two_slabs_whole_time

/-- info: 'Navier.Endpoint.PolygonGuardRegressions.two_slabs_exact_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonGuardRegressions.two_slabs_exact_trace

/-- info: 'Navier.Endpoint.PolygonGuardRegressions.third_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonGuardRegressions.third_charge
/-- info: 'Navier.Endpoint.PolygonGuardRegressions.three_slabs_exact_totals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonGuardRegressions.three_slabs_exact_totals
/-- info: 'Navier.Endpoint.PolygonGuardRegressions.three_slabs_exact_joins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonGuardRegressions.three_slabs_exact_joins
/-- info: 'Navier.Endpoint.PolygonGuardRegressions.exact_joins_use_the_left_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonGuardRegressions.exact_joins_use_the_left_prefix
/-- info: 'Navier.Endpoint.PolygonGuardRegressions.three_slabs_inherited_whole_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonGuardRegressions.three_slabs_inherited_whole_time
/-- info: 'Navier.Endpoint.PolygonGuardRegressions.three_slabs_endpoint_propagation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonGuardRegressions.three_slabs_endpoint_propagation
/-- info: 'Navier.Endpoint.PolygonGuardRegressions.three_slabs_cell_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonGuardRegressions.three_slabs_cell_guard
/-- info: 'Navier.Endpoint.PolygonGuardRegressions.final_slab_equality_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonGuardRegressions.final_slab_equality_refuses
/-- info: 'Navier.Endpoint.PolygonGuardRegressions.terminal_contact_forces_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonGuardRegressions.terminal_contact_forces_refusal
/-- info: 'Navier.Endpoint.PolygonGuardRegressions.zero_time_chain_is_a_shared_node_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonGuardRegressions.zero_time_chain_is_a_shared_node_cut
/-- info: 'Navier.Endpoint.PolygonGuardRegressions.three_slabs_cannot_erase_inherited_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.PolygonGuardRegressions.three_slabs_cannot_erase_inherited_error
