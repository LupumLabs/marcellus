import Navier.SharedPrimal.Source
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Exact small witnesses and overflow refusals for the shared primal certificate. -/

open Aeneas Aeneas.Std Result
open NavierLocalVelocitySource.local_velocity_interval
open NavierSharedPrimalSource.local_velocity.primal_words

namespace Navier.SharedPrimal.Regressions

open LocalVelocity
open scoped BigOperators

private def twoGraph : GroundedGraph (Fin 2) (Fin 2) where
  tail := id
  head := fun e => if e = 0 then some 1 else none
  conductance := fun e => if e = 0 then 1 else 2
  conductance_pos := fun e => by fin_cases e <;> norm_num

private def twoForest : GroundedForest twoGraph where
  parent := twoGraph.head
  edge := id
  edge_injective := fun _ _ h => h
  forward := fun _ => true
  connects := fun _ => ⟨rfl, rfl⟩
  path := fun v => if v = 0 then [0, 1] else [1]
  path_eq := fun v => by fin_cases v <;> decide

private theorem two_conductance (e : Fin 2) :
    twoGraph.conductance e = if (twoGraph.head e).isNone then 2 else 1 := by
  fin_cases e <;> rfl

private noncomputable def twoProblem : Problem (Fin 2) (Fin 2) where
  graph := twoGraph
  load := fun _ => 0
  goal := fun v => if v = 0 then -7 / 12 else -1 / 4
  offset := 1
  trial := fun v => (if v = 0 then -48 else -20) / (scale : ℝ)
  dualTrial := fun _ => 0

private theorem exact_solves : twoGraph.apply (fun _ => 0) = twoProblem.load := by
  funext v
  fin_cases v <;> norm_num [twoProblem, twoGraph, GroundedGraph.apply, GroundedGraph.divergence,
    GroundedGraph.ohmicCurrent, GroundedGraph.drop, Fin.sum_univ_two]

private theorem exact_observation : twoProblem.observation (fun _ => 0) = 1 := by
  simp [twoProblem, Problem.observation, pairing]

private theorem two_residual (v : Fin 2) :
    twoProblem.primalResidual v = (if v = 0 then 28 else 12) / (scale : ℝ) := by
  fin_cases v <;> norm_num [twoProblem, twoGraph, Problem.primalResidual, GroundedGraph.apply,
    GroundedGraph.divergence, GroundedGraph.ohmicCurrent, GroundedGraph.drop,
    GroundedGraph.incidence, Fin.sum_univ_two, scale]
  split <;> first | contradiction | norm_num

private def treeOrder : List (Fin 2) := [1, 0]

private def residualOrder : List (Fin 2) := [0, 1]

private def magnitude (v : Fin 2) : U128 := if v = 0 then 28#u128 else 12#u128

/-- The interior subtree has one active cell and the outlet subtree has both. -/
theorem two_cell_subtree_multiplicity :
    twoForest.subtreeSize 0 = 1 ∧ twoForest.subtreeSize 1 = 2 ∧
      twoForest.preparePathBound treeOrder = ok (some 4#u64) := ⟨by decide, by decide, rfl⟩

private def preparedPath : PathPreparation twoForest 4#u64 where
  order := treeOrder
  nodup := by decide
  parents := by simp [GroundedForest.ParentFirst, treeOrder, twoForest, twoGraph]
  complete := fun v => by fin_cases v <;> decide
  execution := two_cell_subtree_multiplicity.2.2

private def preparedResidual : ResidualPreparation twoProblem.primalResidual 4#u64 3712#u128 where
  order := residualOrder
  nodup := by decide
  complete := fun v => by fin_cases v <;> decide
  magnitude := magnitude
  scaled := fun v => by
    rw [two_residual]
    fin_cases v <;> norm_num [magnitude, scale, UScalar.ofNatCore_val_eq]
  execution := rfl

private def center : I64 := 2533276451340288#i64

private def goalEnergy : U128 := 3483252836794368#u128

private noncomputable def rowFlow (e : Fin 2) : ℝ := if e = 0 then -7 / 12 else -5 / 6

private def rowMagnitude (e : Fin 2) : U64 := if e = 0 then 29360128#u64 else 41943040#u64

private def rowTerm (e : Fin 2) : U128 := if e = 0 then 1724034232352768#u128 else 1759218604441600#u128

private noncomputable def checkedRow : CheckedObservation twoProblem center goalEnergy where
  flow := rowFlow
  balance := by
    funext v
    fin_cases v <;> norm_num [twoProblem, twoGraph, rowFlow, GroundedGraph.divergence,
      GroundedGraph.incidence, Fin.sum_univ_two]
    split <;> first | contradiction | norm_num
  center_eq := by
    norm_num [Problem.observation, pairing, twoProblem, centerValue, center, scale,
      Fin.sum_univ_two, IScalar.ofInt_val_eq]
  magnitude := rowMagnitude
  terms := rowTerm
  scaled := fun e => by
    fin_cases e <;> norm_num [rowFlow, rowMagnitude, scale, UScalar.ofNatCore_val_eq]
  term_checks := fun e => by fin_cases e <;> rfl
  total := by decide

private def correctBounds : LocalVelocityBounds := ⟨2533274639400960#i128, 2533278263279616#i128⟩

private def wrongBounds : LocalVelocityBounds := ⟨2533274891059200#i128, 2533278011621376#i128⟩

private theorem interval_from_cap (primal : U128) (radius : U32) (bounds : LocalVelocityBounds)
    (fits : primal.val * goalEnergy.val ≤ (2 * (radius.val * scale)) ^ 2)
    (lower : bounds.lower.val = center.val - ((radius.val * scale : ℕ) : Int))
    (upper : bounds.upper.val = center.val + ((radius.val * scale : ℕ) : Int)) :
    check_local_velocity_interval center primal goalEnergy radius = ok (some bounds) := by
  obtain ⟨result, ran, meaning⟩ := interval_execution center primal goalEnergy radius
  cases result with
  | none => exact (Nat.not_lt_of_ge fits meaning).elim
  | some result =>
    have loEq := IScalar.eq_of_val_eq (meaning.2.1.trans lower.symm)
    have hiEq := IScalar.eq_of_val_eq (meaning.2.2.trans upper.symm)
    have same : result = bounds := by
      cases result
      cases bounds
      congr
    simpa only [same] using ran

/-- With the subtree multiplicities the accepted 36-word interval encloses the exact outlet
observation. A 35-word radius is refused. -/
theorem two_cell_correct_encloses :
    check_local_velocity_interval center 3712#u128 goalEnergy 35#u32 = ok none ∧
    check_local_velocity_interval center 3712#u128 goalEnergy 36#u32 = ok (some correctBounds) ∧
    endpointValue correctBounds.lower.val ≤ 1 ∧ 1 ≤ endpointValue correctBounds.upper.val := by
  have accepted : check_local_velocity_interval center 3712#u128 goalEnergy 36#u32 =
      ok (some correctBounds) := interval_from_cap _ _ _ (by decide) rfl rfl
  refine ⟨interval_rejected _ _ _ _ (by decide), accepted, ?_⟩
  have enclosed := observation_execution_encloses twoProblem twoForest two_conductance
    (fun _ => 0) exact_solves rfl 4#u64 3712#u128 goalEnergy preparedPath preparedResidual
    center checkedRow 36#u32 correctBounds accepted
  simpa only [exact_observation] using enclosed

/-- If the two path resistances are added without their subtree sizes, the wrong doubled
bound is three. The resulting check accepts a 31-word interval lying above the exact value. -/
theorem two_cell_missing_multiplicity_false_interval :
    prepareResidualEnergy 3#u64 (residualOrder.map magnitude) = ok (some 2784#u128) ∧
    check_local_velocity_interval center 2784#u128 goalEnergy 31#u32 = ok (some wrongBounds) ∧
    twoProblem.observation (fun _ => 0) < endpointValue wrongBounds.lower.val := by
  refine ⟨rfl, interval_from_cap _ _ _ (by decide) rfl rfl, ?_⟩
  rw [exact_observation]
  norm_num [endpointValue, wrongBounds, scale, IScalar.ofInt_val_eq]

private theorem first_subtree : twoForest.subtree 0 = {0} := by
  ext v
  fin_cases v <;> decide

private theorem outlet_subtree : twoForest.subtree 1 = Finset.univ := by
  ext v
  fin_cases v <;> decide

/-- The actual currents are 28 and 40 over the residual denominator. -/
theorem two_cell_actual_energy :
    twoGraph.currentEnergy (twoForest.treeCurrent twoProblem.primalResidual) = energyValue 3168#u128 := by
  have first : twoForest.treeCurrent twoProblem.primalResidual 0 = 28 / (scale : ℝ) := by
    change twoForest.treeCurrent twoProblem.primalResidual (twoForest.edge 0) = _
    rw [twoForest.treeCurrent_edge]
    change (1 : ℝ) * (∑ v ∈ twoForest.subtree 0, twoProblem.primalResidual v) = _
    simp [first_subtree, two_residual]
  have outlet : twoForest.treeCurrent twoProblem.primalResidual 1 = 40 / (scale : ℝ) := by
    change twoForest.treeCurrent twoProblem.primalResidual (twoForest.edge 1) = _
    rw [twoForest.treeCurrent_edge]
    change (1 : ℝ) * (∑ v ∈ twoForest.subtree 1, twoProblem.primalResidual v) = _
    norm_num [outlet_subtree, two_residual, Fin.sum_univ_two, scale]
  norm_num [GroundedGraph.currentEnergy, Fin.sum_univ_two, first, outlet, twoGraph, energyValue,
    scale, UScalar.ofNatCore_val_eq]

/-- The wide residual square fits, but multiplying it by four does not. The other cases
exercise the individual checked multiplication and addition boundaries. -/
theorem overflow_refused :
    extend_path_bound 18446744073709551615#u64 1#u64 true = ok none ∧
    extend_path_bound 0#u64 9223372036854775808#u64 false = ok none ∧
    accumulate_residual_square 0#u128 18446744073709551616#u128 = ok none ∧
    accumulate_residual_square 340282366920938463463374607431768211455#u128 1#u128 = ok none ∧
    foldResidualNorm 0#u128 [0#u128, 18446744073709551614#u128] =
      ok (some 340282366920938463389587631136930004996#u128) ∧
    prepareResidualEnergy 4#u64 [0#u128, 18446744073709551614#u128] = ok none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Navier.SharedPrimal.Regressions
