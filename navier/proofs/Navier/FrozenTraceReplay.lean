import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Navier.FrozenTraceReplay.Entropy
import Navier.FrozenTraceReplay.FrozenTrace
import Navier.FrozenTraceReplay.Obstructions
import Navier.FrozenTraceReplay.PartialSummary
import Navier.FrozenTraceReplay.Summary
import Navier.FrozenTraceReplay.VariationBudget
import Navier.FrozenTraceReplay.WindowReplay

namespace Navier.FrozenTraceReplay

set_option autoImplicit false
set_option warningAsError true

open FrozenTrace
open scoped BigOperators

/-- The bracket's measured coordinates approximate every stage boundary readout of the same
frozen history, with its exact forcing offset. Use `certify_frozen_partial_summary` for
elapsed stops inside a window of this same bracket. -/
theorem certify_frozen_summary {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {tolerance : ℝ}
    (positive : 0 < tolerance) (sites : ι ≃ Fin n) (initial : AffineRow ℝ ι)
    (before stages : List (Stage ℝ ι))
    (budget : totalCharge (chargedEdges ((Prefix.initial sites initial).after before) stages) ≤ 1 / 2) :
    let start := (Prefix.initial sites initial).after before
    let edges := chargedEdges start stages
    let selected := selectedAnchors tolerance start.affineRow edges
    let basis := anchorBasis tolerance start.affineRow edges
    selected.length ≤ 1 + ⌈(1 / 2 : ℝ) / tolerance⌉₊ ∧
      ∀ position : Fin (stages.length + 1), ∃ index : Fin selected.length,
        ∀ input : ι → ℝ, (∀ i, |input i| ≤ 1) →
          let history := before ++ stages.take position
          let arrived := start.after (stages.take position)
          |(observationAfter initial history).eval (replay sites input history) -
            ((anchorMeasurements basis input).get index +
              arrived.affineRow.offset)| ≤ tolerance := by
  dsimp only
  let start := (Prefix.initial sites initial).after before
  let edges := chargedEdges start stages
  have bounded : EdgeChargesBound AffineRow.coefficientDistance start.affineRow edges :=
    chargedEdges_bound start stages
  refine ⟨(anchorMeasurements_count_le positive bounded).trans ?_, ?_⟩
  · exact Nat.add_le_add_left (Nat.ceil_mono (div_le_div_of_nonneg_right budget positive.le)) 1
  intro position
  obtain ⟨visit, assigned, _, rowEq⟩ := frozen_anchor_visit_at positive.le start stages position
  obtain ⟨index, _, accurate⟩ := chronologicalAnchors_readout positive.le bounded assigned
  refine ⟨index, fun input cube => ?_⟩
  have replayEq := traceAfter_chargedEdges_take_eval sites initial before stages position input
  change (traceAfter start.affineRow (edges.take position)).eval input = _ at replayEq
  rw [chargedEdges_take, traceAfter_chargedEdges] at replayEq
  rw [← replayEq, ← rowEq]
  exact accurate input cube

section BoundedEncoding

variable {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι]

private theorem traceRows_oneNorm_le (start : Prefix K ι) (stages : List (Stage K ι))
    {bound : K} (startBound : (∑ i, |start.observation.coefficient i|) ≤ bound)
    (stageBound : ∀ stage ∈ stages, (∑ i, |stage.observation.coefficient i|) ≤ bound) :
    ∀ row ∈ traceRows start stages, (∑ i, |row.coefficient i|) ≤ bound := by
  induction stages generalizing start with
  | nil =>
    intro row member
    have same : row = start.affineRow := by simpa [traceRows, chargedEdges] using member
    subst row
    simpa only [Prefix.affineRow_coefficient] using
      (Substochastic.vecMul_oneNorm_le (A := start.matrix) start.substochastic
        start.observation.coefficient).trans startBound
  | cons stage rest ih =>
    intro row member
    change row ∈ start.affineRow :: traceRows (start.advance stage) rest at member
    rcases List.mem_cons.mp member with rfl | later
    · simpa only [Prefix.affineRow_coefficient] using
        (Substochastic.vecMul_oneNorm_le (A := start.matrix) start.substochastic
          start.observation.coefficient).trans startBound
    · exact ih (start.advance stage) (stageBound stage List.mem_cons_self)
        (fun next membership => stageBound next (List.mem_cons_of_mem _ membership)) row later

/-- The selected coordinates inherit the bound on the terminal observation rows.
In particular, hat rows of one-norm at most one give an encoding into the unit cube. -/
theorem frozen_anchor_measurements_abs_le (start : Prefix K ι) (stages : List (Stage K ι))
    {bound : K} (startBound : (∑ i, |start.observation.coefficient i|) ≤ bound)
    (stageBound : ∀ stage ∈ stages, (∑ i, |stage.observation.coefficient i|) ≤ bound)
    (tolerance : K) (input : ι → K) (cube : ∀ i, |input i| ≤ 1)
    (index : Fin (selectedAnchors tolerance start.affineRow (chargedEdges start stages)).length) :
    |(anchorMeasurements (anchorBasis tolerance start.affineRow (chargedEdges start stages))
      input).get index| ≤ bound := by
  obtain ⟨row, membership, basisEq⟩ := anchorBasis_actual tolerance start.affineRow
    (chargedEdges start stages) index
  rw [anchorMeasurements_get, basisEq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
    (traceRows_oneNorm_le start stages startBound stageBound row membership))
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (cube i)

end BoundedEncoding

end Navier.FrozenTraceReplay
