import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Max.Arithmetic.DirectedRedistributionBarrier
import Max.Arithmetic.DirectedRedistributionCanonical
import Max.Arithmetic.DirectedRedistributionSchedule

/-! Exact directed controls for reserves and canonical pairs. -/

namespace Max.DirectedRedistribution.Controls

open scoped BigOperators

set_option autoImplicit false

private def benchmark : Network (Fin 2) where
  amount := ![![0, 2], ![3, 0]]
  loopless v := by fin_cases v <;> rfl

/-- Incoming credits for one full period miss smaller reduced scripts. -/
theorem weighted_cut_accepts_zero_reserve :
    (∀ v, benchmark.laplacian ![3, 2] v = 0) ∧
    (∀ v, (benchmark.degree v : ℤ) ≤
      ∑ u ∈ (Finset.univ : Finset (Fin 2)).erase v, (benchmark.amount u v : ℤ) * ![3, 2] u) ∧
    ¬ benchmark.Universal ![0, 0] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  apply benchmark.not_universal_of_frozen_canonical _ ![2, 1]
  · intro h
    have coordinate : benchmark.laplacian ![2, 1] 0 = 1 := by decide +kernel
    have hz := congrFun h (0 : Fin 2)
    simp [coordinate] at hz
  · decide +kernel

private def forward : Schedule (Fin 2) :=
  .append (.fire 1) (.repeat 2 (.fire 0))

private def backward : Schedule (Fin 2) :=
  .append (.fire 1) (.fire 0)

theorem asymmetric_pair_receipts :
    benchmark.checkReservedSchedule ![1, 0] ![0, 1] ![0, 3] forward = true ∧
    benchmark.checkReservedSchedule ![0, 1] ![1, 0] ![0, 3] backward = true := by
  decide +kernel

private def cycle : Network (Fin 3) where
  amount := ![![0, 2, 0], ![0, 0, 1], ![2, 0, 0]]
  loopless v := by fin_cases v <;> rfl

private def period : Fin 3 → ℤ := ![1, 2, 1]
private def phase : Fin 3 → ℤ := ![1, 1, 1]

/-- In an unequal period, a reduced bad phase can be positive at every vertex. -/
theorem all_positive_bad_phase :
    (∀ v, cycle.laplacian period v = 0) ∧
    (∀ v, 0 < phase v ∧ phase v ≤ period v) ∧
    phase 1 < period 1 ∧
    ¬ cycle.Universal ![1, 0, 0] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  apply cycle.not_universal_of_frozen_canonical _ phase
  · intro h
    have coordinate : cycle.laplacian phase 2 = 1 := by decide +kernel
    have hz := congrFun h (2 : Fin 3)
    simp [coordinate] at hz
  · decide +kernel

open Network.BarrierControls in
/-- The comparison inventory can be negative and the implied prefix can be illegal. -/
theorem negative_virtual_comparison :
    spentNetwork.checkBarrier spentPeriod ![1, 0] ![0, 1] ![0, 0] ![2, 1] ![1, 1] = true ∧
    Network.inventory ![0, 1] ![0, 0] 0 + spentNetwork.laplacian ![1, 1] 0 = -2 ∧
    ¬ spentNetwork.Legal (Network.inventory ![1, 0] ![0, 0]) [0] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  simp only [Network.Legal]
  decide +kernel

end Max.DirectedRedistribution.Controls
