import Max.Arithmetic.FiniteReturnHistoryReceipt
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Equal calibration and different three-transition decisions

The four states register a visible bit and a hidden bit. The flip probabilities
are three eighths and five eighths on the two hidden states. The persistent
refinement preserves the hidden bit. The other refinement resets the hidden
state after each visible pair.
-/

namespace Max.FiniteReturnLumping.Evidence

open scoped BigOperators

set_option autoImplicit false

private def blocks : Fin 4 → Bool := ![false, false, true, true]

private def uniformModel (P : Fin 4 → Fin 4 → ℚ) (nonneg : ∀ i j, 0 ≤ P i j)
    (norm : ∀ i, ∑ j, P i j = 1) (symmetric : ∀ i j, P i j = P j i) : Model (Fin 4) Bool where
  P := P
  pi := fun _ => 1 / 4
  block := blocks
  block_surjective := by
    intro b
    cases b
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  P_nonneg := nonneg
  P_sum := norm
  pi_pos := fun _ => by decide +kernel
  pi_sum := by decide +kernel
  stationary j := by
    calc
      (∑ i, (1 / 4 : ℚ) * P i j) = (1 / 4 : ℚ) * ∑ i, P j i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => congrArg ((1 / 4 : ℚ) * ·) (symmetric i j)
      _ = _ := by rw [norm, mul_one]

private def persistentRows : Fin 4 → Fin 4 → ℚ :=
  ![![5/8, 0, 3/8, 0], ![0, 3/8, 0, 5/8], ![3/8, 0, 5/8, 0], ![0, 5/8, 0, 3/8]]

private def resetRows (i j : Fin 4) : ℚ :=
  (![![25, 15, 9, 15], ![15, 9, 15, 25], ![9, 15, 25, 15], ![15, 25, 15, 9]] : Fin 4 → Fin 4 → ℚ) i j / 64

def persistent : Model (Fin 4) Bool :=
  uniformModel persistentRows (by decide +kernel) (by decide +kernel) (by decide +kernel)

def reset : Model (Fin 4) Bool :=
  uniformModel resetRows (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem reversible_refinements : persistent.DetailedBalance ∧ reset.DetailedBalance := by
  unfold Model.DetailedBalance
  decide +kernel

theorem exact_pair_reset : ∀ i j,
    reset.P i j = reset.q i (reset.block j) * reset.pi j * reset.q j (reset.block i) /
      (reset.m (reset.block i) * reset.K (reset.block i) (reset.block j)) := by
  decide +kernel

/-- The stationary law, aggregation and entire hidden-to-block rows agree. -/
theorem same_row_evidence :
    (∀ i, persistent.pi i = reset.pi i ∧ persistent.block i = reset.block i) ∧
    (∀ i b, persistent.q i b = reset.q i b) ∧
    (∀ a b, persistent.K a b = reset.K a b) := by
  decide +kernel

private def stationaryMass (M : Model (Fin 4) Bool) (n : ℕ) : Word Bool (n + 1) → ℚ :=
  historyMass M.P M.block M.pi n

theorem same_two_transition_law : ∀ w : Word Bool 3,
    stationaryMass persistent 2 w = stationaryMass reset 2 w := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- A single tolerance separates the two whole-history decisions at three transitions. -/
theorem same_evidence_opposite_history_decisions :
    persistent.historyTV 3 = 3/64 ∧ reset.historyTV 3 = 33/1024 ∧
      1/25 < persistent.historyTV 3 ∧ reset.historyTV 3 < 1/25 := by
  decide +kernel

theorem stationary_upper_decision :
    checkStationaryHistory reset.P reset.pi reset.block 3 (1/10) = .certified (3/32) ∧
    checkStationaryHistory reset.P reset.pi reset.block 3 (1/25) = .unresolved (3/32) ∧
    checkStationaryHistory reset.P reset.pi reset.block 1 0 = .certified 0 ∧
    checkStationaryHistory reset.P reset.pi reset.block 1 (-1/100) = .invalidEvidence := by
  decide +kernel

/-- A zero-transition check still validates the registered stationary law. -/
theorem zero_horizon_validates_initial_law :
    checkStationaryHistory reset.P reset.pi reset.block 0 0 = .certified 0 ∧
    checkStationaryHistory reset.P (fun _ => 0) reset.block 0 0 = .invalidEvidence := by
  decide +kernel

private def unevenRows : Fin 3 → Fin 3 → ℚ :=
  !![1/4, 1/4, 1/2;
     1/4, 1/2, 1/4;
     1/4, 1/8, 5/8]

private def unevenPi : Fin 3 → ℚ := ![1/4, 1/4, 1/2]

private def unevenBlocks : Fin 3 → Bool := ![true, false, true]

/-- The nonsingleton block has two nonconsecutive hidden states with unequal stationary
weights. The resulting squared row error gives an exact bound of `1/192` at two steps. -/
theorem uneven_block_exact_history_replay :
    checkStationaryHistory unevenRows unevenPi unevenBlocks 2 (1/192) = .certified (1/192) ∧
    checkStationaryHistory unevenRows unevenPi unevenBlocks 2 (1/256) = .unresolved (1/192) := by
  decide +kernel

end Max.FiniteReturnLumping.Evidence
