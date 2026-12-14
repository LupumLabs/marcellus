import Max.Heat.AsynchronousPassivePort
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.LinearCombination

/-! Unit-impedance LC receipts and scalar error accounting for asynchronous ports. -/

namespace Max.AsynchronousPortComparison

open AsynchronousPassivePort

set_option autoImplicit false

def midpoint (before after : ℚ) : ℚ := (before + after) / 2

def stateEnergy (state : ℚ) : ℚ := state ^ 2 / 2

def outgoing (side : Side) (input middle : ℚ) : ℚ :=
  match side with
  | .left => middle - input
  | .right => input - middle

/-- Left is the capacitor and right is the inductor. Flow is inward on both ports. -/
structure MidpointReceipt (side : Side) (r : Receipt ℚ) : Prop where
  state : r.after - r.before = r.cell.length * (2 * r.input - midpoint r.before r.after)
  output : r.output = outgoing side r.input (midpoint r.before r.after)
  externalWork : r.externalWork = 0
  componentLoss : r.loss = 0

def config (delay horizon : ℚ) (delay_nonneg : 0 ≤ delay) : Config ℚ where
  impedance := 1
  impedance_pos := by decide
  delay := delay
  delay_nonneg := delay_nonneg
  horizon := horizon
  energy := fun _ => stateEnergy
  localStep := MidpointReceipt

theorem midpoint_receipt_work {side : Side} {r : Receipt ℚ} (admitted : MidpointReceipt side r) :
    stateEnergy r.after - stateEnergy r.before =
      r.cell.length * (r.input ^ 2 - r.output ^ 2) := by
  calc
    _ = (r.after - r.before) * midpoint r.before r.after := by unfold stateEnergy midpoint; ring
    _ = _ := by
      rw [admitted.state, admitted.output]
      cases side <;> simp only [outgoing] <;> ring

theorem checked_midpoint_receipt {delay horizon : ℚ} {delay_nonneg : 0 ≤ delay}
    {side : Side} {committed : ℚ} {reserved : Reservation} {r : Receipt ℚ}
    (sameCell : r.cell = reserved.cell) (sameBefore : r.before = committed)
    (sameInput : r.input = reserved.input) (physics : MidpointReceipt side r) :
    r.Checked (config delay horizon delay_nonneg) side committed reserved := by
  refine ⟨sameCell, sameBefore, sameInput, physics, ?_, ?_, ?_⟩
  · dsimp [config, stateEnergy]
    positivity
  · rw [physics.componentLoss]
  · have work := midpoint_receipt_work physics
    simp only [config, waveCredit, Receipt.packet, Fragment.credit, Fragment.duration,
      div_one, physics.externalWork, physics.componentLoss, add_zero, sub_zero]
    rw [work]
    ring

/-- The two exact row equalities need no division by the receiving cell length. -/
theorem midpoint_equations {side : Side} {r : Receipt ℚ} :
    MidpointReceipt side r ↔
      (2 + r.cell.length) * r.after = (2 - r.cell.length) * r.before +
        4 * r.cell.length * r.input ∧
      (match side with
        | .left => 2 * r.output = r.before + r.after - 2 * r.input
        | .right => 2 * r.output = 2 * r.input - r.before - r.after) ∧
      r.externalWork = 0 ∧ r.loss = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, h.externalWork, h.componentLoss⟩
    · have state := h.state
      unfold midpoint at state
      linear_combination 2 * state
    · have output := h.output
      cases side <;> dsimp [outgoing, midpoint] at output ⊢ <;> linarith
  · rintro ⟨state, output, work, loss⟩
    refine ⟨?_, ?_, work, loss⟩
    · unfold midpoint
      linear_combination state / 2
    · cases side <;> dsimp [outgoing, midpoint] at output ⊢ <;> linarith

/-- A shared signed amplitude scale cancels from the midpoint state equation. -/
theorem midpoint_state_words (before after input : ℤ) (ticks tickScale amplitudeScale : ℕ)
    (timeScale : tickScale ≠ 0) (stateScale : amplitudeScale ≠ 0) :
    ((2 : ℚ) + (ticks : ℚ) / tickScale) * ((after : ℚ) / amplitudeScale) =
        (2 - (ticks : ℚ) / tickScale) * ((before : ℚ) / amplitudeScale) +
          4 * ((ticks : ℚ) / tickScale) * ((input : ℚ) / amplitudeScale) ↔
      ((2 : ℤ) * tickScale + ticks) * after = (2 * (tickScale : ℤ) - ticks) * before +
        4 * (ticks : ℤ) * input := by
  have ht : (tickScale : ℚ) ≠ 0 := by exact_mod_cast timeScale
  have hs : (amplitudeScale : ℚ) ≠ 0 := by exact_mod_cast stateScale
  have equivalent :
      ((2 : ℚ) + (ticks : ℚ) / tickScale) * ((after : ℚ) / amplitudeScale) =
          (2 - (ticks : ℚ) / tickScale) * ((before : ℚ) / amplitudeScale) +
            4 * ((ticks : ℚ) / tickScale) * ((input : ℚ) / amplitudeScale) ↔
        (2 * (tickScale : ℚ) + ticks) * after = (2 * (tickScale : ℚ) - ticks) * before +
          4 * (ticks : ℚ) * input := by
    field_simp
  rw [equivalent]
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

theorem effort_flow_matching (aC bC aL bL : ℚ) :
    ((aC + bC) - (aL + bL)) ^ 2 + ((aC - bC) + (aL - bL)) ^ 2 =
      2 * ((aC - bL) ^ 2 + (aL - bC) ^ 2) := by
  ring

def initialState (q p : ℚ) : Side → ℚ
  | .left => q
  | .right => p

def initialWave (q p : ℚ) : Side → ℚ
  | .left => (q + p) / 2
  | .right => (q - p) / 2

/-- At startup the constant prehistory matches the crossed signed output. -/
theorem initial_wave_compatible (q p : ℚ) (side : Side) :
    outgoing side (initialWave q p side.other) (initialState q p side) = initialWave q p side := by
  cases side <;> simp [Side.other, initialState, initialWave, outgoing] <;> ring

theorem compatible_wave_unique (q p : ℚ) (history : Side → ℚ)
    (compatible : ∀ side, outgoing side (history side.other) (initialState q p side) =
      history side) :
    history = initialWave q p := by
  have left := compatible .left
  have right := compatible .right
  dsimp [Side.other, initialState, outgoing] at left right
  funext side
  cases side <;> dsimp [initialWave] <;> linarith

def compatibleHistory (q p delay : ℚ) (positiveDelay : 0 < delay) (side : Side) :
    List Fragment :=
  [⟨⟨-delay, 0, by linarith⟩, initialWave q p side, 0⟩]

theorem initial_admission (q p delay horizon : ℚ) (positiveDelay : 0 < delay) :
    InitialAdmission (config delay horizon positiveDelay.le) (initialState q p)
      (compatibleHistory q p delay positiveDelay) := by
  refine ⟨?_, ?_, ?_⟩
  · intro side
    exact Tiles.single (⟨⟨-delay, 0, by linarith⟩, initialWave q p side, 0⟩ : Fragment)
  · intro side f hf
    simp only [compatibleHistory, List.mem_singleton] at hf
    subst f
    rfl
  · intro side
    dsimp [config, stateEnergy]
    positivity

theorem initial_history_credit (q p delay : ℚ) (positiveDelay : 0 < delay) :
    Side.sum (fun side => Fragment.totalCredit 1 (compatibleHistory q p delay positiveDelay side)) =
      delay * (stateEnergy q + stateEnergy p) := by
  simp [Side.sum, compatibleHistory, Fragment.credit, Fragment.duration, Cell.length,
    waveCredit, initialWave, stateEnergy]
  ring

section Comparison

open scoped BigOperators

/-- Error credit at a close. The zero-mean output fluctuation contributes its variance. -/
theorem close_error_energy (duration before after input bias variance : ℝ)
    (step : after - before = duration * (2 * input - (before + after) / 2 - bias)) :
    (after ^ 2 - before ^ 2) / 2 +
        (duration * ((before + after) / 2 - input + bias) ^ 2 + variance) -
        duration * input ^ 2 =
      variance - bias * (after - before) := by
  linear_combination ((before + after) / 2 + bias) * step

theorem closed_cells_bound {n : ℕ} (bias variance change : Fin n → ℝ)
    {biasBudget varianceBudget maxError : ℝ} (error_nonneg : 0 ≤ maxError)
    (bias_bound : (∑ i, |bias i|) ≤ biasBudget)
    (variance_bound : (∑ i, variance i) ≤ varianceBudget)
    (increments : ∀ i, |change i| ≤ 2 * maxError) :
    (∑ i, (variance i - bias i * change i)) ≤ varianceBudget + 2 * maxError * biasBudget := by
  calc
    _ ≤ ∑ i, (variance i + (2 * maxError) * |bias i|) := by
      apply Finset.sum_le_sum
      intro i _
      have signed := neg_le_abs (bias i * change i)
      rw [abs_mul] at signed
      have magnitude := mul_le_mul_of_nonneg_left (increments i) (abs_nonneg (bias i))
      linarith
    _ = (∑ i, variance i) + (2 * maxError) * (∑ i, |bias i|) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := add_le_add variance_bound
      (mul_le_mul_of_nonneg_left bias_bound (by positivity))

/-- A rational coefficient suffices to absorb the signed prefix bias term. -/
theorem endpoint_error_bound {step bias variance maxError : ℝ}
    (step_nonneg : 0 ≤ step) (bias_nonneg : 0 ≤ bias) (variance_nonneg : 0 ≤ variance)
    (prefixBound : maxError ^ 2 / 2 ≤ variance * step ^ 2 + 2 * bias * step * maxError) :
    maxError ≤ (4 * bias + variance + 1) * step := by
  let factor := 4 * bias + variance + 1
  have slack : 0 ≤ factor ^ 2 - 4 * bias * factor - 2 * variance := by
    dsimp [factor]
    nlinarith [mul_nonneg bias_nonneg (show 0 ≤ variance + 1 by linarith), sq_nonneg variance]
  by_contra! larger
  change factor * step < maxError at larger
  have factor_pos : 0 < factor := by dsimp [factor]; linarith
  have error_pos := (mul_nonneg factor_pos.le step_nonneg).trans_lt larger
  have remainder_nonneg : 0 ≤ factor - 4 * bias := by dsimp [factor]; linarith
  have product := mul_pos (sub_pos.mpr larger)
    (add_pos_of_pos_of_nonneg error_pos (mul_nonneg remainder_nonneg step_nonneg))
  have scaled := mul_nonneg slack (sq_nonneg step)
  nlinarith [product, scaled]

theorem packet_count_bound {n : ℕ} (packet : Fin n → ℝ) (cap : ℝ)
    (published : ∀ i, packet i ≤ cap) : ∑ i, packet i ≤ (n : ℝ) * cap := by
  calc
    _ ≤ ∑ _ : Fin n, cap := Finset.sum_le_sum (fun i _ => published i)
    _ = _ := by simp [nsmul_eq_mul]

/-- With one abstract capped publication per step, their sum can be of order one power larger. -/
theorem packet_count_cannot_improve (constant : ℝ) :
    ∃ n : ℕ, 0 < n ∧
      constant * ((n : ℝ)⁻¹)^2 < ∑ _ : Fin n, ((n : ℝ)⁻¹)^2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max constant 0)
  have hpos := (le_max_right constant 0).trans_lt hn
  refine ⟨n, by exact_mod_cast hpos, ?_⟩
  have hconstant := (le_max_left constant 0).trans_lt hn
  simpa [nsmul_eq_mul] using
    mul_lt_mul_of_pos_right hconstant (show 0 < ((n : ℝ)⁻¹)^2 by positivity)

end Comparison

/--
info: 'Max.AsynchronousPortComparison.checked_midpoint_receipt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms checked_midpoint_receipt

/--
info: 'Max.AsynchronousPortComparison.close_error_energy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms close_error_energy

end Max.AsynchronousPortComparison
