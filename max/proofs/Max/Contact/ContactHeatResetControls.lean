import Max.Contact.ContactHeatReset

/-! # Exact passive-reset controls

All controls use the same connected four-capacitor checked family. Its marked
contact witness depends only on the voltage difference across contact `01`.
A charge-conserving averaging reset can increase that witness, and resets
with identical witness drops can remove different amounts of stored energy.
-/

namespace Max.ContactHeatReset.Controls

open Max.ContactHeatRC Max.ContactHeatSchedule Matrix
open Max.ContactHeatSchedule.FourCapacitors (modes pulse switched)
open Max.ContactHeatPath (firstGap logarithmic_delay)

set_option autoImplicit false

noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

private def Adjacent (i j : Fin 4) : Prop :=
  ∃ e, (i = modes.graph.tail e ∧ j = modes.graph.head e) ∨
    (i = modes.graph.head e ∧ j = modes.graph.tail e)

theorem modes_connected : modes.graph.Connected := by
  change ∀ i j, Relation.ReflTransGen Adjacent i j
  letI : Std.Symm Adjacent := ⟨by
    rintro i j ⟨e, h | h⟩
    · exact ⟨e, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨e, Or.inl ⟨h.2, h.1⟩⟩⟩
  have reach (i : Fin 4) : Relation.ReflTransGen Adjacent 2 i := by
    fin_cases i
    · exact .single ⟨1, Or.inr ⟨rfl, rfl⟩⟩
    · exact .single ⟨2, Or.inr ⟨rfl, rfl⟩⟩
    · exact .refl
    · exact .single ⟨3, Or.inl ⟨rfl, rfl⟩⟩
  exact fun i j => (Relation.ReflTransGen.stdSymm.symm 2 i (reach i)).trans (reach j)

private theorem capacity_eq (i : Fin 4) : modes.capacity i = 3 / 2 := rfl

private theorem charge_eq (v : Fin 4 → ℝ) :
    totalCharge modes.capacity v = (3/2) * (v 0 + v 1 + v 2 + v 3) := by
  simp only [totalCharge, Fin.sum_univ_four, capacity_eq]
  ring

private theorem energy_eq (v : Fin 4 → ℝ) :
    storedEnergy modes.capacity v = (3/4) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
  simp only [storedEnergy, Fin.sum_univ_four, capacity_eq]
  ring

private theorem potential_eq (v : Fin 4 → ℝ) :
    modes.uncenteredPotential v = (v 0 - v 1)^2 / 4 := by
  change potential (fun _ => 3/2) ((1/9 : ℝ) • !![1,-1,0,0; -1,1,0,0; 0,0,0,0; 0,0,0,0]) v = _
  norm_num [potential, Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.diagonal]
  ring

/-- Averaging nodes `0` and `2` removes stored energy while increasing the
marked-contact potential. -/
theorem passive_reset_increases_witness :
    let before : Fin 4 → ℝ := ![0, 0, 1, -1]
    let after : Fin 4 → ℝ := ![1/2, 0, 1/2, -1]
    PassiveReset modes.capacity before after ∧
    energyDrop modes.capacity before after = 3/8 ∧
    witnessDrop modes before after = -1/16 := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    norm_num [charge_eq, energy_eq, energyDrop, witnessDrop, potential_eq]

/-- Both resets average `01` starting from the same voltages. The second
also averages `23`, which removes additional energy at the same witness drop. -/
theorem equal_witness_drop_distinct_losses :
    let before : Fin 4 → ℝ := ![1, -1, 1, -1]
    let afterFirst : Fin 4 → ℝ := ![0, 0, 1, -1]
    let afterBoth : Fin 4 → ℝ := ![0, 0, 0, 0]
    PassiveReset modes.capacity before afterFirst ∧ PassiveReset modes.capacity before afterBoth ∧
    witnessDrop modes before afterFirst = 1 ∧ witnessDrop modes before afterBoth = 1 ∧
    energyDrop modes.capacity before afterFirst = 3/2 ∧ energyDrop modes.capacity before afterBoth = 3 := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [charge_eq, energy_eq, energyDrop, witnessDrop, potential_eq]

/-- Averaging `02` can make the positive witness drop larger than the
stored energy removed, giving a negative correction for this reset. -/
theorem reset_loss_below_witness_drop :
    let before : Fin 4 → ℝ := ![2, -2, 0, 0]
    let after : Fin 4 → ℝ := ![1, -2, 1, 0]
    PassiveReset modes.capacity before after ∧
    energyDrop modes.capacity before after = 3/2 ∧
    witnessDrop modes before after = 7/4 := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    norm_num [charge_eq, energy_eq, energyDrop, witnessDrop, potential_eq]

private theorem pulse_initial (m : Bool) (a : ℝ) : (pulse m a).initial = ![a, -a, 0, 0] := by
  change ![a * firstGap 0, -(a * firstGap 0), 0, 0] = _
  simp [firstGap]

private theorem pulse_terminal (m : Bool) (a : ℝ) : (pulse m a).terminal = ![a/2, -(a/2), 0, 0] := by
  change ![a * firstGap (Real.log 2 / 2), -(a * firstGap (Real.log 2 / 2)), 0, 0] = _
  rw [logarithmic_delay, mul_one_div]

/-- The reset mixes a quarter of each voltage on `01` into the other.
The two nonzero pulses contribute `48` and `3` units of marked heat. The
reset loss raises the total to `69`, while the witness endpoint drop is `63`. -/
theorem passive_switch_breaks_endpoint_balance :
    let first := pulse false 8
    let second := pulse true 2
    let s := switched 8 2
    first.mode ≠ second.mode ∧ 0 < first.duration ∧ 0 < second.duration ∧
    first.terminal = ![4, -4, 0, 0] ∧ second.initial = ![2, -2, 0, 0] ∧
    AdmitsResets s ∧ first.heat = 48 ∧ second.heat = 3 ∧ resetLoss s = 18 ∧
    witnessDrop modes first.terminal second.initial = 12 ∧ resetRemainder s = 6 ∧
    s.heat + resetLoss s = 69 ∧ witnessDrop modes s.initial s.terminal = 63 ∧ ¬ ResetsExact s := by
  dsimp only
  have different : (pulse false 8).mode ≠ (pulse true 2).mode := Bool.false_ne_true
  have before : (pulse false 8).terminal = ![4, -4, 0, 0] := by
    rw [pulse_terminal]
    norm_num
  have after := pulse_initial true 2
  have reset : PassiveReset modes.capacity (pulse false 8).terminal (pulse true 2).initial := by
    rw [before, after]
    constructor <;> norm_num [charge_eq, energy_eq]
  have admits : AdmitsResets (switched 8 2) := by
    simpa [switched, AdmitsResets, Schedule.terminal] using reset
  have firstHeat : (pulse false 8).heat = 48 := by
    norm_num [Episode.heat_eq, pulse_initial, before, potential_eq]
  have secondHeat : (pulse true 2).heat = 3 := by
    norm_num [Episode.heat_eq, after, pulse_terminal, potential_eq]
  refine ⟨different, (pulse false 8).duration_pos, (pulse true 2).duration_pos, before, after,
    admits, firstHeat, secondHeat, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [switched, resetLoss, resetRemainder, ResetsExact, Schedule.initial,
      Schedule.terminal, Schedule.heat, before, after, pulse_initial, pulse_terminal,
      firstHeat, secondHeat, energyDrop, energy_eq, witnessDrop, potential_eq]

private theorem episodes_with_endpoints (m n : Bool) (before after : Fin 4 → ℝ) :
    ∃ first second : Episode modes, first.mode = m ∧ second.mode = n ∧
      first.terminal = before ∧ second.initial = after := by
  obtain ⟨v, initialV, evolvesV⟩ := follows_exists modes.capacity before
    (modes.graph.laplacian (modes.rates m))
  obtain ⟨w, initialW, evolvesW⟩ := follows_exists modes.capacity after
    (modes.graph.laplacian (modes.rates n))
  let first : Episode modes := ⟨m, 1, zero_lt_one, fun t => v (t - 1), by
    intro t i
    simpa only [Function.comp_def, id_eq, mul_one] using
      (evolvesV (t - 1) i).comp t ((hasDerivAt_id t).sub_const 1)⟩
  let second : Episode modes := ⟨n, 1, zero_lt_one, w, evolvesW⟩
  exact ⟨first, second, rfl, rfl, by simpa [first, Episode.terminal] using initialV, initialW⟩

/-- Averaging `02` can also make the nonzero reset loss equal the witness
drop. A source-free episode in each mode realizes the two reset endpoints. -/
theorem averaging_switch_preserves_endpoint_balance :
    ∃ first second : Episode modes,
      first.mode = false ∧ second.mode = true ∧
      first.terminal = ![4, -3, 0, -1] ∧ second.initial = ![2, -3, 2, -1] ∧
      let s := (Schedule.single first).snoc second
      AdmitsResets s ∧ resetLoss s = 6 ∧ witnessDrop modes first.terminal second.initial = 6 ∧
      ResetsExact s ∧ s.heat + resetLoss s = witnessDrop modes s.initial s.terminal := by
  obtain ⟨first, second, firstMode, secondMode, before, after⟩ :=
    episodes_with_endpoints false true ![4, -3, 0, -1] ![2, -3, 2, -1]
  have reset : PassiveReset modes.capacity first.terminal second.initial := by
    rw [before, after]
    constructor <;> norm_num [charge_eq, energy_eq]
  let s := (Schedule.single first).snoc second
  have loss : resetLoss s = 6 := by
    norm_num [s, resetLoss, Schedule.terminal, before, after, energyDrop, energy_eq]
  have drop : witnessDrop modes first.terminal second.initial = 6 := by
    norm_num [before, after, witnessDrop, potential_eq]
  have exactReset : ResetsExact s := by
    norm_num [s, ResetsExact, Schedule.terminal, before, after, energyDrop, energy_eq,
      witnessDrop, potential_eq]
  refine ⟨first, second, firstMode, secondMode, before, after, ?_, loss, drop, exactReset, ?_⟩
  · simpa [AdmitsResets, Schedule.terminal] using reset
  · exact exactReset.endpoint

/-- Averaging `23` before the middle pulse removes six units of energy and
leaves the witness unchanged. Partially averaging `02` after the pulse
removes `63` units of energy and drops the witness by `69`. The opposite
corrections cancel in the endpoint balance. -/
theorem opposite_reset_remainders_cancel :
    ∃ first last : Episode modes,
      first.mode = false ∧ last.mode = false ∧
      first.terminal = ![26, -26, 2, -2] ∧ last.initial = ![7, -13, 6, 0] ∧
      let middle := pulse true 26
      let throughMiddle := (Schedule.single first).snoc middle
      let s := throughMiddle.snoc last
      middle.initial = ![26, -26, 0, 0] ∧ middle.terminal = ![13, -13, 0, 0] ∧
      AdmitsResets s ∧ resetLoss throughMiddle = 6 ∧ resetLoss s = 69 ∧
      resetRemainder throughMiddle = 6 ∧ resetRemainder s = 0 ∧ ¬ ResetsExact s ∧
      s.heat + resetLoss s = witnessDrop modes s.initial s.terminal := by
  obtain ⟨first, last, firstMode, lastMode, before, after⟩ :=
    episodes_with_endpoints false false ![26, -26, 2, -2] ![7, -13, 6, 0]
  have middleStart := pulse_initial true 26
  have middleEnd : (pulse true 26).terminal = ![13, -13, 0, 0] := by
    rw [pulse_terminal]
    norm_num
  have firstReset : PassiveReset modes.capacity first.terminal (pulse true 26).initial := by
    rw [before, middleStart]
    constructor <;> norm_num [charge_eq, energy_eq]
  have lastReset : PassiveReset modes.capacity (pulse true 26).terminal last.initial := by
    rw [middleEnd, after]
    constructor <;> norm_num [charge_eq, energy_eq]
  let throughMiddle := (Schedule.single first).snoc (pulse true 26)
  let s := throughMiddle.snoc last
  have admitted : AdmitsResets s := ⟨⟨trivial, firstReset⟩, lastReset⟩
  have values : resetLoss throughMiddle = 6 ∧ resetLoss s = 69 ∧
      resetRemainder throughMiddle = 6 ∧ resetRemainder s = 0 := by
    norm_num [s, throughMiddle, resetLoss, resetRemainder, Schedule.terminal, before, after,
      middleStart, middleEnd, energyDrop, energy_eq, witnessDrop, potential_eq]
  obtain ⟨firstLoss, totalLoss, firstRemainder, totalRemainder⟩ := values
  have inexact : ¬ ResetsExact s := by
    intro h
    have zero := (show ResetsExact throughMiddle from h.1).remainder_zero
    linarith
  exact ⟨first, last, firstMode, lastMode, before, after, middleStart, middleEnd,
    admitted, firstLoss, totalLoss, firstRemainder, totalRemainder, inexact,
    (endpoint_iff s).mpr totalRemainder⟩

end
end Max.ContactHeatReset.Controls

/-- info: 'Max.ContactHeatReset.Controls.modes_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatReset.Controls.modes_connected

/-- info: 'Max.ContactHeatReset.Controls.passive_reset_increases_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatReset.Controls.passive_reset_increases_witness

/-- info: 'Max.ContactHeatReset.Controls.equal_witness_drop_distinct_losses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatReset.Controls.equal_witness_drop_distinct_losses

/-- info: 'Max.ContactHeatReset.Controls.reset_loss_below_witness_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatReset.Controls.reset_loss_below_witness_drop

/-- info: 'Max.ContactHeatReset.Controls.passive_switch_breaks_endpoint_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatReset.Controls.passive_switch_breaks_endpoint_balance

/-- info: 'Max.ContactHeatReset.Controls.averaging_switch_preserves_endpoint_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatReset.Controls.averaging_switch_preserves_endpoint_balance

/-- info: 'Max.ContactHeatReset.Controls.opposite_reset_remainders_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatReset.Controls.opposite_reset_remainders_cancel
