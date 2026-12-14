import Navier.Verification.ShellHandoff
import Navier.Handoff.Reconstruction

/-! Native uniform reconstruction supplies exact signed errors to the conservative ledger. -/

open Aeneas Aeneas.Std Result NavierArithmeticSource
open Navier.SourceProofs Navier.SourceProofs.Handoff Navier.SourceProofs.Handoff.Rounding
open Navier.SourceProofs.Arithmetic Navier.SourceProofs.Inventory
open Navier.Semantics.ShellHandoff Navier.Semantics.MovingRadial
open reference.handoff reference.handoff.rounding
open Finset

namespace Navier.Verification.ShellHandoff

noncomputable section

def signedRoundoff : Roundoff → ℤ
  | .Exact => 0
  | .Increase value => denote value
  | .Decrease value => -(denote value : ℤ)

def encoded (cell : RoundedCell) : ℝ := (Word.magnitude cell.word : ℝ) / 2 ^ 1074

def encodingError (cell : RoundedCell) : ℝ :=
  (signedRoundoff cell.roundoff : ℝ) / ((denote cell.denominator : ℝ) * 2 ^ 1074)

def Produced (words : Words) (cell : Fin words.capacities.val.length) (result : RoundedCell) : Prop :=
  ∃ accepted : Liftable, ∃ group : UniformGroup, ∃ index : Std.Usize,
    admit_lift words = ok (.Ok accepted) ∧
      Liftable.uniform_group accepted group.group = ok (.Ok group) ∧ index.val = cell.val ∧
      UniformGroup.round_cell group index = ok (.Ok result)

theorem receipt_integer (n d : Nat) (word : Std.U64) (receipt : Roundoff)
    (valid : Receipt n d word receipt) :
    signedRoundoff receipt = (d : ℤ) * (Word.magnitude word : ℤ) - (n : ℤ) := by
  cases receipt with
  | Exact =>
    have arithmetic : (d : ℤ) * (Word.magnitude word : ℤ) = (n : ℤ) := by exact_mod_cast valid
    simp only [signedRoundoff, arithmetic, sub_self]
  | Increase value =>
    have arithmetic : (d : ℤ) * (Word.magnitude word : ℤ) = (n : ℤ) + (denote value : ℤ) := by
      exact_mod_cast valid.2
    simp only [signedRoundoff]
    omega
  | Decrease value =>
    have arithmetic : (d : ℤ) * (Word.magnitude word : ℤ) + (denote value : ℤ) = (n : ℤ) := by
      exact_mod_cast valid.2
    simp only [signedRoundoff]
    omega

theorem receipt_real (n d : Nat) (word : Std.U64) (receipt : Roundoff) (scale : ℝ)
    (positive : 0 < d) (scale_positive : 0 < scale) (valid : Receipt n d word receipt) :
    (Word.magnitude word : ℝ) / scale - (n : ℝ) / ((d : ℝ) * scale) =
      (signedRoundoff receipt : ℝ) / ((d : ℝ) * scale) := by
  have signed : (signedRoundoff receipt : ℝ) = (d : ℝ) * (Word.magnitude word : ℝ) - (n : ℝ) := by
    exact_mod_cast receipt_integer n d word receipt valid
  have denominator_positive : (0 : ℝ) < d := by exact_mod_cast positive
  rw [signed]
  field_simp [ne_of_gt denominator_positive, ne_of_gt scale_positive]

theorem lift_units (words : Words) (valid : Admitted words) (cell : Fin words.capacities.val.length) :
    (plan words valid).lift (volume words) (amount words) cell =
      ((Word.magnitude words.amounts.val[words.owners.val[cell.val]!.val]! *
        Word.magnitude words.capacities.val[cell.val]! : Nat) : ℝ) /
        ((groupSum words.owners words.capacities words.owners.val[cell.val]!.val
          words.capacities.val.length : ℝ) * 2 ^ 1074) := by
  have group_bound := valid.1.owners cell.val cell.isLt
  have group_positive : (0 : ℝ) < groupSum words.owners words.capacities
      words.owners.val[cell.val]!.val words.capacities.val.length := by
    exact_mod_cast (valid.2 _ group_bound).2.2.1
  rw [Coarsening.lift, aggregate_volume]
  simp only [volume, amount, plan_owner, Nat.cast_mul]
  field_simp [ne_of_gt group_positive]

theorem produced_cell (words : Words) (valid : Admitted words) (cell : Fin words.capacities.val.length)
    (result : RoundedCell) (actual : Produced words cell result) :
    result.words = words ∧ encoded result ∈ Set.Icc (0 : ℝ) (volume words cell) ∧
      encoded result - (plan words valid).lift (volume words) (amount words) cell = encodingError result := by
  obtain ⟨accepted, group, index, admission, group_call, index_value, cell_call⟩ := actual
  obtain ⟨retained, _, prepared⟩ := accepted_group words accepted group.group group admission group_call
  obtain ⟨inside, owned, same_words, same_cell, same_group, same_denominator, rounding⟩ :=
    accepted_cell group index prepared result cell_call
  have denominator_value := prepared.2.2
  have positive : 0 < denote group.denominator := by
    rw [denominator_value]
    exact (prepared.1.2 group.group.val prepared.2.1).2.2.1
  rw [retained, index_value] at owned rounding
  rw [retained] at denominator_value
  have capacity_valid := (valid.2 _ (valid.1.owners cell.val cell.isLt)).2.1 cell.val cell.isLt rfl
  have capacity_finite := positive_finite _ capacity_valid.1 capacity_valid.2
  have bounded := magnitude_mono result.word words.capacities.val[cell.val]!
    rounding.2.1 capacity_finite rounding.1
  refine ⟨same_words.trans retained, ⟨by exact div_nonneg (Nat.cast_nonneg _) (by positivity), ?_⟩, ?_⟩
  · unfold encoded volume
    exact div_le_div_of_nonneg_right (by exact_mod_cast bounded) (by positivity)
  · have identity := receipt_real
      (Word.magnitude words.amounts.val[group.group.val]! * Word.magnitude words.capacities.val[cell.val]!)
      (denote group.denominator) result.word result.roundoff (2 ^ 1074) positive (by positivity) rounding.2.2.2
    rw [encoded, encodingError, same_denominator, lift_units, owned]
    simpa only [denominator_value] using identity

theorem produced_exists (words : Words) (accepted : Liftable)
    (admission : admit_lift words = ok (.Ok accepted)) (cell : Fin words.capacities.val.length) :
    ∃ result, Produced words cell result := by
  obtain ⟨retained, valid⟩ := accepted_words words accepted admission
  let index := Std.Usize.ofNat cell.val (by have := valid.1.fine_bounded; scalar_tac)
  have index_value : index.val = cell.val := rfl
  let owner := words.owners.val[cell.val]!
  have owner_bound : owner.val < words.amounts.val.length := valid.1.owners cell.val cell.isLt
  obtain ⟨returned, group_call, group_value⟩ := WP.spec_imp_exists
    (uniform_group_spec accepted owner (by simpa only [retained] using valid))
  cases returned with
  | Err error =>
    have outside := group_value.2
    rw [retained] at outside
    omega
  | Ok group =>
    obtain ⟨group_words, group_owner, prepared⟩ := group_value
    have group_retained := group_words.trans retained
    obtain ⟨returned, cell_call, cell_value⟩ := WP.spec_imp_exists (round_cell_spec group index prepared)
    cases returned with
    | Ok result =>
      exact ⟨result, accepted, group, index, admission, group_owner ▸ group_call, index_value, cell_call⟩
    | Err error =>
      rcases cell_value with ⟨_, outside⟩ | ⟨_, _, wrong_owner⟩
      · rw [group_retained, index_value] at outside
        exact False.elim (Nat.not_lt_of_ge outside cell.isLt)
      · rw [group_retained, index_value, group_owner] at wrong_owner
        exact False.elim (wrong_owner rfl)

theorem produced_ledger (words : Words) (valid : Admitted words) (stock escaped : ℝ)
    (cells : Fin words.capacities.val.length → RoundedCell)
    (actual : ∀ cell, Produced words cell (cells cell)) :
    (∑ p, account stock (fun cell => encoded (cells cell)) escaped p) -
        (∑ p, account stock (amount words) escaped p) = ∑ cell, encodingError (cells cell) := by
  have errors : (fun cell => encodingError (cells cell)) = fun cell =>
      encoded (cells cell) - (plan words valid).lift (volume words) (amount words) cell := by
    funext cell
    exact (produced_cell words valid cell (cells cell) (actual cell)).2.2.symm
  have total : (∑ cell, (plan words valid).lift (volume words) (amount words) cell) =
      ∑ group, amount words group := by
    rw [← Coarsening.aggregate_total (plan words valid),
      Coarsening.aggregate_lift (plan words valid) (volume words) (volume_positive words valid)]
  rw [errors, sum_sub_distrib, total, account_total, account_total]
  ring

theorem produced_advance (words : Words) (valid : Admitted words) (stock escaped : ℝ)
    (cells : Fin words.capacities.val.length → RoundedCell)
    (actual : ∀ cell, Produced words cell (cells cell))
    (transfer : Fin (words.capacities.val.length + 1) → ℝ) :
    (∑ p, advance (account stock (fun cell => encoded (cells cell)) escaped) transfer p) =
      (∑ p, account stock (amount words) escaped p) + ∑ cell, encodingError (cells cell) := by
  rw [advance_total]
  linarith [produced_ledger words valid stock escaped cells actual]

theorem produced_ledger_bound (words : Words) (valid : Admitted words) (stock escaped : ℝ)
    (cells : Fin words.capacities.val.length → RoundedCell)
    (actual : ∀ cell, Produced words cell (cells cell)) :
    |(∑ p, account stock (fun cell => encoded (cells cell)) escaped p) -
        (∑ p, account stock (amount words) escaped p)| ≤ ∑ cell, |encodingError (cells cell)| := by
  rw [produced_ledger words valid stock escaped cells actual]
  exact abs_sum_le_sum_abs _ _

theorem produced_between_advances (words : Words) (valid : Admitted words)
    (stock₀ escaped₀ stock₁ escaped₁ : ℝ) (initial : Fin words.amounts.val.length → ℝ)
    (cells : Fin words.capacities.val.length → RoundedCell)
    (actual : ∀ cell, Produced words cell (cells cell))
    (before : Fin (words.amounts.val.length + 1) → ℝ)
    (after : Fin (words.capacities.val.length + 1) → ℝ)
    (evolution : account stock₁ (amount words) escaped₁ = advance (account stock₀ initial escaped₀) before) :
    (∑ p, advance (account stock₁ (fun cell => encoded (cells cell)) escaped₁) after p) =
      (∑ p, account stock₀ initial escaped₀ p) + ∑ cell, encodingError (cells cell) := by
  rw [produced_advance words valid stock₁ escaped₁ cells actual after, evolution, advance_total]

end

end Navier.Verification.ShellHandoff

/-- info: 'Navier.Verification.ShellHandoff.receipt_integer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ShellHandoff.receipt_integer

/-- info: 'Navier.Verification.ShellHandoff.receipt_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ShellHandoff.receipt_real

/-- info: 'Navier.Verification.ShellHandoff.produced_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ShellHandoff.produced_cell

/-- info: 'Navier.Verification.ShellHandoff.produced_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ShellHandoff.produced_exists

/-- info: 'Navier.Verification.ShellHandoff.produced_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ShellHandoff.produced_ledger

/-- info: 'Navier.Verification.ShellHandoff.produced_advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ShellHandoff.produced_advance

/-- info: 'Navier.Verification.ShellHandoff.produced_ledger_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ShellHandoff.produced_ledger_bound

/-- info: 'Navier.Verification.ShellHandoff.produced_between_advances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ShellHandoff.produced_between_advances
