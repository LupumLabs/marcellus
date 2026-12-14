import Navier.Handoff.Admission
import Navier.Semantics.ShellHandoff
import Mathlib.Algebra.BigOperators.Field

/-! A successful stored-word admission supplies a bounded exact-real reconstruction. -/

open Aeneas Aeneas.Std NavierArithmeticSource
open Navier.SourceProofs.Handoff
open Navier.SourceProofs
open Navier.Semantics.ShellHandoff
open reference.handoff

namespace Navier.Verification.ShellHandoff

noncomputable section

def volume (words : Words) (cell : Fin words.capacities.val.length) : ℝ :=
  (Word.magnitude words.capacities.val[cell.val]! : ℝ) / 2 ^ 1074

def amount (words : Words) (group : Fin words.amounts.val.length) : ℝ :=
  (Word.magnitude words.amounts.val[group.val]! : ℝ) / 2 ^ 1074

def plan (words : Words) (valid : Admitted words) :
    Coarsening words.capacities.val.length words.amounts.val.length where
  owner cell := ⟨words.owners.val[cell.val]!.val, valid.1.owners cell.val cell.isLt⟩
  covered := by
    intro group
    by_contra missing
    have empty : groupSum words.owners words.capacities group.val words.capacities.val.length = 0 := by
      apply Finset.sum_eq_zero
      intro cell inside
      have not_owned : words.owners.val[cell]!.val ≠ group.val := by
        intro same
        apply missing
        exact ⟨⟨cell, Finset.mem_range.mp inside⟩, Fin.ext same⟩
      simp only [if_neg not_owned]
    have positive := (valid.2 group.val group.isLt).2.2.1
    omega

theorem plan_owner (words : Words) (valid : Admitted words) (cell : Fin words.capacities.val.length) :
    ((plan words valid).owner cell).val = words.owners.val[cell.val]!.val := rfl

theorem volume_positive (words : Words) (valid : Admitted words) (cell : Fin words.capacities.val.length) :
    0 < volume words cell := by
  have bounded := valid.1.owners cell.val cell.isLt
  have positive := ((valid.2 _ bounded).2.1 cell.val cell.isLt rfl).2
  unfold volume
  exact div_pos (by exact_mod_cast positive) (by positivity)

theorem aggregate_volume (words : Words) (valid : Admitted words) (group : Fin words.amounts.val.length) :
    (plan words valid).aggregate (volume words) group =
      (groupSum words.owners words.capacities group.val words.capacities.val.length : ℝ) / 2 ^ 1074 := by
  simp only [Coarsening.aggregate, plan, volume, Fin.ext_iff]
  calc
    _ = (∑ cell : Fin words.capacities.val.length,
        ((if words.owners.val[cell.val]!.val = group.val then
          Word.magnitude words.capacities.val[cell.val]! else 0 : Nat) : ℝ)) / 2 ^ 1074 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro cell _
      split_ifs <;> simp
    _ = _ := by
      rw [← Nat.cast_sum]
      have grouped := Fin.sum_univ_eq_sum_range
        (fun cell => if words.owners.val[cell]!.val = group.val then
          Word.magnitude words.capacities.val[cell]! else 0)
        words.capacities.val.length
      exact congrArg (fun total : Nat => (total : ℝ) / 2 ^ 1074) grouped

theorem amount_admitted (words : Words) (valid : Admitted words) (group : Fin words.amounts.val.length) :
    amount words group ∈ Set.Icc (0 : ℝ) ((plan words valid).aggregate (volume words) group) := by
  rw [aggregate_volume]
  unfold amount
  refine ⟨div_nonneg (Nat.cast_nonneg _) (by positivity), ?_⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (valid.2 group.val group.isLt).2.2.2

theorem admitted_realization (words : Words) (valid : Admitted words) :
    ∃ fineAmounts, (∀ cell, fineAmounts cell ∈ Set.Icc (0 : ℝ) (volume words cell)) ∧
      (plan words valid).aggregate fineAmounts = amount words := by
  exact ((plan words valid).realization_iff (volume words) (volume_positive words valid)
    (amount words)).2 (amount_admitted words valid)

/-- The native return supplies the owner partition and capacity premises, rather than assuming them. -/
theorem accepted_realization (words : Words) (accepted : Liftable)
    (actual : admit_lift words = Result.ok (.Ok accepted)) :
    accepted.words = words ∧
    ∃ grouping : Coarsening words.capacities.val.length words.amounts.val.length,
      (∀ cell, (grouping.owner cell).val = words.owners.val[cell.val]!.val) ∧
      (∀ cell, 0 < volume words cell) ∧
      ∃ fineAmounts, (∀ cell, fineAmounts cell ∈ Set.Icc (0 : ℝ) (volume words cell)) ∧
        grouping.aggregate fineAmounts = amount words := by
  obtain ⟨retained, valid⟩ := accepted_words words accepted actual
  exact ⟨retained, plan words valid, plan_owner words valid,
    volume_positive words valid, admitted_realization words valid⟩

end

end Navier.Verification.ShellHandoff

/-- info: 'Navier.Verification.ShellHandoff.plan_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ShellHandoff.plan_owner

/-- info: 'Navier.Verification.ShellHandoff.volume_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ShellHandoff.volume_positive

/-- info: 'Navier.Verification.ShellHandoff.aggregate_volume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ShellHandoff.aggregate_volume

/-- info: 'Navier.Verification.ShellHandoff.amount_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ShellHandoff.amount_admitted

/-- info: 'Navier.Verification.ShellHandoff.admitted_realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ShellHandoff.admitted_realization

/-- info: 'Navier.Verification.ShellHandoff.accepted_realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Verification.ShellHandoff.accepted_realization
