import Navier.Release.AuditArithmetic
import Navier.Arithmetic.Addition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Exact grouped capacity and domain admission for the generated stored-word loop. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open reference.handoff

namespace Navier.SourceProofs.Handoff

set_option exponentiation.threshold 8192

def Positive (word : Std.U64) : Prop := Word.Admitted word ∧ 0 < Word.magnitude word

def groupSum (owners : Slice Std.Usize) (capacities : Slice Std.U64)
    (group count : Nat) : Nat :=
  ∑ cell ∈ Finset.range count,
    if owners.val[cell]!.val = group then Word.magnitude capacities.val[cell]! else 0

def GroupPositive (owners : Slice Std.Usize) (capacities : Slice Std.U64)
    (group count : Nat) : Prop :=
  ∀ cell, cell < count → owners.val[cell]!.val = group → Positive capacities.val[cell]!

theorem groupSum_zero (owners : Slice Std.Usize) (capacities : Slice Std.U64) (group : Nat) :
    groupSum owners capacities group 0 = 0 := by simp [groupSum]

theorem groupSum_succ (owners : Slice Std.Usize) (capacities : Slice Std.U64)
    (group count : Nat) :
    groupSum owners capacities group (count + 1) = groupSum owners capacities group count +
      if owners.val[count]!.val = group then Word.magnitude capacities.val[count]! else 0 :=
  Finset.sum_range_succ _ _

theorem groupSum_bound (owners : Slice Std.Usize) (capacities : Slice Std.U64)
    (group count : Nat) (valid : GroupPositive owners capacities group count) :
    groupSum owners capacities group count ≤ count * 2 ^ 2098 := by
  calc
    _ ≤ ∑ _cell ∈ Finset.range count, 2 ^ 2098 := by
      apply Finset.sum_le_sum
      intro cell inside
      split_ifs with owned
      · exact (Word.magnitude_bound _ (valid cell (Finset.mem_range.mp inside) owned).1.1).le
      · exact Nat.zero_le _
    _ = _ := by simp

theorem next_capacity_fits (total : reference.Register 33#usize) (word : Std.U64)
    (count : Nat) (bound : denote total ≤ count * 2 ^ 2098) (inside : count < 4096)
    (valid : Word.Admitted word) : denote total + Word.magnitude word < radix ^ 33 := by
  have current := Word.magnitude_bound word valid.1
  calc
    _ ≤ (count + 1) * 2 ^ 2098 := by nlinarith
    _ ≤ 4096 * 2 ^ 2098 := Nat.mul_le_mul_right _ (by omega)
    _ = 2 ^ 2110 := by rw [show (4096 : Nat) = 2 ^ 12 from rfl, ← pow_add]
    _ < radix ^ 33 := by
      change 2 ^ 2110 < (2 ^ 64) ^ 33
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by decide)

theorem admit_spec (word : Std.U64) (component : Component) :
    admit word component ⦃ returned =>
      match returned with
      | .Ok decoded => binary64.Nonnegative.from_bits word = ok (.Ok decoded)
      | .Err _ => ¬Word.Admitted word ⦄ := by
  obtain ⟨result, called, classified⟩ := spec_imp_exists (Word.from_bits_spec word)
  rw [← ReleaseAudit.decoder_shared] at called
  simp only [admit, called, bind_tc_ok]
  cases result with
  | Ok decoded => simp only [spec_ok]
  | Err error =>
    cases error with
    | Nonfinite => simp [spec_ok, Word.Admitted, classified]
    | Negative =>
      simp only [spec_ok, Word.Admitted]
      tauto

def CapacityResult (owners : Slice Std.Usize) (capacities : Slice Std.U64) (group : Nat)
    (returned : core.result.Result (reference.Register 33#usize) AdmissionError) : Prop :=
  match returned with
  | .Ok total => GroupPositive owners capacities group capacities.val.length ∧
      denote total = groupSum owners capacities group capacities.val.length
  | .Err _ => ¬GroupPositive owners capacities group capacities.val.length

theorem capacity_spec (owners : Slice Std.Usize) (capacities : Slice Std.U64) (group : Std.Usize)
    (shape : owners.val.length = capacities.val.length) (bounded : capacities.val.length ≤ 4096) :
    capacity owners capacities group ⦃ returned => CapacityResult owners capacities group.val returned ⦄ := by
  unfold capacity capacity_loop
  dsimp only
  apply loop.spec_decr_nat
    (measure := fun state : reference.Register 33#usize × Std.Usize => capacities.val.length - state.2.val)
    (inv := fun state : reference.Register 33#usize × Std.Usize => state.2.val ≤ capacities.val.length ∧
      GroupPositive owners capacities group.val state.2.val ∧
      denote state.1 = groupSum owners capacities group.val state.2.val)
    (post := CapacityResult owners capacities group.val)
    (body := fun state : reference.Register 33#usize × Std.Usize =>
      capacity_loop.body owners capacities group state.1 state.2)
    (x := (reference.Register.ZERO 33#usize, 0#usize))
  · rintro ⟨total, cell⟩ ⟨count, prior, exact_total⟩
    dsimp only
    dsimp only at count prior exact_total
    by_cases inside : cell.val < capacities.val.length
    · have condition : cell < Slice.len capacities := by simpa using inside
      obtain ⟨owner, read_owner, owner_at⟩ := spec_imp_exists
        (Slice.index_usize_spec owners cell (by simpa only [shape] using inside))
      have owner_digit : owners.val[cell.val]! = owner := by
        simpa [getElem!_pos owners.val cell.val (by omega)] using owner_at.symm
      obtain ⟨next, advance, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := cell) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = cell.val + 1 := by scalar_tac
      by_cases owned : owner = group
      · obtain ⟨word, read_word, word_at⟩ := spec_imp_exists
          (Slice.index_usize_spec capacities cell (by simpa using inside))
        have digit : capacities.val[cell.val]! = word := by
          simpa [getElem!_pos capacities.val cell.val inside] using word_at.symm
        have owned_value : owners.val[cell.val]!.val = group.val := by rw [owner_digit, owned]
        obtain ⟨returned, admitted, classification⟩ := spec_imp_exists
          (admit_spec word (.Capacity cell))
        cases returned with
        | Err error =>
          have body_eq : capacity_loop.body owners capacities group total cell = ok (.done (.Err error)) := by
            simp! [capacity_loop.body, condition, read_owner, owned, read_word, admitted,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
          rw [body_eq]
          simp only [spec_ok, CapacityResult]
          intro valid
          exact classification (digit ▸ (valid cell.val inside owned_value).1)
        | Ok decoded =>
          have decoded_word := ReleaseAudit.decoded_return word decoded classification
          by_cases zero : decoded.significand = 0#u64
          · have body_eq : capacity_loop.body owners capacities group total cell =
                ok (.done (.Err (.ZeroCapacity cell))) := by
              simp! [capacity_loop.body, condition, read_owner, owned, read_word, admitted,
                core.result.Result.Insts.CoreOpsTry.branch, binary64.Nonnegative.parts, zero]
            rw [body_eq]
            simp only [spec_ok, CapacityResult]
            have empty : Word.magnitude word = 0 := by
              simpa [zero] using decoded_word.2.1.symm
            intro valid
            have positive := (valid cell.val inside owned_value).2
            rw [digit, empty] at positive
            omega
          · have positive : Positive word := by
              refine ⟨decoded_word.1, ?_⟩
              rw [← decoded_word.2.1]
              have nonzero : 0 < decoded.significand.val := by scalar_tac
              exact Nat.mul_pos nonzero (Nat.two_pow_pos _)
            obtain ⟨placed, placement, exact_word⟩ := spec_imp_exists
              (ReleaseAudit.register_spec word decoded classification)
            have fits : denote total + denote placed < radix ^ 33 := by
              rw [exact_word]
              apply next_capacity_fits total word cell.val
              · rw [exact_total]
                exact groupSum_bound owners capacities group.val cell.val prior
              · omega
              · exact positive.1
            obtain ⟨updated, added, sum_value⟩ := overflowing_add_exact total placed fits
            have body_eq : capacity_loop.body owners capacities group total cell = ok (.cont (updated, next)) := by
              simp! [capacity_loop.body, condition, read_owner, owned, read_word, admitted,
                core.result.Result.Insts.CoreOpsTry.branch, binary64.Nonnegative.parts, zero,
                placement, added, advance]
            rw [body_eq]
            simp only [spec_ok]
            refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
            · intro i visited same
              by_cases before : i < cell.val
              · exact prior i before same
              · have last : i = cell.val := by omega
                simpa only [last, digit] using positive
            · rw [sum_value, exact_total, exact_word, next_count, groupSum_succ,
                if_pos owned_value, digit]
      · have not_owned : owners.val[cell.val]!.val ≠ group.val := by
          rw [owner_digit]
          intro same
          exact owned (by scalar_tac)
        have body_eq : capacity_loop.body owners capacities group total cell = ok (.cont (total, next)) := by
          simp [capacity_loop.body, condition, read_owner, owned, advance]
        rw [body_eq]
        simp only [spec_ok]
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · intro i visited same
          have before : i < cell.val := by
            by_contra later
            have last : i = cell.val := by omega
            exact not_owned (last ▸ same)
          exact prior i before same
        · rw [next_count, groupSum_succ, if_neg not_owned, Nat.add_zero]
          exact exact_total
    · have condition : ¬cell < Slice.len capacities := by simpa using inside
      have last : cell.val = capacities.val.length := by omega
      simp only [capacity_loop.body, if_neg condition, spec_ok, CapacityResult]
      simpa only [last] using And.intro prior exact_total
  · simp [GroupPositive, groupSum, denote, reference.Register.ZERO, value_succ, value_zero]

end Navier.SourceProofs.Handoff

/-- info: 'Navier.SourceProofs.Handoff.groupSum_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.groupSum_zero

/-- info: 'Navier.SourceProofs.Handoff.groupSum_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.groupSum_succ

/-- info: 'Navier.SourceProofs.Handoff.groupSum_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.groupSum_bound

/-- info: 'Navier.SourceProofs.Handoff.next_capacity_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.next_capacity_fits

/-- info: 'Navier.SourceProofs.Handoff.admit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.admit_spec

/-- info: 'Navier.SourceProofs.Handoff.capacity_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.capacity_spec
