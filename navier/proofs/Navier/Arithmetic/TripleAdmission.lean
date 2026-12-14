import Navier.Arithmetic.TripleCapacity

/-! Ordered word validation and bounded admission for exact triple rows. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.Signed
open reference.triple

namespace Navier.SourceProofs.Arithmetic.TripleAdmission

set_option exponentiation.threshold 8192

def rawFactor (term : Term) (index : Fin 3) : Std.U64 :=
  term.factors.val[index.val]'(by simp)

def decodedFactor (term : Decoded) (index : Fin 3) : binary64.Finite :=
  term.factors.val[index.val]'(by simp)

def DecodedTerm (raw : Term) (decoded : Decoded) : Prop :=
  FiniteDecoded (rawFactor raw 0) (decodedFactor decoded 0) ∧
  FiniteDecoded (rawFactor raw 1) (decodedFactor decoded 1) ∧
  FiniteDecoded (rawFactor raw 2) (decodedFactor decoded 2) ∧
  decoded.subtract = raw.subtract

def RawFinite (raw : Term) : Prop :=
  Word.exponent (rawFactor raw 0) < 2047 ∧
  Word.exponent (rawFactor raw 1) < 2047 ∧
  Word.exponent (rawFactor raw 2) < 2047

def DecodeRefusal (raw : Term) (index : Std.Usize) (error : reference.triple.Error) : Prop :=
  (Word.exponent (rawFactor raw 0) = 2047 ∧ error = .Nonfinite index 0#usize) ∨
  (Word.exponent (rawFactor raw 0) < 2047 ∧
    Word.exponent (rawFactor raw 1) = 2047 ∧ error = .Nonfinite index 1#usize) ∨
  (Word.exponent (rawFactor raw 0) < 2047 ∧
    Word.exponent (rawFactor raw 1) < 2047 ∧
    Word.exponent (rawFactor raw 2) = 2047 ∧ error = .Nonfinite index 2#usize)

theorem raw_index (raw : Term) (index : Std.Usize) (inside : index.val < 3) :
    Array.index_usize raw.factors index = ok (rawFactor raw ⟨index.val, inside⟩) := by
  obtain ⟨read, called, value⟩ := spec_imp_exists
    (Array.index_usize_spec raw.factors index (by scalar_tac))
  have same : read = rawFactor raw ⟨index.val, inside⟩ := value
  simpa only [same] using called

theorem finite_spec (word : Std.U64) (term factor : Std.Usize) :
    finite word term factor ⦃ returned => match returned with
      | .Ok decoded => FiniteDecoded word decoded
      | .Err error => Word.exponent word = 2047 ∧ error = .Nonfinite term factor ⦄ := by
  obtain ⟨result, called, specification⟩ := spec_imp_exists (finite_from_bits_spec word)
  cases result <;> simp only [finite, called, bind_tc_ok, spec_ok]
  · exact ⟨specification, trivial⟩
  · exact specification

theorem decoded_finite (word : Std.U64) (decoded : binary64.Finite)
    (valid : FiniteDecoded word decoded) : Word.exponent word < 2047 := by
  simpa only [unsigned_exponent] using valid.1.1.1

theorem decode_spec (raw : Term) (index : Std.Usize) :
    decode raw index ⦃ returned => match returned with
      | .Ok decoded => DecodedTerm raw decoded
      | .Err error => DecodeRefusal raw index error ⦄ := by
  have read0 : Array.index_usize raw.factors 0#usize = ok (rawFactor raw 0) :=
    raw_index raw 0#usize (by decide)
  have read1 : Array.index_usize raw.factors 1#usize = ok (rawFactor raw 1) :=
    raw_index raw 1#usize (by decide)
  have read2 : Array.index_usize raw.factors 2#usize = ok (rawFactor raw 2) :=
    raw_index raw 2#usize (by decide)
  obtain ⟨first, called0, valid0⟩ := spec_imp_exists (finite_spec (rawFactor raw 0) index 0#usize)
  unfold decode
  rw [read0, bind_tc_ok, called0, bind_tc_ok]
  cases first with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, spec_ok]
    exact Or.inl valid0
  | Ok first =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    obtain ⟨second, called1, valid1⟩ := spec_imp_exists (finite_spec (rawFactor raw 1) index 1#usize)
    rw [read1, bind_tc_ok, called1, bind_tc_ok]
    cases second with
    | Err error =>
      simp only [bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, spec_ok]
      exact Or.inr (Or.inl ⟨decoded_finite _ _ valid0, valid1⟩)
    | Ok second =>
      simp only [bind_tc_ok]
      obtain ⟨third, called2, valid2⟩ := spec_imp_exists (finite_spec (rawFactor raw 2) index 2#usize)
      rw [read2, bind_tc_ok, called2, bind_tc_ok]
      cases third with
      | Err error =>
        simp only [bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok]
        exact Or.inr (Or.inr ⟨decoded_finite _ _ valid0, decoded_finite _ _ valid1, valid2⟩)
      | Ok third =>
        simp only [bind_tc_ok, spec_ok]
        simpa [DecodedTerm, decodedFactor, Array.make] using
          And.intro valid0 (And.intro valid1 (And.intro valid2 (rfl : raw.subtract = raw.subtract)))

def rawAt (terms : Slice Term) (cell : Fin terms.val.length) : Term := terms.val[cell.val]

def storageCell {terms : Slice Term} (bounded : terms.val.length ≤ 17)
    (cell : Fin terms.val.length) : Fin 17 := ⟨cell.val, cell.isLt.trans_le bounded⟩

def decodedAt (terms : Array Decoded 17#usize) (cell : Fin 17) : Decoded :=
  terms.val[cell.val]'(by simp)

def RawPrefix (terms : Slice Term) (count : Nat) : Prop :=
  ∀ cell : Fin terms.val.length, cell.val < count → RawFinite (rawAt terms cell)

def DecodedPrefix (terms : Slice Term) (bounded : terms.val.length ≤ 17)
    (decoded : Array Decoded 17#usize) (count : Nat) : Prop :=
  ∀ cell : Fin terms.val.length, cell.val < count →
    DecodedTerm (rawAt terms cell) (decodedAt decoded (storageCell bounded cell))

def InputAdmitted (terms : Slice Term) : Prop :=
  terms.val.length ≤ 17 ∧ RawPrefix terms terms.val.length

def DecodedInput (terms : Slice Term) (decoded : Admitted) : Prop :=
  ∃ bounded : terms.val.length ≤ 17, decoded.count = Slice.len terms ∧
    DecodedPrefix terms bounded decoded.terms terms.val.length

def RowRefusal (terms : Slice Term) (error : reference.triple.Error) : Prop :=
  ∃ index : Std.Usize, ∃ inside : index.val < terms.val.length,
    RawPrefix terms index.val ∧
      DecodeRefusal (rawAt terms ⟨index.val, inside⟩) index error

theorem decoded_term_finite (raw : Term) (decoded : Decoded) (valid : DecodedTerm raw decoded) :
    RawFinite raw :=
  ⟨decoded_finite _ _ valid.1, decoded_finite _ _ valid.2.1, decoded_finite _ _ valid.2.2.1⟩

theorem decoded_prefix_finite (terms : Slice Term) (bounded : terms.val.length ≤ 17)
    (decoded : Array Decoded 17#usize) (count : Nat)
    (valid : DecodedPrefix terms bounded decoded count) : RawPrefix terms count := by
  intro cell inside
  exact decoded_term_finite _ _ (valid cell inside)

theorem decoded_prefix_set (terms : Slice Term) (bounded : terms.val.length ≤ 17)
    (decoded : Array Decoded 17#usize) (index : Std.Usize)
    (inside : index.val < terms.val.length) (next : Decoded)
    (prior : DecodedPrefix terms bounded decoded index.val)
    (valid : DecodedTerm (rawAt terms ⟨index.val, inside⟩) next) :
    DecodedPrefix terms bounded (decoded.set index next) (index.val + 1) := by
  intro cell before_next
  unfold decodedAt
  have stored : cell.val < 17 := cell.isLt.trans_le bounded
  by_cases before : cell.val < index.val
  · have same := Array.getElem_Nat_set_ne decoded index cell.val next (by simpa using stored) (by omega)
    change (decoded.set index next).val[cell.val]'(by simpa using stored) =
      decoded.val[cell.val]'(by simpa using stored) at same
    exact (congrArg (DecodedTerm (rawAt terms cell)) same).mpr (prior cell before)
  · have at_index : index.val = cell.val := by omega
    have same := Array.getElem_Nat_set_eq decoded index cell.val next (by simpa using stored) at_index
    change (decoded.set index next).val[cell.val]'(by simpa using stored) = next at same
    have at_raw : (⟨index.val, inside⟩ : Fin terms.val.length) = cell := Fin.ext at_index
    exact (congrArg (DecodedTerm (rawAt terms cell)) same).mpr (by simpa only [at_raw] using valid)

theorem admit_loop_spec (terms : Slice Term) (bounded : terms.val.length ≤ 17)
    (initial : Array Decoded 17#usize) :
    admit_loop terms (Slice.len terms) initial 0#usize ⦃ returned => match returned with
      | .Ok decoded => DecodedInput terms decoded
      | .Err error => RowRefusal terms error ⦄ := by
  unfold admit_loop
  apply loop.spec_decr_nat
    (measure := fun (_, index) => terms.val.length - index.val)
    (inv := fun (decoded, index) => index.val ≤ terms.val.length ∧
      DecodedPrefix terms bounded decoded index.val)
    (post := fun returned => match returned with
      | .Ok decoded => DecodedInput terms decoded
      | .Err error => RowRefusal terms error)
    (body := fun (decoded, index) => admit_loop.body terms (Slice.len terms) decoded index)
    (x := (initial, 0#usize))
  · rintro ⟨decoded, index⟩ ⟨count, prior⟩
    dsimp only
    by_cases inside : index.val < terms.val.length
    · have active : index < Slice.len terms := inside
      have stored : index.val < 17 := inside.trans_le bounded
      obtain ⟨raw, read, at_raw⟩ := spec_imp_exists
        (Slice.index_usize_spec terms index (by simpa only [Slice.length] using inside))
      obtain ⟨result, called, checked⟩ := spec_imp_exists (decode_spec raw index)
      have same_raw : raw = rawAt terms ⟨index.val, inside⟩ := at_raw
      rw [same_raw] at checked
      cases result with
      | Err error =>
        simp only [admit_loop.body, if_pos active, read, bind_tc_ok, called,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok]
        exact ⟨index, inside, decoded_prefix_finite terms bounded decoded _ prior, checked⟩
      | Ok next =>
        obtain ⟨updated, updated_call, updated_eq⟩ := spec_imp_exists
          (Array.update_spec decoded index next (by scalar_tac))
        subst updated
        obtain ⟨advanced, advanced_call, advanced_eq⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have advanced_count : advanced.val = index.val + 1 := by scalar_tac
        simp only [admit_loop.body, if_pos active, read, bind_tc_ok, called,
          core.result.Result.Insts.CoreOpsTry.branch, updated_call, advanced_call, spec_ok]
        refine ⟨⟨by scalar_tac, ?_⟩, by scalar_tac⟩
        rw [advanced_count]
        exact decoded_prefix_set terms bounded decoded index inside next prior checked
    · have inactive : ¬index < Slice.len terms := inside
      have final_count : index.val = terms.val.length := by omega
      simp only [admit_loop.body, if_neg inactive, spec_ok]
      exact ⟨bounded, rfl, by simpa only [final_count] using prior⟩
  · exact ⟨by simp, fun cell inside => False.elim (by scalar_tac)⟩

theorem refusal_not_admitted (terms : Slice Term) (error : reference.triple.Error)
    (refused : RowRefusal terms error) : ¬InputAdmitted terms := by
  rintro ⟨_, all_finite⟩
  obtain ⟨index, inside, _, refused⟩ := refused
  have valid := all_finite ⟨index.val, inside⟩ inside
  rcases refused with ⟨failed, _⟩ | ⟨_, failed, _⟩ | ⟨_, _, failed, _⟩ <;>
    obtain ⟨first, second, third⟩ := valid <;> omega

theorem decoded_input_admitted (terms : Slice Term) (decoded : Admitted)
    (valid : DecodedInput terms decoded) : InputAdmitted terms := by
  obtain ⟨bounded, _, fields⟩ := valid
  exact ⟨bounded, decoded_prefix_finite terms bounded decoded.terms _ fields⟩

theorem admit_spec (terms : Slice Term) :
    admit terms ⦃ returned => match returned with
      | .Ok decoded => DecodedInput terms decoded
      | .Err _ => ¬InputAdmitted terms ⦄ := by
  unfold admit
  by_cases large : Slice.len terms > 17#usize
  · simp only [if_pos large, spec_ok]
    intro valid
    have := valid.1
    scalar_tac
  · rw [if_neg large]
    have bounded : terms.val.length ≤ 17 := by scalar_tac
    obtain ⟨result, called, checked⟩ := spec_imp_exists
      (admit_loop_spec terms bounded (Array.repeat 17#usize Decoded.ZERO))
    rw [called]
    cases result <;> simp only [spec_ok]
    · exact checked
    · exact refusal_not_admitted terms _ checked

/-- Every admitted input has an actual successful source return. -/
theorem admit_admitted (terms : Slice Term) (valid : InputAdmitted terms) :
    ∃ decoded : Admitted, admit terms = ok (.Ok decoded) ∧ DecodedInput terms decoded := by
  obtain ⟨result, called, checked⟩ := spec_imp_exists (admit_spec terms)
  cases result with
  | Ok decoded => exact ⟨decoded, called, checked⟩
  | Err _ => exact False.elim (checked valid)

theorem admit_success_inv (terms : Slice Term) (decoded : Admitted)
    (called : admit terms = ok (.Ok decoded)) : DecodedInput terms decoded := by
  simpa only [called, spec_ok] using admit_spec terms

theorem admit_succeeds_iff (terms : Slice Term) :
    (∃ decoded : Admitted, admit terms = ok (.Ok decoded)) ↔ InputAdmitted terms := by
  constructor
  · rintro ⟨decoded, called⟩
    exact decoded_input_admitted terms decoded (admit_success_inv terms decoded called)
  · intro valid
    obtain ⟨decoded, called, _⟩ := admit_admitted terms valid
    exact ⟨decoded, called⟩

/-- Successful admission retains the exact source count. -/
theorem decoded_input_count (terms : Slice Term) (decoded : Admitted)
    (valid : DecodedInput terms decoded) : decoded.count.val = terms.val.length := by
  obtain ⟨_, same, _⟩ := valid
  rw [same]
  rfl

theorem decoded_input_count_bound (terms : Slice Term) (decoded : Admitted)
    (valid : DecodedInput terms decoded) : decoded.count.val ≤ 17 := by
  have count := decoded_input_count terms decoded valid
  obtain ⟨bounded, _, _⟩ := valid
  exact count ▸ bounded

/-- The source-validated count supplies the numerical premise for row capacity.
This bound is independent of the later accumulation-loop correctness proof. -/
theorem decoded_input_capacity (terms : Slice Term) (decoded : Admitted)
    (valid : DecodedInput terms decoded) :
    decoded.count.val * 2 ^ 6294 < 2 ^ 6299 ∧ decoded.count.val * 2 ^ 6294 < radix ^ 99 :=
  TripleCapacity.row_capacity decoded.count.val (decoded_input_count_bound terms decoded valid)

/-- Count refusal is the first source branch, before any factor validation. -/
theorem admit_too_many (terms : Slice Term) (large : 17 < terms.val.length) :
    admit terms = ok (.Err (.TermCount (Slice.len terms))) := by
  have active : Slice.len terms > 17#usize := by scalar_tac
  simp only [admit, if_pos active]

/-- Actual refusals preserve the count check or the first invalid term/factor. -/
theorem admit_refusal_spec (terms : Slice Term) :
    admit terms ⦃ returned => match returned with
      | .Ok decoded => DecodedInput terms decoded
      | .Err error => (17 < terms.val.length ∧ error = .TermCount (Slice.len terms)) ∨
          (terms.val.length ≤ 17 ∧ RowRefusal terms error) ⦄ := by
  unfold admit
  by_cases large : Slice.len terms > 17#usize
  · simp only [if_pos large, spec_ok]
    exact Or.inl ⟨by scalar_tac, trivial⟩
  · rw [if_neg large]
    have bounded : terms.val.length ≤ 17 := by scalar_tac
    obtain ⟨result, called, checked⟩ := spec_imp_exists
      (admit_loop_spec terms bounded (Array.repeat 17#usize Decoded.ZERO))
    rw [called]
    cases result <;> simp only [spec_ok]
    · exact checked
    · exact Or.inr ⟨bounded, checked⟩

theorem row_refusal_capacity_excluded (terms : Slice Term) : ¬RowRefusal terms .Capacity := by
  rintro ⟨_, _, _, refused⟩
  rcases refused with ⟨_, impossible⟩ | ⟨_, _, impossible⟩ | ⟨_, _, _, impossible⟩ <;>
    cases impossible

/-- Admission cannot report an arithmetic capacity failure. -/
theorem admit_capacity_excluded (terms : Slice Term) : admit terms ≠ ok (.Err .Capacity) := by
  intro called
  have checked := admit_refusal_spec terms
  simp only [called, spec_ok] at checked
  rcases checked with ⟨_, impossible⟩ | ⟨_, refused⟩
  · cases impossible
  · exact row_refusal_capacity_excluded terms refused

/-- A nonfinite first factor preempts the remaining factors. -/
theorem decode_first_nonfinite (raw : Term) (index : Std.Usize)
    (failed : Word.exponent (rawFactor raw 0) = 2047) :
    decode raw index = ok (.Err (.Nonfinite index 0#usize)) := by
  obtain ⟨result, called, checked⟩ := spec_imp_exists (decode_spec raw index)
  cases result with
  | Ok decoded =>
    have finite := (decoded_term_finite raw decoded checked).1
    omega
  | Err error =>
    have same : error = .Nonfinite index 0#usize := by
      rcases checked with first | second | third
      · exact first.2
      · have := second.1; omega
      · have := third.1; omega
    simpa only [same] using called

theorem decode_second_nonfinite (raw : Term) (index : Std.Usize)
    (first_finite : Word.exponent (rawFactor raw 0) < 2047)
    (failed : Word.exponent (rawFactor raw 1) = 2047) :
    decode raw index = ok (.Err (.Nonfinite index 1#usize)) := by
  obtain ⟨result, called, checked⟩ := spec_imp_exists (decode_spec raw index)
  cases result with
  | Ok decoded =>
    have finite := (decoded_term_finite raw decoded checked).2.1
    omega
  | Err error =>
    have same : error = .Nonfinite index 1#usize := by
      rcases checked with first | second | third
      · have := first.1; omega
      · exact second.2.2
      · have := third.2.1; omega
    simpa only [same] using called

theorem decode_third_nonfinite (raw : Term) (index : Std.Usize)
    (first_finite : Word.exponent (rawFactor raw 0) < 2047)
    (second_finite : Word.exponent (rawFactor raw 1) < 2047)
    (failed : Word.exponent (rawFactor raw 2) = 2047) :
    decode raw index = ok (.Err (.Nonfinite index 2#usize)) := by
  obtain ⟨result, called, checked⟩ := spec_imp_exists (decode_spec raw index)
  cases result with
  | Ok decoded =>
    have finite := (decoded_term_finite raw decoded checked).2.2
    omega
  | Err error =>
    have same : error = .Nonfinite index 2#usize := by
      rcases checked with first | second | third
      · have := first.1; omega
      · have := second.2.1; omega
      · exact third.2.2.2
    simpa only [same] using called

theorem empty_admit_success (terms : Slice Term) (empty : terms.val.length = 0) :
    ∃ decoded : Admitted, admit terms = ok (.Ok decoded) ∧ DecodedInput terms decoded ∧
      decoded.count.val = 0 := by
  have valid : InputAdmitted terms := by
    refine ⟨by omega, ?_⟩
    intro cell _
    have := cell.isLt
    omega
  obtain ⟨decoded, called, checked⟩ := admit_admitted terms valid
  exact ⟨decoded, called, checked, (decoded_input_count terms decoded checked).trans empty⟩

/-- The closed seventeen-term limit is admitted when every factor is finite. -/
theorem seventeen_admit_success (terms : Slice Term) (count : terms.val.length = 17)
    (finite : RawPrefix terms 17) :
    ∃ decoded : Admitted, admit terms = ok (.Ok decoded) ∧ DecodedInput terms decoded ∧
      decoded.count.val = 17 := by
  have valid : InputAdmitted terms := ⟨by omega, by simpa only [count] using finite⟩
  obtain ⟨decoded, called, checked⟩ := admit_admitted terms valid
  exact ⟨decoded, called, checked, (decoded_input_count terms decoded checked).trans count⟩

theorem eighteen_refused_before_decoding (terms : Slice Term) (count : terms.val.length = 18) :
    admit terms = ok (.Err (.TermCount 18#usize)) := by
  have refused := admit_too_many terms (by omega)
  have actual_count : Slice.len terms = 18#usize := by scalar_tac
  simpa only [actual_count] using refused

end Navier.SourceProofs.Arithmetic.TripleAdmission

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.rawFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.rawFactor

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.decodedFactor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.decodedFactor

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.DecodedTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.DecodedTerm

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.RawFinite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.RawFinite

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.DecodeRefusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.DecodeRefusal

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.raw_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.raw_index

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.finite_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.finite_spec

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.decoded_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.decoded_finite

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.decode_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.decode_spec

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.rawAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.rawAt

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.storageCell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.storageCell

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.decodedAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.decodedAt

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.RawPrefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.RawPrefix

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.DecodedPrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.DecodedPrefix

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.InputAdmitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.InputAdmitted

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.DecodedInput' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.DecodedInput

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.RowRefusal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.RowRefusal

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.decoded_term_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.decoded_term_finite

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.decoded_prefix_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.decoded_prefix_finite

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.decoded_prefix_set' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.decoded_prefix_set

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.admit_loop_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.admit_loop_spec

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.refusal_not_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.refusal_not_admitted

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.decoded_input_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.decoded_input_admitted

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.admit_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.admit_spec

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.admit_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.admit_admitted

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.admit_success_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.admit_success_inv

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.admit_succeeds_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.admit_succeeds_iff

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.decoded_input_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.decoded_input_count

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.decoded_input_count_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.decoded_input_count_bound

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.decoded_input_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.decoded_input_capacity

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.admit_too_many' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.admit_too_many

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.admit_refusal_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.admit_refusal_spec

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.row_refusal_capacity_excluded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.row_refusal_capacity_excluded

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.admit_capacity_excluded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.admit_capacity_excluded

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.decode_first_nonfinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.decode_first_nonfinite

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.decode_second_nonfinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.decode_second_nonfinite

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.decode_third_nonfinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.decode_third_nonfinite

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.empty_admit_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.empty_admit_success

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.seventeen_admit_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.seventeen_admit_success

/--
info: 'Navier.SourceProofs.Arithmetic.TripleAdmission.eighteen_refused_before_decoding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Arithmetic.TripleAdmission.eighteen_refused_before_decoding
