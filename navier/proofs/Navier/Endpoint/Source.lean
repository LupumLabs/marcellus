import Navier.Endpoint.Reference

namespace Navier.Endpoint

open Aeneas Aeneas.Std Result WP
open Navier.SourceProofs NavierSource.inventory

@[ext] theorem Field.ext {ring : Ring} {left right : Field ring}
    (same : left.input = right.input) : left = right := by
  cases left
  cases right
  cases same
  rfl

theorem Field.mass_words {ring : Ring} (field : Field ring) :
    field.mass = (((Adapter.words field.input).val.map Word.magnitude).sum : ℚ) / (2 : ℚ) ^ 1074 := by
  have represented : (Adapter.words field.input).val.map Word.magnitude =
      List.ofFn (fun i : Fin ring.cells => Word.magnitude (field.word i).val) := by
    apply List.ext_getElem
    · simp [Adapter.words, field.shape]
    · intro i left right
      have inside : i < field.input.val.length := by simpa [Adapter.words] using left
      simp [Adapter.words, Field.word, inside]
  rw [represented, List.sum_ofFn]
  simp only [Field.mass, Field.rational, decode, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]

theorem Field.mass_eq_iff {ring : Ring} (source candidate : Field ring) :
    source.mass = candidate.mass ↔
      ((Adapter.words source.input).val.map Word.magnitude).sum =
        ((Adapter.words candidate.input).val.map Word.magnitude).sum := by
  rw [source.mass_words, candidate.mass_words]
  exact (div_left_inj' (by positivity : (2 : ℚ) ^ 1074 ≠ 0)).trans Nat.cast_inj

theorem Field.real_mass {ring : Ring} (field : Field ring) :
    ∑ i, field.real i = (field.mass : ℝ) := by
  simp [Field.real, Field.mass]

theorem Request.copied_words (request : Request) (cells : Std.Usize)
    (count : cells.val = request.ring.cells) :
    ∃ sourceWords candidateWords : Array Std.U64 64#usize,
      InventoryPolicy.check_loop ⟨0#usize, cells⟩ request.source.input request.candidate.input
        (Array.repeat 64#usize 0#u64) (Array.repeat 64#usize 0#u64) =
          ok (sourceWords, candidateWords) ∧
      ∀ i : Fin request.ring.cells,
        sourceWords.val[i.val]! = (request.source.word i).val ∧
        candidateWords.val[i.val]! = (request.candidate.word i).val := by
  obtain ⟨⟨sourceWords, candidateWords⟩, actual, sourceCopied, candidateCopied⟩ :=
    spec_imp_exists (Adapter.conversion_spec cells request.source.input request.candidate.input
      (request.source.shape.trans count.symm) (request.candidate.shape.trans count.symm)
      (by rw [count]; exact request.ring.maximum))
  refine ⟨sourceWords, candidateWords, actual, fun i => ?_⟩
  rw [count] at sourceCopied candidateCopied
  exact ⟨request.source.copied_word sourceWords sourceCopied i,
    request.candidate.copied_word candidateWords candidateCopied i⟩

theorem Request.computed_duration (request : Request) :
    NavierSource.hybrid.interval.DelayInterval.impl.duration request.interval.val =
      ok request.interval.val.duration ∧
    request.duration = decode request.interval.val.duration.bits :=
  ⟨Interval.duration_spec request.interval, rfl⟩

end Navier.Endpoint

/-- info: 'Navier.Endpoint.Request.copied_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Request.copied_words

/-- info: 'Navier.Endpoint.Request.computed_duration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Request.computed_duration

/-- info: 'Navier.Endpoint.Field.mass_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Field.mass_words

/-- info: 'Navier.Endpoint.Field.mass_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Field.mass_eq_iff

/-- info: 'Navier.Endpoint.Field.real_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Field.real_mass

/-- info: 'Navier.Endpoint.Field.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.Field.ext
