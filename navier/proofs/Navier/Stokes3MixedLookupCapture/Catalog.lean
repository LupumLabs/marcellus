import Mathlib.Data.List.Dedup
import Navier.Stokes3MixedLookupCapture.Lookup

/-! The finite key contract across sorting, compaction and filling. -/

open Aeneas Aeneas.Std Result
open NavierStokes3MixedLookupCapture.cartesian.stokes3.certificate
open NavierStokes3MixedLookupCapture.cartesian.stokes3.certificate.observation.row

namespace NavierStokes3MixedLookupCapture

set_option autoImplicit false

/-- The filled array retains the exact set of demanded signed physical keys. -/
structure SealedCatalogue (outputs : Slice mixed.Output)
    (demanded : List (List Int)) (wordAt : List Int → Option Word) : Prop where
  sorted : sortedUnique outputs
  keys : ∀ l, l ∈ outputs.val.map outputKey ↔ l ∈ demanded
  word : ∀ out ∈ outputs.val, out.word = wordAt (outputKey out)

/-- The sort/dedup contracts needed at the source boundary. After sorting the
pre-sort key list, deduplication and filling leave exactly the deduplicated keys. -/
theorem seal_of_sort_dedup (outputs : Slice mixed.Output) (demanded ordered : List (List Int))
    (wordAt : List Int → Option Word)
    (sortKeys : ordered.Perm demanded) (sorted : ordered.Pairwise (· ≤ ·))
    (keptKeys : outputs.val.map outputKey = ordered.dedup)
    (filled : ∀ out ∈ outputs.val, out.word = wordAt (outputKey out)) :
    SealedCatalogue outputs demanded wordAt := by
  refine ⟨?_, ?_, filled⟩
  · unfold sortedUnique
    rw [← List.pairwise_map, keptKeys]
    have le := sorted.sublist (List.dedup_sublist ordered)
    have ne : ordered.dedup.Pairwise (· ≠ ·) := List.nodup_dedup ordered
    exact (le.and ne).imp fun h => lt_of_le_of_ne h.1 h.2
  · intro l
    rw [keptKeys, List.mem_dedup]
    exact sortKeys.mem_iff

/-- The emitted lookup reads the exact assigned words for the demanded shift
keys. An absent key or a missing assignment takes the refusal branch. -/
theorem lookup_from_catalogue (outputs : Slice mixed.Output) (key : Key)
    (demanded : List (List Int)) (wordAt : List Int → Option Word)
    (sealed : SealedCatalogue outputs demanded wordAt) :
    mixed.lookup_output outputs key = ok
      (if arrayKey key ∈ demanded then
        (wordAt (arrayKey key)).elim (.Err CertificateRefusal.ReferenceMismatch) .Ok
      else .Err CertificateRefusal.ReferenceMismatch) := by
  by_cases mem : arrayKey key ∈ demanded
  · rw [if_pos mem]
    cases value : wordAt (arrayKey key) with
    | none =>
      apply (lookup_refuses_iff outputs key sealed.sorted).mpr
      intro out present same
      rw [sealed.word out present, same, value]
    | some pair =>
      apply (lookup_ok_iff outputs key sealed.sorted pair).mpr
      obtain ⟨out, present, same⟩ := List.mem_map.mp ((sealed.keys _).mpr mem)
      exact ⟨out, present, same, by rw [sealed.word out present, same, value]⟩
  · rw [if_neg mem]
    apply (lookup_refuses_iff outputs key sealed.sorted).mpr
    intro out present same
    exact (mem ((sealed.keys _).mp (List.mem_map.mpr ⟨out, present, same⟩))).elim

end NavierStokes3MixedLookupCapture

/-- info: 'NavierStokes3MixedLookupCapture.seal_of_sort_dedup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedLookupCapture.seal_of_sort_dedup

/-- info: 'NavierStokes3MixedLookupCapture.lookup_from_catalogue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedLookupCapture.lookup_from_catalogue
