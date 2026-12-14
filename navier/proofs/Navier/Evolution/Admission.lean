import Navier.Evolution.Step

/-! Admission preserves the complete request list and its typed-limit refinements. -/

namespace Navier.SourceProofs.Evolution

open Aeneas Aeneas.Std Result
open NavierSource
open NavierEvolutionSource.hybrid.evolution

private theorem copy_source (source : Slice Request) :
    alloc.vec.Vec.extend_from_slice Request.Insts.CoreCloneClone
      (alloc.vec.Vec.new Request) source = ok ⟨source.val, source.property⟩ := by
  obtain ⟨copied, cloned, same⟩ := WP.spec_imp_exists (@Slice.clone_spec Request
    Request.Insts.CoreCloneClone.clone source (by intro value member; rfl))
  subst copied
  simp! [alloc.vec.Vec.extend_from_slice, alloc.vec.Vec.new, alloc.vec.Vec.length, Slice.length, cloned, source.property]
  rw [cloned]
  simp [alloc.vec.Vec.length, Slice.length, source.property]

theorem admitted [ProgramOperations] (source : Slice Request) (sequence : Sequence)
    (actual : Sequence.new source = ok (.Ok sequence)) :
    sequence.requests.val = source.val ∧ sequence.requests.val.length ≤ 256 := by
  simp! only [Sequence.new] at actual
  split at actual
  · simp_all
  · rename_i size
    have bounded : source.val.length ≤ 256 := by
      simp only [NavierEvolutionSource.hybrid.evolution.MAX_REQUESTS] at size
      scalar_tac
    cases reserved : ProgramOperations.reserve (alloc.vec.Vec.new Request) (Slice.len source) <;>
      simp! [NavierEvolutionSource.alloc.vec.Vec.try_reserve_exact,
        NavierSource.alloc.vec.Vec.try_reserve_exact, reserved] at actual
    rename_i decision
    cases decision <;> simp! [copy_source] at actual
    subst sequence
    exact ⟨rfl, bounded⟩

theorem indexed_member (source : alloc.vec.Vec Request) (index : Usize) (request : Request)
    (actual : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Request) source index = ok request) :
    index.val < source.val.length ∧ request ∈ source.val := by
  rw [alloc.vec.Vec.index_slice_index] at actual
  simp! only [alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq] at actual
  cases found : source.val[index.val]? with
  | none => simp only [found] at actual; contradiction
  | some value =>
    simp only [found, Result.ok.injEq] at actual
    subst value
    exact ⟨(List.getElem?_eq_some_iff.mp found).1, List.mem_of_getElem? found⟩

end Navier.SourceProofs.Evolution

/-- info: 'Navier.SourceProofs.Evolution.admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.admitted

/-- info: 'Navier.SourceProofs.Evolution.indexed_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.indexed_member
