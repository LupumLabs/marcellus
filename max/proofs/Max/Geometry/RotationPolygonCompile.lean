import Max.Geometry.RotationPolygonCompileEncoding
import Max.Geometry.RotationPolygonSound

/-! # Compilation and replay of the original grid directory -/

namespace Max.RotationPolygonCompile

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxRotationPolygonSource.rotation_polygon
open MaxRotationPolygonSource.rotation_polygon.compiler
open AttenuatedGridRow (InBox Point)
open RotationPolygonReplay (vertexValue vertexValue_mem)
open RotationPolygonWords (wordValue)

set_option autoImplicit false

private theorem bind_returned {α β : Type} {op : Result α} {next : α → Result β} {answer : β}
    (run : (op >>= next) = ok answer) : ∃ value, op = ok value ∧ next value = ok answer := by
  cases op <;> simp_all

def pickedPoint (v : GridVertex) : Point := (v.x.val, v.y.val)

/-- Every selected coordinate comes from the original grid at the returned ID. -/
structure GridPick (grid : Slice (I64 × I64)) (v : GridVertex) : Prop where
  inside : v.vertex.val < grid.length
  coordinates : pickedPoint v = gridPoint grid.val[v.vertex.val]

private theorem grid_vertex_sound {grid : Slice (I64 × I64)} {i : Usize} {v : GridVertex}
    (run : grid_vertex grid i = ok v) : v.vertex = i ∧ GridPick grid v := by
  have inside : i.val < grid.length := by
    by_contra! outside
    have read : grid.val[i.val]? = none := List.getElem?_eq_none_iff.mpr outside
    simp [grid_vertex, Slice.index_usize, read] at run
  have read := ResistancePatchAdmission.read_slot grid i inside
  cases readPair : grid.val[i.val] with
  | mk x y =>
    simp only [grid_vertex, read, readPair, bind_tc_ok] at run
    change ok (⟨x, y, i⟩ : GridVertex) = ok v at run
    simp only [ok.injEq] at run
    subst v
    exact ⟨rfl, inside, by simp [pickedPoint, gridPoint, readPair]⟩

/-- Successful fan search computes its target from the indexed source and
passes only original coordinates to the captured row compiler. -/
theorem find_row_sound {grid : Slice (I64 × I64)} {hull : Slice Usize}
    {i : Usize} {damping : Damping} {row : PolygonRotationRow}
    (run : find_row grid hull i damping = ok (some row)) :
    ∃ (source a b c : GridVertex) (target : GridTarget),
      source.vertex = i ∧ GridPick grid source ∧ GridPick grid a ∧ GridPick grid b ∧
      GridPick grid c ∧ GridTarget.transport source damping = ok target ∧
      compile_row target a b c = ok (some row) := by
  unfold find_row at run
  obtain ⟨source, sourceRun, run⟩ := bind_returned run
  obtain ⟨target, targetRun, run⟩ := bind_returned run
  obtain ⟨_, _, run⟩ := bind_returned run
  obtain ⟨a, aRun, run⟩ := bind_returned run
  obtain ⟨_, _, run⟩ := bind_returned run
  obtain ⟨_, _, run⟩ := bind_returned run
  obtain ⟨_, _, run⟩ := bind_returned run
  obtain ⟨_, _, run⟩ := bind_returned run
  obtain ⟨flag, _, run⟩ := bind_returned run
  cases flag with
  | true => simp at run
  | false =>
    simp only [Bool.false_eq_true, if_false] at run
    obtain ⟨_, _, run⟩ := bind_returned run
    obtain ⟨_, _, run⟩ := bind_returned run
    obtain ⟨_, _, run⟩ := bind_returned run
    obtain ⟨outside, _, run⟩ := bind_returned run
    cases outside with
    | true => simp at run
    | false =>
      simp only [Bool.false_eq_true, if_false] at run
      obtain ⟨⟨_, _⟩, _, run⟩ := bind_returned run
      obtain ⟨_, _, run⟩ := bind_returned run
      obtain ⟨b, bRun, run⟩ := bind_returned run
      obtain ⟨_, _, run⟩ := bind_returned run
      obtain ⟨c, cRun, emitted⟩ := bind_returned run
      obtain ⟨index, sourcePick⟩ := grid_vertex_sound sourceRun
      exact ⟨source, a, b, c, target, index, sourcePick, (grid_vertex_sound aRun).2,
        (grid_vertex_sound bRun).2, (grid_vertex_sound cRun).2, targetRun, emitted⟩

theorem accepted_grid_bounds {D : U64} {grid : Slice (I64 × I64)}
    {p : RotationResetPolygon} {r : PolygonRegistration} {l : PolygonLimits} {w : PolygonWitness}
    (encoded : EncodesGrid D grid.val w.vertices.val) (accepted : RotationPolygonSound.Accepted p r l w) :
    0 < (D.val : ℤ) ∧ ∀ i : Fin grid.length, InBox (D.val : ℤ) (gridPoint grid.val[i.val]) := by
  have sameLength : w.vertices.length = grid.length := encoded.length
  have nonempty : 0 < grid.length := sameLength ▸ accepted.scans.vertex_count.1
  have positive : 0 < (D.val : ℤ) := by
    have entry := encoded.entry nonempty
    have bound := accepted.vertices _ (List.getElem_mem (sameLength ▸ nonempty))
    have den := congrArg Prod.snd entry
    change wordValue _ = D.val at den
    exact_mod_cast (den ▸ bound.denominator_pos)
  refine ⟨positive, ?_⟩
  intro i
  have found : i.val < w.vertices.val.length := encoded.length ▸ i.isLt
  have mem := vertexValue_mem (vertex := w.vertices.val[i.val]) (List.getElem_mem found)
  have disk := accepted.geometry.disk _ (by simpa using mem)
  exact AttenuatedGridRow.inBox_of_inDisk positive
    ((vertexValue_of_entry (encoded.entry i.isLt)) ▸ disk)

private structure RowPrefix (grid : Slice (I64 × I64)) (hull : Slice Usize) (damping : Damping)
    (rows : alloc.vec.Vec PolygonRotationRow) (i : Usize) : Prop where
  length : rows.val.length = i.val
  inside : i.val ≤ grid.length
  produced : ∀ k : Usize, ∀ hk : k.val < i.val,
    find_row grid hull k damping = ok (some (rows.val[k.val]'(length ▸ hk)))

private theorem appended_row {grid : Slice (I64 × I64)} {hull : Slice Usize} {damping : Damping}
    {rows next : alloc.vec.Vec PolygonRotationRow} {i j : Usize} {row : PolygonRotationRow}
    (before : RowPrefix grid hull damping rows i) (more : i.val < grid.length)
    (rowRun : find_row grid hull i damping = ok (some row)) (appended : next.val = rows.val ++ [row])
    (advance : j.val = i.val + 1) :
    RowPrefix grid hull damping next j := by
  refine ⟨by simp [appended, before.length, advance], by omega, ?_⟩
  intro k hk
  by_cases past : k.val < i.val
  · simpa only [appended, List.getElem_append_left (before.length ▸ past)] using before.produced k past
  · have kVal : k.val = i.val := by omega
    have atSlot : k = i := UScalar.eq_of_val_eq kVal
    subst k
    simpa [appended, List.getElem_append_right before.length.le, before.length] using rowRun

private theorem compile_loop_sound (checker : RotationResetPolygon) (grid : Slice (I64 × I64))
    (hull : Slice Usize) {returned : RotationResetPolygon}
    {rows : alloc.vec.Vec PolygonRotationRow} {i : Usize}
    (run : compile_on_hull_loop checker grid hull
      (alloc.vec.Vec.with_capacity PolygonRotationRow (Slice.len grid)) 0#usize = ok (returned, rows, i)) :
    returned = checker ∧ RowPrefix grid hull checker.damping rows i := by
  let body (s : alloc.vec.Vec PolygonRotationRow × Usize) :=
    compile_on_hull_loop.body checker grid hull s.1 s.2
  let inv (s : alloc.vec.Vec PolygonRotationRow × Usize) := RowPrefix grid hull checker.damping s.1 s.2
  let post (s : RotationResetPolygon × alloc.vec.Vec PolygonRotationRow × Usize) :=
    s.1 = checker ∧ RowPrefix grid hull checker.damping s.2.1 s.2.2
  refine ResistancePatchAdmission.loop_sound body inv post ?_
    (alloc.vec.Vec.with_capacity PolygonRotationRow (Slice.len grid), 0#usize) ?_ (returned, rows, i) run
  · rintro ⟨current, cursor⟩ before out transition
    simp only [body, compile_on_hull_loop.body, UScalar.lt_equiv, Slice.len_val] at transition
    by_cases more : cursor.val < grid.length
    · simp only [more, if_true] at transition
      obtain ⟨candidate, rowRun, transition⟩ := bind_returned transition
      cases candidate with
      | none =>
        simp only [ok.injEq] at transition
        subst out
        exact ⟨rfl, before⟩
      | some row =>
        have room : current.val.length < Usize.max := before.length ▸ more.trans_le grid.length_ineq
        obtain ⟨next, push, appended⟩ := spec_imp_exists (alloc.vec.Vec.push_spec current row room)
        obtain ⟨j, add, advance⟩ := spec_imp_exists (Usize.add_spec (x := cursor) (y := 1#usize)
          (by change cursor.val + 1 ≤ Usize.max; exact more.trans_le grid.length_ineq))
        simp only [push, add, bind_tc_ok, ok.injEq] at transition
        subst out
        exact appended_row before more rowRun appended advance
    · simp only [more, if_false, ok.injEq] at transition
      subst out
      exact ⟨rfl, before⟩
  · refine ⟨rfl, Nat.zero_le _, ?_⟩
    intro _ hk
    exact (Nat.not_lt_zero _ hk).elim

def borrowed (output : CompiledPolygonWitness) : PolygonWitness :=
  ⟨output.precision, alloc.vec.Vec.deref output.vertices, alloc.vec.Vec.deref output.rotation⟩

@[simp] theorem borrowed_run (output : CompiledPolygonWitness) :
    output.witness = ok (borrowed output) := rfl

/-- Compilation against a proposed hull preserves the encoded directory and sends
the actual returned rows through the registered verifier. -/
theorem compile_on_hull_sound {checker : RotationResetPolygon} {grid : Slice (I64 × I64)}
    {directory : alloc.vec.Vec PolygonVertex} {hull : Slice Usize} {output : CompiledPolygonWitness}
    (run : compile_on_hull checker grid directory hull = ok (.Ok output)) :
    output.vertices = directory ∧ checker.verify (borrowed output) = ok (.Ok ()) ∧
      ∀ i : Usize, i.val < grid.length → ∃ h : i.val < output.rotation.val.length,
        find_row grid hull i checker.damping = ok (some (output.rotation.val[i.val]'h)) := by
  unfold compile_on_hull at run
  dsimp only at run
  split at run
  · simp at run
  obtain ⟨⟨returned, rows, cursor⟩, loopRun, afterLoop⟩ := bind_returned run
  obtain ⟨sameChecker, emitted⟩ := compile_loop_sound checker grid hull loopRun
  subst returned
  change ((if cursor < Slice.len grid then ok (.Err (.OutsideHull cursor))
    else (verify_compiled checker directory.deref rows.deref >>= fun result =>
      match result with
      | .Ok _ => ok (.Ok ⟨checker.registration.precision, directory, rows⟩)
      | .Err e => ok (.Err (.Replay e)))) :
      Result (core.result.Result CompiledPolygonWitness PolygonCompileError)) = ok (.Ok output) at afterLoop
  split at afterLoop
  · simp at afterLoop
  · rename_i finished
    have complete : cursor.val = grid.length := by
      have notMore : ¬ cursor.val < grid.length := by
        simpa only [UScalar.lt_equiv, Slice.len_val] using finished
      exact le_antisymm emitted.inside (Nat.le_of_not_gt notMore)
    obtain ⟨result, checked, returnedOutput⟩ := bind_returned afterLoop
    cases result with
    | Err e => simp at returnedOutput
    | Ok u =>
      cases u
      simp only [ok.injEq, core.result.Result.Ok.injEq] at returnedOutput
      subst output
      refine ⟨rfl, checked, ?_⟩
      intro i inside
      have visited : i.val < cursor.val := complete ▸ inside
      exact ⟨emitted.length ▸ visited, emitted.produced i visited⟩

/-- The captured encoder and compiler certify the registered actions on the
same original grid and the same owned witness exposed by the Rust accessor. -/
theorem compiled_grid_accepted {checker : RotationResetPolygon} {registration : PolygonRegistration}
    {limits : PolygonLimits} {grid : Slice (I64 × I64)} {D : U64}
    {directory : alloc.vec.Vec PolygonVertex} {hull : Slice Usize} {output : CompiledPolygonWitness}
    (registered : RotationResetPolygon.register registration limits = ok (.Ok checker))
    (encoded : encode_grid grid D = ok directory)
    (compiled : compile_on_hull checker grid directory hull = ok (.Ok output)) :
    EncodesGrid D grid.val (borrowed output).vertices.val ∧
      RotationPolygonSound.Accepted checker registration limits (borrowed output) := by
  obtain ⟨same, verified, _⟩ := compile_on_hull_sound compiled
  refine ⟨?_, RotationPolygonSound.accepted registered verified⟩
  change EncodesGrid D grid.val output.vertices.val
  rw [same]
  exact encode_grid_sound encoded

theorem compiled_sharp_gain {checker : RotationResetPolygon} {registration : PolygonRegistration}
    {limits : PolygonLimits} {grid : Slice (I64 × I64)} {directory : alloc.vec.Vec PolygonVertex}
    {hull : Slice Usize} {output : CompiledPolygonWitness}
    (registered : RotationResetPolygon.register registration limits = ok (.Ok checker))
    (compiled : compile_on_hull checker grid directory hull = ok (.Ok output)) (g : ℝ) :
    (∀ labels x, RotationPolygonRegistration.registeredEnergy registration
      (RotationPolygonRegistration.registeredRun registration labels x) ≤
        g * RotationPolygonRegistration.registeredEnergy registration x) ↔ 17 / 16 ≤ g :=
  RotationPolygonSound.accepted_sharp_gain registered (compile_on_hull_sound compiled).2.1 g

end Max.RotationPolygonCompile

/-- info: 'Max.RotationPolygonCompile.find_row_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonCompile.find_row_sound

/-- info: 'Max.RotationPolygonCompile.compile_on_hull_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonCompile.compile_on_hull_sound

/-- info: 'Max.RotationPolygonCompile.compiled_grid_accepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonCompile.compiled_grid_accepted

/-- info: 'Max.RotationPolygonCompile.compiled_sharp_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonCompile.compiled_sharp_gain
