import Max.BackwardEuler.AttenuatedGridRow
import Max.Geometry.RotationPolygonReplayGeometry

/-! # Encoding the original integer grid directory -/

namespace Max.RotationPolygonCompile

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxRotationPolygonSource.rotation_polygon
open AttenuatedGridRow (Point physical)
open RotationPolygonReplay (integerValue signedMagnitude vertexValue)
open RotationPolygonWords (from_u64_spec wordValue)

set_option autoImplicit false

def gridPoint (p : I64 × I64) : Point := (p.1.val, p.2.val)

def gridEntry (p : PolygonVertex) : Point × ℕ :=
  ((integerValue p.x, integerValue p.y), wordValue p.denominator)

/-- The raw directory has one entry for each original coordinate pair, in order. -/
def EncodesGrid (D : U64) (grid : List (I64 × I64)) (directory : List PolygonVertex) : Prop :=
  directory.map gridEntry = grid.map (fun p => (gridPoint p, D.val))

theorem EncodesGrid.length {D : U64} {grid : List (I64 × I64)} {directory : List PolygonVertex}
    (h : EncodesGrid D grid directory) : directory.length = grid.length := by
  simpa using congrArg List.length h

theorem EncodesGrid.entry {D : U64} {grid : List (I64 × I64)} {directory : List PolygonVertex}
    (h : EncodesGrid D grid directory) {i : ℕ} (hi : i < grid.length) :
    gridEntry (directory[i]'(h.length ▸ hi)) = (gridPoint grid[i], D.val) := by
  have eq := congrArg (fun xs : List (Point × ℕ) => xs[i]?) h
  simpa [List.getElem?_eq_getElem, hi, h.length] using eq

theorem vertexValue_of_entry {D : U64} {v : PolygonVertex} {p : Point}
    (h : gridEntry v = (p, D.val)) : vertexValue v = physical (D.val : ℤ) p := by
  rcases p with ⟨x, y⟩
  simp only [gridEntry, Prod.mk.injEq] at h
  obtain ⟨⟨hx, hy⟩, hd⟩ := h
  simp [vertexValue, RotationPolygonReplay.rationalVertex, physical, hx, hy, hd]

private theorem grid_integer_spec (value : I64) :
    ∃ out, compiler.grid_integer value = ok out ∧ integerValue out = value.val := by
  have lower : -(2 : ℤ) ^ 63 ≤ value.val := by scalar_tac
  have upper : value.val ≤ (2 : ℤ) ^ 63 - 1 := by scalar_tac
  by_cases negative : value.val < 0
  · obtain ⟨wide, castRun, castValue⟩ := spec_imp_exists (IScalar.cast_inBounds_spec .I128 value
      (by constructor <;> scalar_tac))
    have notMin : (wide : ℤ) ≠ IScalar.min .I128 := by
      rw [castValue]
      norm_num [IScalar.min, IScalarTy.numBits, I128.min_eq] at *
      omega
    obtain ⟨positive, negRun, negValue⟩ := spec_imp_exists (HNeg.hNeg.step wide notMin)
    have fits : 0 ≤ positive.val ∧ positive.val ≤ UScalar.max .U64 := by
      rw [negValue, castValue, UScalar.max_UScalarTy_U64_eq, U64.max_eq]
      omega
    obtain ⟨magnitude, magRun, magValue⟩ := spec_imp_exists
      (IScalar.hcast_inBounds_spec .U64 positive fits)
    obtain ⟨word, wordRun, wordExact⟩ := from_u64_spec magnitude
    refine ⟨⟨true, word⟩, ?_, ?_⟩
    · simp [compiler.grid_integer, show value < 0#i64 from negative,
        castRun, negRun, magRun, wordRun]
    · simp [integerValue, signedMagnitude, wordExact, magValue, negValue, castValue]
  · have fits : 0 ≤ value.val ∧ value.val ≤ UScalar.max .U64 := by
      rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq]
      omega
    obtain ⟨magnitude, magRun, magValue⟩ := spec_imp_exists
      (IScalar.hcast_inBounds_spec .U64 value fits)
    obtain ⟨word, wordRun, wordExact⟩ := from_u64_spec magnitude
    refine ⟨⟨false, word⟩, ?_, ?_⟩
    · simp [compiler.grid_integer, show ¬ value < 0#i64 from negative, magRun, wordRun]
    · simp [integerValue, signedMagnitude, wordExact, magValue]

private theorem encode_vertex_spec (p : I64 × I64) (D : U64) :
    ∃ out, compiler.encode_vertex p.1 p.2 D = ok out ∧ gridEntry out = (gridPoint p, D.val) := by
  obtain ⟨x, xRun, xValue⟩ := grid_integer_spec p.1
  obtain ⟨y, yRun, yValue⟩ := grid_integer_spec p.2
  obtain ⟨denominator, denominatorRun, denominatorValue⟩ := from_u64_spec D
  refine ⟨⟨x, y, denominator⟩, ?_, ?_⟩
  · simp [compiler.encode_vertex, xRun, yRun, denominatorRun]
  · simp [gridEntry, gridPoint, xValue, yValue, denominatorValue]

private theorem encode_grid_loop_spec (grid : Slice (I64 × I64)) (D : U64)
    (directory : alloc.vec.Vec PolygonVertex) (i : Usize) (cursor : i.val ≤ grid.length)
    (encodedPrefix : EncodesGrid D (grid.val.take i.val) directory.val) :
    ∃ out, compiler.encode_grid_loop grid D directory i = ok out ∧
      EncodesGrid D grid.val out.val := by
  by_cases inside : i.val < grid.length
  · obtain ⟨_, read, rfl⟩ := spec_imp_exists (Slice.index_usize_spec grid i inside)
    obtain ⟨v, encoded, value⟩ := encode_vertex_spec grid.val[i.val] D
    have counted : directory.val.length = i.val := by
      simpa only [List.length_take, Nat.min_eq_left cursor] using encodedPrefix.length
    have room : directory.val.length < Usize.max := by
      rw [counted]
      exact inside.trans_le grid.property
    obtain ⟨next, pushed, appended⟩ := spec_imp_exists (alloc.vec.Vec.push_spec directory v room)
    have advance : i.val + (1#usize : Usize).val ≤ Usize.max := by
      have bound := grid.property
      change i.val + 1 ≤ Usize.max
      omega
    obtain ⟨j, incremented, nextIndex⟩ := spec_imp_exists (Usize.add_spec advance)
    change j.val = i.val + 1 at nextIndex
    have step : compiler.encode_grid_loop.body grid D directory i = ok (cont (next, j)) := by
      generalize grid.val[i.val] = pair at read encoded
      rcases pair with ⟨x, y⟩
      simp [compiler.encode_grid_loop.body, UScalar.lt_equiv, inside, read,
        encoded, pushed, incremented]
    have nextPrefix : EncodesGrid D (grid.val.take j.val) next.val := by
      unfold EncodesGrid at encodedPrefix ⊢
      rw [appended, nextIndex, List.take_succ_eq_append_getElem inside, List.map_append,
        List.map_append, encodedPrefix]
      simp [value]
    obtain ⟨out, run, encodes⟩ := encode_grid_loop_spec grid D next j (by omega) nextPrefix
    refine ⟨out, ?_, encodes⟩
    change loop _ (directory, i) = _
    rw [loop.eq_1]
    dsimp only
    rw [step]
    exact run
  · refine ⟨directory, ?_, ?_⟩
    · change loop _ (directory, i) = _
      rw [loop.eq_1]
      simp [compiler.encode_grid_loop.body, UScalar.lt_equiv, inside]
    · have finished : i.val = grid.length := by omega
      simpa [finished] using encodedPrefix
termination_by grid.length - i.val
decreasing_by omega

private theorem encode_grid_spec (grid : Slice (I64 × I64)) (D : U64) :
    ∃ out, compiler.encode_grid grid D = ok out ∧ EncodesGrid D grid.val out.val := by
  let directory := alloc.vec.Vec.with_capacity PolygonVertex grid.len
  exact encode_grid_loop_spec grid D directory 0#usize (Nat.zero_le _) (by rfl)

/-- Every captured encoder success gives the original signed coordinates and common denominator
in the original order. -/
theorem encode_grid_sound {grid : Slice (I64 × I64)} {D : U64}
    {out : alloc.vec.Vec PolygonVertex} (run : compiler.encode_grid grid D = ok out) :
    EncodesGrid D grid.val out.val := by
  obtain ⟨directory, encoded, exactValues⟩ := encode_grid_spec grid D
  rw [run] at encoded
  cases encoded
  exact exactValues

private def signedBoundaryGrid : Slice (I64 × I64) :=
  ⟨[((-9223372036854775808)#i64, 0#i64), (9223372036854775807#i64, (-1)#i64)], by
    simpa using (show 2 ≤ Usize.max by scalar_tac)⟩

example : ∃ out, compiler.encode_grid signedBoundaryGrid 18446744073709551615#u64 = ok out ∧
    out.val.map gridEntry = [((-9223372036854775808, 0), 18446744073709551615),
      ((9223372036854775807, -1), 18446744073709551615)] := by
  obtain ⟨out, run, encoded⟩ := encode_grid_spec signedBoundaryGrid 18446744073709551615#u64
  refine ⟨out, run, ?_⟩
  rw [show out.val.map gridEntry = signedBoundaryGrid.val.map
    (fun p => (gridPoint p, (18446744073709551615#u64).val)) from encoded]
  decide +kernel

end Max.RotationPolygonCompile

/-- info: 'Max.RotationPolygonCompile.encode_grid_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonCompile.encode_grid_sound
