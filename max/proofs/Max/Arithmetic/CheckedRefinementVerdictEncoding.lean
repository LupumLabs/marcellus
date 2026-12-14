import Max.Arithmetic.CheckedRefinementAdjoint
import Max.Arithmetic.CheckedRefinementVerdictLoops

/-! Finite machine representations for the registered graph and receipt. The receipt carries
its original numerator words and common denominator so that replay supplies the very arguments
consumed by `Rational::from_word`. -/

namespace Max.CheckedRefinementVerdict

open Aeneas Aeneas.Std Result
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open CheckedRefinementAdjoint

set_option autoImplicit false

/-- A machine index. On registered tables its argument is in range. -/
def indexWord (n : ℕ) : Usize :=
  if h : n ≤ UScalar.cMax .Usize then UScalar.ofNat n h else 0#usize

@[simp] theorem indexWord_val {n : ℕ} (hn : n ≤ UScalar.cMax .Usize) : (indexWord n).val = n := by
  simp [indexWord, hn]

/-- Registered tables and aligned witness slices fit the pointer-sized slice length. -/
def sliceOf {α : Type} (xs : List α) : Slice α :=
  ⟨xs.take Usize.max, List.length_take_le _ _⟩

@[simp] theorem sliceOf_val {α : Type} {xs : List α} (h : xs.length ≤ Usize.max) :
    (sliceOf xs).val = xs := List.take_of_length_le h

theorem pointerBound (n : ℕ) (h : n ≤ UScalar.cMax .Usize) : n ≤ Usize.max := by
  have hr := h.trans (UScalar.cMax_le_rMax .Usize)
  simpa [UScalar.rMax, Usize.rMax, Usize.max, Usize.numBits] using hr

def edgesOf (xs : List ℕ) : Slice Usize := sliceOf (xs.map indexWord)

@[simp] theorem edgesOf_val {xs : List ℕ} (h : xs.length ≤ Usize.max) :
    (edgesOf xs).val = xs.map indexWord := sliceOf_val (by simpa using h)

theorem read_slice {α : Type} (xs : Slice α) (i : Usize) (h : i.val < xs.length) :
    xs.index_usize i = ok xs.val[i.val] := by simp [Slice.index_usize, List.getElem?_eq_getElem h]

theorem read_sliceOf_map {α β : Type} (xs : List α) (f : α → β) (i : Usize)
    (fits : xs.length ≤ Usize.max) (h : i.val < xs.length) :
    (sliceOf (xs.map f)).index_usize i = ok (f xs[i.val]) := by
  have eqn := sliceOf_val (xs := xs.map f) (by simpa using fits)
  simp [Slice.index_usize, eqn, List.getElem?_eq_getElem h]

/-- Slice the checked matrix row using the generated pointer arithmetic and slice-index
operation, including valid zero-width rows. -/
theorem read_matrix_row (m : Table) (row : Usize) (hc : m.columns ≤ UScalar.cMax .Usize)
    (bounds : row.val * m.columns + m.columns ≤ m.entries.length) :
    (do let start ← row * indexWord m.columns
        let stop ← start + indexWord m.columns
        core.slice.index.SliceIndexRangeUsizeSlice.index ⟨start, stop⟩ m.entries) = ok (m.row row.val) := by
  have lengthBound : m.entries.length ≤ Usize.max := m.entries.property
  have prod : row.val * (indexWord m.columns).val ≤ Usize.max := by rw [indexWord_val hc]; omega
  obtain ⟨start, rstart, hstart⟩ := WP.spec_imp_exists (Usize.mul_spec prod)
  rw [indexWord_val hc] at hstart
  have sum : start.val + (indexWord m.columns).val ≤ Usize.max := by rw [indexWord_val hc, hstart]; omega
  obtain ⟨stop, rstop, hstop⟩ := WP.spec_imp_exists (Usize.add_spec sum)
  rw [indexWord_val hc] at hstop
  simp only [rstart, bind_tc_ok, rstop]
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index
  rw [if_pos (show start ≤ stop ∧ stop.val ≤ m.entries.length from ⟨by change start.val ≤ stop.val; omega, by omega⟩)]
  apply congrArg ok
  apply Subtype.ext
  simp [Table.row, List.slice, hstart, hstop]

/-- The original receipt, before converting each numerator over its common denominator. -/
structure RawMoments where
  numerators : Slice I64
  denominator : U64

structure RawMoments.Encodes (raw : RawMoments) (target : Slice Rational) : Prop where
  positive : 0 < raw.denominator.val
  bounded : raw.denominator.val ≤ 2 ^ 32 - 1
  count : raw.numerators.length = target.length
  word : ∀ (i : ℕ) (h : i < target.length),
    Rational.from_word (raw.numerators.val[i]'(lt_of_lt_of_eq h count.symm)) raw.denominator = ok target.val[i]

/-- A registered target admits a representation by its raw receipt words. -/
theorem rawMoments_exist {S : System} (hS : Registered S) : ∃ raw : RawMoments, raw.Encodes S.target := by
  obtain ⟨d, hd, bound, decode⟩ := hS.target.2
  classical
  let num (i : Fin S.target.length) : I64 := (decode S.target.val[i] (List.getElem_mem ..)).choose
  let ns : Slice I64 := ⟨List.ofFn num, by simpa using S.target.property⟩
  refine ⟨⟨ns, d⟩, hd, bound, ?_, ?_⟩
  · simp [ns, Slice.length]
  · intro i h
    simpa [ns, num] using (decode S.target.val[i] (List.getElem_mem ..)).choose_spec

/-- Offset of the next incidence list in the flattened sequence of patch lists. -/
def incidenceStart {α : Type} (rows : List (List α)) (i : ℕ) : ℕ :=
  ((rows.take i).flatten).length

theorem incidenceStart_succ {α : Type} (rows : List (List α)) {i : ℕ} (h : i < rows.length) :
    incidenceStart rows (i + 1) = incidenceStart rows i + rows[i].length := by
  unfold incidenceStart
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]

theorem incidenceStart_le {α : Type} (rows : List (List α)) (i : ℕ) :
    incidenceStart rows i ≤ rows.flatten.length := by
  have split := congrArg List.flatten (List.take_append_drop i rows)
  rw [List.flatten_append] at split
  rw [← split, List.length_append]
  exact Nat.le_add_right ..

/-- Slicing at consecutive offsets recovers the whole incidence list, including empty
lists at the start, in the interior, and at the end. -/
theorem incidence_segment {α : Type} (rows : List (List α)) {i : ℕ} (h : i < rows.length) :
    ((rows.flatten.drop (incidenceStart rows i)).take rows[i].length) = rows[i] := by
  have split := congrArg List.flatten (List.take_append_drop i rows)
  rw [List.flatten_append, List.drop_eq_getElem_cons h, List.flatten_cons] at split
  rw [← split]
  simp [incidenceStart]

/-- A uniform bound on incidence lengths gives a bound on the flattened index slice. -/
theorem flatten_length_le {α : Type} {b : ℕ} (rows : List (List α))
    (h : ∀ row ∈ rows, row.length ≤ b) : rows.flatten.length ≤ rows.length * b := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have a := h row (by simp)
    have tail := ih fun r hr => h r (by simp [hr])
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Flat CSR indices and offsets for one incidence side. -/
def offsetsOf (rows : List (List ℕ)) : Slice Usize :=
  edgesOf ((List.range (rows.length + 1)).map (incidenceStart rows))

def idsOf (rows : List (List ℕ)) : Slice Usize := edgesOf rows.flatten

theorem offset_read (rows : List (List ℕ)) {i : Usize} (hi : i.val ≤ rows.length)
    (fits : rows.length + 1 ≤ Usize.max) :
    (offsetsOf rows).index_usize i = ok (indexWord (incidenceStart rows i.val)) := by
  let offsets := (List.range (rows.length + 1)).map (incidenceStart rows)
  have size : offsets.length = rows.length + 1 := by simp [offsets]
  have eqn := read_sliceOf_map offsets indexWord i (by omega) (by omega)
  simpa only [offsetsOf, edgesOf, offsets, List.getElem_map, List.getElem_range] using eqn

/-- The concrete CSR reads and slice in `patch_equilibrium`. -/
def incidentAt (offsets ids : Slice Usize) (patch : Usize) : Result (Slice Usize) := do
  let left ← offsets.index_usize patch
  let next ← patch + 1#usize
  let right ← offsets.index_usize next
  core.slice.index.SliceIndexRangeUsizeSlice.index ⟨left, right⟩ ids

theorem incidentAt_eq (rows : List (List ℕ)) (patch : Usize)
    (hp : patch.val < rows.length) (rowBound : rows.length + 1 ≤ UScalar.cMax .Usize)
    (idBound : rows.flatten.length ≤ UScalar.cMax .Usize) :
    incidentAt (offsetsOf rows) (idsOf rows) patch = ok (edgesOf rows[patch.val]) := by
  have cap := pointerBound _ rowBound
  have fit := pointerBound _ idBound
  obtain ⟨next, rnext, hn⟩ := nextIndex patch hp (by omega)
  have low := incidenceStart_le rows patch.val
  have high := incidenceStart_le rows (patch.val + 1)
  have succ := incidenceStart_succ rows hp
  have len : rows[patch.val].length ≤ Usize.max := by omega
  simp only [incidentAt, offset_read rows (i := patch) (by omega) cap, bind_tc_ok, rnext, offset_read rows (i := next) (by omega) cap, hn]
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index
  have lhs := indexWord_val (low.trans idBound)
  have rhs := indexWord_val (high.trans idBound)
  have words : (idsOf rows).length = rows.flatten.length := by
    change (edgesOf rows.flatten).val.length = _
    rw [edgesOf_val fit, List.length_map]
  rw [if_pos (show indexWord (incidenceStart rows patch.val) ≤ indexWord (incidenceStart rows (patch.val + 1)) ∧
        (indexWord (incidenceStart rows (patch.val + 1))).val ≤ (idsOf rows).length from by
        change (indexWord _).val ≤ (indexWord _).val ∧ _
        rw [lhs, rhs, words]; omega)]
  apply congrArg ok
  apply Subtype.ext
  change (((idsOf rows).val.drop (indexWord (incidenceStart rows patch.val)).val).take
      ((indexWord (incidenceStart rows (patch.val + 1))).val - (indexWord (incidenceStart rows patch.val)).val)) = _
  rw [lhs, rhs, succ, Nat.add_sub_cancel_left, idsOf, edgesOf_val fit, edgesOf_val len,
    ← List.map_drop, ← List.map_take, incidence_segment rows hp]

end Max.CheckedRefinementVerdict
