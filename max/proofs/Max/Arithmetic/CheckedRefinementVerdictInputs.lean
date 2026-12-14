import Max.Arithmetic.CheckedRefinementVerdictEncoding
import Max.Generated.WhitneyVerdictSource

/-! Concrete arguments of the extracted verdicts. In chart coordinates the full patch may
hold any original block. The separate chart slice contains exactly the selected work, trace
and Gram tables. Incidence offsets delimit the compact, ordered lower and higher seam lists. -/

namespace Max.CheckedRefinementVerdict

open Aeneas Aeneas.Std Result
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open CheckedRefinement CheckedRefinementAdjoint
open MaxWhitneyVerdictSource

set_option autoImplicit false

abbrev RawBlock := patch_curl.Block
abbrev RawMatrix := patch_curl.matrix.Matrix
abbrev RawPatch := patch_curl.chain.ChainPatch
abbrev RawSeam := patch_curl.chain.Seam
abbrev RawTopology := patch_curl.chain.Topology

/-- Choose the branch of `block_at`. In the chart branch the original patch blocks are
independent of the submitted chart blocks. -/
inductive BlockMode where
  | full
  | charts (original : ℕ → RawBlock)

def asVec {α : Type} (s : Slice α) : alloc.vec.Vec α := ⟨s.val, s.property⟩

@[simp] theorem deref_asVec {α : Type} (s : Slice α) : (asVec s).deref = s := rfl

def matrixOf (m : Table) : RawMatrix := ⟨indexWord m.rows, indexWord m.columns, asVec m.entries⟩

def blockOf (p : Patch) : RawBlock := ⟨matrixOf p.work, matrixOf p.trace, matrixOf p.gram⟩

def patchOf (mode : BlockMode) (i : ℕ) (p : Patch) : RawPatch :=
  let original := match mode with
    | .full => blockOf p
    | .charts originals => originals i
  ⟨⟨asVec (edgesOf p.edges), original⟩, asVec (edgesOf p.traceEdges)⟩

def patchesOf (S : System) (mode : BlockMode := .full) : Slice RawPatch :=
  sliceOf (S.patches.mapIdx (patchOf mode))

def chartsOf (S : System) (mode : BlockMode) : Slice RawBlock :=
  match mode with
  | .full => sliceOf []
  | .charts _ => sliceOf (S.patches.map blockOf)

def seamOf (s : Seam) : RawSeam :=
  ⟨⟨[indexWord s.lower, indexWord s.higher], by rfl⟩, asVec (edgesOf s.edges)⟩

def seamsOf (S : System) : Slice RawSeam := sliceOf (S.seams.map seamOf)

def fieldsOf (fields : List (Slice Rational)) : Slice (alloc.vec.Vec Rational) :=
  sliceOf (fields.map asVec)

def incidenceRows (S : System) (incident : System → ℕ → List ℕ) : List (List ℕ) :=
  (List.range S.patches.length).map (incident S)

def topologyOf (S : System) (mode : BlockMode := .full) : RawTopology :=
  let lower := incidenceRows S lowerSeams
  let higher := incidenceRows S higherSeams
  ⟨asVec (patchesOf S mode), asVec (seamsOf S), asVec (offsetsOf lower), asVec (idsOf lower),
    asVec (offsetsOf higher), asVec (idsOf higher)⟩

def primalCode : patch_curl.chain.verdict.PrimalFailure → Option Bool
  | .Arithmetic => none
  | _ => some false

def adjointCode : patch_curl.chain.verdict.AdjointFailure → Option Bool
  | .Arithmetic => none
  | _ => some false

abbrev projectPrimal := project primalCode
abbrev projectAdjoint := project adjointCode

theorem primalCode_terminal (e : patch_curl.chain.verdict.PrimalFailure) : primalCode e ≠ some true := by
  cases e <;> simp [primalCode]

theorem adjointCode_terminal (e : patch_curl.chain.verdict.AdjointFailure) : adjointCode e ≠ some true := by
  cases e <;> simp [adjointCode]

theorem patchBound {S : System} (hS : Registered S) : S.patches.length ≤ Usize.max :=
  pointerBound _ (hS.patchCount.2.trans (by decide))

theorem seamBound {S : System} (hS : Registered S) : S.seams.length ≤ Usize.max :=
  pointerBound _ (hS.seamCount.trans (by decide))

theorem fieldsOf_val {fields : List (Slice Rational)} (h : fields.length ≤ Usize.max) :
    (fieldsOf fields).val = fields.map asVec := sliceOf_val (by simpa using h)

theorem fieldsOf_len {fields : List (Slice Rational)} (h : fields.length ≤ Usize.max) :
    (fieldsOf fields).length = fields.length := by
  change (fieldsOf fields).val.length = _
  rw [fieldsOf_val h, List.length_map]

theorem fieldsOf_read {fields : List (Slice Rational)} (h : fields.length ≤ Usize.max)
    (p : Usize) (hp : p.val < fields.length) :
    (fieldsOf fields).index_usize p = ok (asVec fields[p.val]) := read_sliceOf_map fields asVec p h hp

theorem patchesOf_val {S : System} (hS : Registered S) (mode : BlockMode) :
    (patchesOf S mode).val = S.patches.mapIdx (patchOf mode) := sliceOf_val (by simpa using patchBound hS)

theorem patchesOf_read {S : System} (hS : Registered S) (mode : BlockMode)
    (p : Usize) (hp : p.val < S.patches.length) :
    (patchesOf S mode).index_usize p = ok (patchOf mode p.val S.patches[p.val]) := by
  unfold Slice.index_usize
  simp only [Slice.getElem?_Usize_eq]
  rw [patchesOf_val hS, List.getElem?_mapIdx, List.getElem?_eq_getElem hp]
  rfl

theorem seamsOf_val {S : System} (hS : Registered S) : (seamsOf S).val = S.seams.map seamOf :=
  sliceOf_val (by simpa using seamBound hS)

theorem seamsOf_read {S : System} (hS : Registered S) (i : Usize) (hi : i.val < S.seams.length) :
    (seamsOf S).index_usize i = ok (seamOf S.seams[i.val]) :=
  read_sliceOf_map S.seams seamOf i (seamBound hS) hi

theorem block_at_eq {S : System} (hS : Registered S) (mode : BlockMode) (p : Usize)
    (hp : p.val < S.patches.length) :
    patch_curl.chain.verdict.block_at (patchesOf S mode) (chartsOf S mode) p = ok (blockOf S.patches[p.val]) := by
  cases mode with
  | full =>
    simp [core.slice.Slice.is_empty, patch_curl.chain.verdict.block_at, chartsOf, sliceOf,
      patchesOf_read hS .full p hp, patchOf]
  | charts original =>
    have pos := hS.patchCount.1
    have eqn := read_sliceOf_map S.patches blockOf p (patchBound hS) hp
    have fits : (S.patches.map blockOf).length ≤ Usize.max := by simpa using patchBound hS
    simp [core.slice.Slice.is_empty, patch_curl.chain.verdict.block_at, chartsOf, sliceOf_val fits,
      eqn, List.ne_nil_of_length_pos pos]

theorem row_action_eq (m : Table) (row : Usize) (x : Slice Rational)
    (hc : m.columns ≤ UScalar.cMax .Usize) (shape : x.length = m.columns)
    (bounds : row.val * m.columns + m.columns ≤ m.entries.length) :
    patch_curl.chain.verdict.row_action (matrixOf m) row x = rowAction m row.val x := by
  have guard : x.len = indexWord m.columns := UScalar.eq_of_val_eq (by simp [shape, indexWord_val hc])
  have read : patch_curl.matrix.Matrix.row (matrixOf m) row = ok (m.row row.val) :=
    read_matrix_row m row hc bounds
  simp [patch_curl.chain.verdict.row_action, show (matrixOf m).columns = indexWord m.columns by rfl,
    guard, read, rowAction]

theorem word_of_index {i : Usize} (hi : i.val ≤ UScalar.cMax .Usize) : indexWord i.val = i :=
  UScalar.eq_of_val_eq (indexWord_val hi)

theorem toUsize_index {n : ℕ} (hn : n ≤ UScalar.cMax .Usize) : toUsize n = ok (indexWord n) := by
  simp [toUsize, indexWord, hn]

theorem column_action_eq (m : Table) (column : Usize) (x : Slice Rational)
    (hc : m.columns ≤ UScalar.cMax .Usize) (hr : m.rows ≤ UScalar.cMax .Usize)
    (hi : column.val ≤ UScalar.cMax .Usize) (shape : x.length = m.rows) :
    patch_curl.chain.verdict.column_action (matrixOf m) column x = columnAction m column.val x := by
  have guard : x.len = indexWord m.rows := UScalar.eq_of_val_eq (by simp [shape, indexWord_val hr])
  simp [patch_curl.chain.verdict.column_action, patch_curl.matrix.Matrix.impl.entries, matrixOf,
    guard, columnAction, toUsize_index hc, toUsize_index hi, word_of_index hi]

/-- Execute the extracted primal procedure after shape checking and witness decoding. -/
def primalKernel (S : System) (budget : Rational) (fields : List (Slice Rational))
    (raw : RawMoments) (mode : BlockMode := .full) :=
  patch_curl.chain.verdict.primal_failure (fieldsOf fields) (topologyOf S mode) (chartsOf S mode)
    ⟨raw.numerators, raw.denominator⟩ budget

/-- Execute the extracted adjoint procedure with both registered incidence sides. -/
def adjointKernel (S : System) (budget : Rational) (fields : List (Slice Rational))
    (y : Slice Rational) (reactions : List (Slice Rational)) (raw : RawMoments) (mode : BlockMode := .full) :=
  patch_curl.chain.verdict.adjoint_failure (fieldsOf fields) (topologyOf S mode) (chartsOf S mode)
    ⟨raw.numerators, raw.denominator⟩ y (fieldsOf reactions) budget

/-- The primal word verdict, including the caller's witness-shape rejection. -/
def primalVerdict (S : System) (budget : Rational) (fields : List (Slice Rational))
    (raw : RawMoments) (mode : BlockMode := .full) : Checked Bool :=
  if primalShapes S fields then projectPrimal (primalKernel S budget fields raw mode) else ret false

/-- The adjoint word verdict, including the caller's witness-shape rejection. -/
def adjointVerdict (S : System) (budget : Rational) (fields : List (Slice Rational))
    (y : Slice Rational) (reactions : List (Slice Rational)) (raw : RawMoments) (mode : BlockMode := .full) :
    Checked Bool :=
  if witnessShapes S fields y reactions then projectAdjoint (adjointKernel S budget fields y reactions raw mode)
  else ret false

end Max.CheckedRefinementVerdict
