import Navier.Grid3.RadauEndpointDivergence
import Navier.RadauEndpointTermsCapture.Funs

open Aeneas Aeneas.Std Result WP
open NavierArithmeticSource.reference.triple (Term)
open Navier.SourceProofs.Arithmetic.MomentumAssembly (tripleTerm)
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau.endpoint_divergence

set_option autoImplicit false

namespace Navier.RadauEndpointTermsCapture

noncomputable section

open Grid3 FaceTable RadauEndpointDivergence

abbrev StoredVec := alloc.vec.Vec NavierSource.F64

def sourceLayout (p : PreparedRadauTransport3) : Layout3 :=
  p.source.current.velocity.operator.grid.layout

structure FieldsFit (p : PreparedRadauTransport3) : Prop where
  source : p.source.current.velocity.values.val.length = (sourceLayout p).faces.val
  oneThird : p.receipt.one_third.velocity.values.val.length = (sourceLayout p).faces.val
  endpoint : p.candidate.velocity.values.val.length = (sourceLayout p).faces.val

private def sliceOf (v : StoredVec) : Slice NavierSource.F64 :=
  alloc.vec.Vec.deref v

private def sliceWord (v : Slice NavierSource.F64) (i : Nat) (inside : i < v.val.length) : U64 :=
  (v.val[i]'inside).bits

private def invWord (p : PreparedRadauTransport3) (axis : Fin 3) : U64 :=
  (p.source.current.velocity.operator.inverse_spacing.val[axis.val]'(by simp)).bits

private def frontFace (p : PreparedRadauTransport3) (a : AdmittedIntegerLayout (sourceLayout p))
    (cell : Cells (sourceLayout p)) (axis : Fin 3) : Faces (sourceLayout p) :=
  encode (sourceLayout p) a (axis, cell)

private def backFace (p : PreparedRadauTransport3) (a : AdmittedIntegerLayout (sourceLayout p))
    (cell : Cells (sourceLayout p)) (axis : Fin 3) : Faces (sourceLayout p) :=
  encode (sourceLayout p) a (axis, neighbor (sourceLayout p) a (axisOf axis) false cell)

def faceWords (p : PreparedRadauTransport3) (a : AdmittedIntegerLayout (sourceLayout p))
    (cell : Cells (sourceLayout p)) (v : StoredVec)
    (fits : v.val.length = (sourceLayout p).faces.val) : FaceWords where
  front axis := sliceWord (sliceOf v) (frontFace p a cell axis).val
    (by change _ < v.val.length; rw [fits]; exact (frontFace p a cell axis).isLt)
  back axis := sliceWord (sliceOf v) (backFace p a cell axis).val
    (by change _ < v.val.length; rw [fits]; exact (backFace p a cell axis).isLt)

def storedWords (p : PreparedRadauTransport3) (a : AdmittedIntegerLayout (sourceLayout p))
    (fit : FieldsFit p) (cell : Cells (sourceLayout p)) : Words where
  source := faceWords p a cell p.source.current.velocity.values fit.source
  oneThird := faceWords p a cell p.receipt.one_third.velocity.values fit.oneThird
  endpoint := faceWords p a cell p.candidate.velocity.values fit.endpoint
  inverseSpacing := invWord p
  timestep := p.receipt.timestep.bits

private theorem slice_read (v : Slice NavierSource.F64) (i : Usize)
    (inside : i.val < v.val.length) :
    Slice.index_usize v i = ok (v.val[i.val]'inside) := by
  obtain ⟨_, called, same⟩ := spec_imp_exists (Slice.index_usize_spec v i (by
    simpa only [Slice.length] using inside))
  simpa only [same] using called

private theorem face_terms_returns (v : StoredVec) (p : PreparedRadauTransport3)
    (a : AdmittedIntegerLayout (sourceLayout p)) (cell : Cells (sourceLayout p))
    (fits : v.val.length = (sourceLayout p).faces.val) (axis : Fin 3)
    (reciprocal coefficient : U64) (subtract : Bool) :
    face_terms (sliceOf v)
      (wordOfFin (sourceLayout p).faces (frontFace p a cell axis))
      (wordOfFin (sourceLayout p).faces (backFace p a cell axis))
      reciprocal coefficient subtract =
      ok (Array.make 2#usize [
        tripleTerm subtract coefficient reciprocal ((faceWords p a cell v fits).front axis),
        tripleTerm (!subtract) coefficient reciprocal ((faceWords p a cell v fits).back axis)]) := by
  have front := slice_read (sliceOf v) (wordOfFin (sourceLayout p).faces (frontFace p a cell axis)) (by
    change _ < v.val.length
    rw [wordOfFin_val, fits]
    exact (frontFace p a cell axis).isLt)
  have back := slice_read (sliceOf v) (wordOfFin (sourceLayout p).faces (backFace p a cell axis)) (by
    change _ < v.val.length
    rw [wordOfFin_val, fits]
    exact (backFace p a cell axis).isLt)
  cases subtract <;>
    simp [face_terms, front, back, bind_tc_ok, tripleTerm, faceWords, sliceWord, wordOfFin_val,
      NavierRadauEndpointTermsCapture.core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits]

private theorem index_source (grid : Layout3) (a : AdmittedIntegerLayout grid)
    (cell : Cells grid) (axisIndex : Fin 3) :
    Layout3.face_index grid (wordOfFin grid.cells cell) (axisOf axisIndex) =
      ok (some (wordOfFin grid.faces (encode grid a (axisIndex, cell)))) := by
  simpa only [FaceTable.tail, FaceTable.axis, decode_encode] using
    face_index_source grid a (encode grid a (axisIndex, cell))

private theorem axis_terms_returns (p : PreparedRadauTransport3)
    (a : AdmittedIntegerLayout (sourceLayout p)) (fit : FieldsFit p)
    (cell : Cells (sourceLayout p)) (axisIndex : Fin 3) :
    axis_terms p (wordOfFin (sourceLayout p).cells cell) (axisOf axisIndex) =
      ok (some (Array.make 6#usize (axisTerms (storedWords p a fit cell) axisIndex) (by simp [axisTerms]))) := by
  let grid := sourceLayout p
  let axis := axisOf axisIndex
  let opGrid := p.source.current.velocity.operator.grid
  have previous : NavierRadauEndpointTermsCapture.cartesian.grid3.Grid3.neighbor opGrid
      (wordOfFin grid.cells cell) axis false =
      ok (some (wordOfFin grid.cells (neighbor grid a axis false cell))) :=
    neighbor_source grid a axis false cell
  have front : NavierRadauEndpointTermsCapture.cartesian.grid3.Grid3.face_index opGrid
      (wordOfFin grid.cells cell) axis =
      ok (some (wordOfFin grid.faces (frontFace p a cell axisIndex))) :=
    index_source grid a cell axisIndex
  have back : NavierRadauEndpointTermsCapture.cartesian.grid3.Grid3.face_index opGrid
      (wordOfFin grid.cells (neighbor grid a axis false cell)) axis =
      ok (some (wordOfFin grid.faces (backFace p a cell axisIndex))) :=
    index_source grid a (neighbor grid a axis false cell) axisIndex
  obtain ⟨i, index, exact_index, inside⟩ := axis_index_spec axis
  obtain ⟨r, read, same⟩ := spec_imp_exists (Array.index_usize_spec
    p.source.current.velocity.operator.inverse_spacing i (by scalar_tac))
  have bits : r.bits = invWord p axisIndex := by
    have ia : i.val = axisIndex.val := by
      simpa only [axis, axisNumber_axisOf] using exact_index
    rw [same]
    simp only [invWord, ia]
  have source := face_terms_returns p.source.current.velocity.values p a cell fit.source axisIndex
    (invWord p axisIndex) 0x4010000000000000#u64 false
  have third := face_terms_returns p.receipt.one_third.velocity.values p a cell fit.oneThird axisIndex
    (invWord p axisIndex) 0x4022000000000000#u64 true
  have endpoint := face_terms_returns p.candidate.velocity.values p a cell fit.endpoint axisIndex
    (invWord p axisIndex) 0x4014000000000000#u64 false
  dsimp only [grid, axis, opGrid] at previous front back index
  simp only [sliceOf] at source third endpoint
  simp! only [axis_terms, NavierRadauEndpointTermsCapture.cartesian.grid3.Axis3.index,
    previous, front, back, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
    index, read, NavierRadauEndpointTermsCapture.core.f64.F64.to_bits,
    NavierSource.core.f64.F64.to_bits, bits,
    NavierRadauEndpointTermsCapture.alloc.vec.Vec.as_slice,
    source, third, endpoint]
  rfl

theorem invalid_selection_returns_none (p : PreparedRadauTransport3) (cell : Usize)
    (outside : (sourceLayout p).cells.val ≤ cell.val) : select_terms p cell = ok none := by
  have bounds : p.source.current.velocity.operator.grid.layout.cells ≤ cell := by
    change (sourceLayout p).cells ≤ cell
    scalar_tac
  simp only [select_terms, NavierRadauEndpointTermsCapture.cartesian.grid3.Grid3.cells,
    NavierRadauEndpointTermsCapture.cartesian.grid3.layout.Layout3.impl.cells, bind_tc_ok,
    if_pos bounds]

theorem selection_returns (p : PreparedRadauTransport3)
    (a : AdmittedIntegerLayout (sourceLayout p)) (fit : FieldsFit p)
    (cell : Cells (sourceLayout p)) :
    select_terms p (wordOfFin (sourceLayout p).cells cell) =
      ok (some (Array.make 18#usize (signedTerms (storedWords p a fit cell)) (by simp [signedTerms, axisTerms]))) := by
  have inside : ¬ p.source.current.velocity.operator.grid.layout.cells ≤
      wordOfFin (sourceLayout p).cells cell := by
    change ¬ (sourceLayout p).cells ≤ wordOfFin (sourceLayout p).cells cell
    have := cell.isLt
    have := wordOfFin_val (sourceLayout p).cells cell
    scalar_tac
  have x := axis_terms_returns p a fit cell 0
  have y := axis_terms_returns p a fit cell 1
  have z := axis_terms_returns p a fit cell 2
  change axis_terms p _ Axis3.X = _ at x
  change axis_terms p _ Axis3.Y = _ at y
  change axis_terms p _ Axis3.Z = _ at z
  simp! only [select_terms, NavierRadauEndpointTermsCapture.cartesian.grid3.Grid3.cells,
    NavierRadauEndpointTermsCapture.cartesian.grid3.layout.Layout3.impl.cells, bind_tc_ok,
    if_neg inside, x, y, z, core.option.Option.Insts.CoreOpsTry_traitTry.branch]
  rfl

end

end Navier.RadauEndpointTermsCapture

/-- info: 'Navier.RadauEndpointTermsCapture.invalid_selection_returns_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauEndpointTermsCapture.invalid_selection_returns_none

/-- info: 'Navier.RadauEndpointTermsCapture.selection_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauEndpointTermsCapture.selection_returns
