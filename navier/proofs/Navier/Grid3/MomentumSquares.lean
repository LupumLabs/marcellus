import Navier.Grid3.MomentumMeaning
import Navier.Arithmetic.RowSquares

/-!
Exact unweighted squared momentum for a supplied returned accumulator and its
declared native face trace. Native traversal and captured-word correspondence
remain explicit premises for one common prepared-field interpretation.
-/

open Aeneas Aeneas.Std Result Finset NavierArithmeticSource
open Navier.SourceProofs.Arithmetic
open NavierArithmeticSource.reference.momentum
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.grid3.layout
open NavierGrid3Source.cartesian.grid3.stencil
open scoped NNReal

set_option autoImplicit false
set_option warningAsError true
set_option exponentiation.threshold 8192
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace Navier.Grid3.MomentumSquares

noncomputable section

open FaceTable MomentumMeaning

/-- Actual source calls and declared captured fields for one visited face. -/
def SourceFaceRow (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (tau : ℝ)
    (old u force : Faces grid → ℝ) (p : Cells grid → ℝ)
    (face : Faces grid) (row : reference.triple.Row) : Prop :=
  ∃ (stencil : MomentumStencil3) (words : MomentumWords)
    (terms : Std.Array reference.triple.Term 17#usize),
    MomentumStencil3.new grid (wordOfFin grid.faces face) = ok (some stencil) ∧
    MomentumWords.terms words = ok terms ∧
    reference.triple.evaluate terms.to_slice = ok (.Ok row) ∧
    CapturedFields grid admitted face words c rate tau old u force p

/-- Evaluator success supplies row validity and its exact scaled momentum. -/
theorem source_face_spec (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (tau : ℝ)
    (old u force : Faces grid → ℝ) (p : Cells grid → ℝ)
    (face : Faces grid) (row : reference.triple.Row)
    (source : SourceFaceRow grid admitted c rate tau old u force p face row) :
    RowSquares.RowValid row ∧
      (RowSquares.rowValue row : ℝ) = Semantics.PeriodicStokesResidual.scaledMomentum
        (Viscosity.model grid admitted rate) (FaceTable.model grid admitted c)
        tau old u force p face := by
  obtain ⟨stencil, words, terms, constructed, assembled, evaluated, capture⟩ := source
  have valid := RowSquares.evaluated_valid terms.to_slice row evaluated
  have momentum := (source_momentum grid admitted face stencil constructed words c rate tau
    old u force p capture terms assembled row evaluated).2
  have rational := congrArg (fun value : ℚ => (value : ℝ))
    (TripleRow.successful_rational row.terms row valid)
  exact ⟨valid, rational.symm.trans momentum⟩

private theorem rational_sum_real (values : List ℚ) :
    ((values.sum : ℚ) : ℝ) = (values.map (fun value : ℚ => (value : ℝ))).sum := by
  induction values with
  | nil => simp only [List.sum_nil, List.map_nil, Rat.cast_zero]
  | cons value values prior =>
    simp only [List.sum_cons, List.map_cons, Rat.cast_add, prior]

/-- Canonical face IDs prove complete coverage of the supplied actual prefix. -/
theorem complete_momentum_squares (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (tau : ℝ)
    (old u force : Faces grid → ℝ) (p : Cells grid → ℝ)
    (limit : Std.U64) (visits : List (Faces grid × reference.triple.Row))
    (acc : reference.squares.RowSquares) (limit_eq : limit.val = grid.faces.val)
    (canonical : visits.map Prod.fst = List.ofFn (fun face : Faces grid => face))
    (history : RowSquares.Reachable limit (visits.map Prod.snd) acc)
    (source : ∀ visit ∈ visits,
      SourceFaceRow grid admitted c rate tau old u force p visit.1 visit.2) :
    acc.limit = limit ∧ acc.count.val = grid.faces.val ∧ acc.limit.val = grid.faces.val ∧
      (denote acc.numerator : ℝ) / 2 ^ 6444 =
        ∑ face : Faces grid,
          (Semantics.PeriodicStokesResidual.scaledMomentum
            (Viscosity.model grid admitted rate) (FaceTable.model grid admitted c)
            tau old u force p face) ^ 2 := by
  have exact_prefix := RowSquares.reachable_exact limit (visits.map Prod.snd) acc history
  have complete : visits.length = grid.faces.val := by
    have lengths := congrArg List.length canonical
    simpa only [List.length_map, List.length_ofFn] using lengths
  have count : acc.count.val = grid.faces.val := by
    rw [exact_prefix.2.1, List.length_map, complete]
  have lattice := (RowSquares.reachable_lattice limit (visits.map Prod.snd) acc history).2
  have cast_lattice := congrArg (fun value : ℚ => (value : ℝ)) lattice
  rw [rational_sum_real] at cast_lattice
  push_cast at cast_lattice
  have real_lattice : (denote acc.numerator : ℝ) / 2 ^ 6444 =
      (visits.map (fun visit => (RowSquares.rowValue visit.2 : ℝ) ^ 2)).sum := by
    simpa only [List.map_map, Function.comp_def, Rat.cast_pow] using cast_lattice
  let residual : Faces grid → ℝ := Semantics.PeriodicStokesResidual.scaledMomentum
    (Viscosity.model grid admitted rate) (FaceTable.model grid admitted c) tau old u force p
  have exact_rows : visits.map (fun visit => (RowSquares.rowValue visit.2 : ℝ) ^ 2) =
      visits.map (fun visit => residual visit.1 ^ 2) := by
    apply List.map_congr_left
    intro visit inside
    exact congrArg (fun value : ℝ => value ^ 2)
      (source_face_spec grid admitted c rate tau old u force p visit.1 visit.2 (source visit inside)).2
  have all_faces : (visits.map (fun visit => residual visit.1 ^ 2)).sum =
      ∑ face : Faces grid, residual face ^ 2 := by
    have reordered := congrArg
      (fun faces : List (Faces grid) => (faces.map (fun face => residual face ^ 2)).sum) canonical
    simpa only [List.map_map, List.map_ofFn, List.sum_ofFn, Function.comp_def] using reordered
  refine ⟨exact_prefix.1, count, by rw [exact_prefix.1, limit_eq], ?_⟩
  rw [exact_rows] at real_lattice
  exact real_lattice.trans all_faces

end
end Navier.Grid3.MomentumSquares

/-- info: 'Navier.Grid3.MomentumSquares.SourceFaceRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumSquares.SourceFaceRow

/-- info: 'Navier.Grid3.MomentumSquares.source_face_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumSquares.source_face_spec

/-- info: 'Navier.Grid3.MomentumSquares.complete_momentum_squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.MomentumSquares.complete_momentum_squares
