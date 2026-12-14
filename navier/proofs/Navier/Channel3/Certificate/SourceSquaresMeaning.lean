import Navier.Channel3.Certificate.SourceSquaresTrace

/-! The completed owner prefix denotes every actual stored-word stage row,
and, under the existing host domain, sixteen times the sum of squares of the
original scaled stage residual. No normalization, square root or norm bound. -/

open Aeneas Aeneas.Std Result Finset
open Navier.SourceProofs.Arithmetic
open Navier.Channel3.Certificate.SourceSquaresBridge
open Navier.Channel3.Certificate.SourceSquaresPrefix

namespace Navier.Channel3.Certificate.SourceSquaresMeaning

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 20000

noncomputable section

/-- This function reads the actual source call; no row value is supplied.
The default branch is irrelevant to every visit in an owner prefix. -/
def sourceRowQ (prepared : Prepared) (stage face : Usize) : ℚ :=
  match SourceHost.call prepared stage face with
  | .ok (some row) => SourceRows.rowQ row.terms
  | _ => 0

def faceWord (prepared : Prepared) (face : Fin (faceCount prepared)) : Usize :=
  FaceTable.wordOfFin prepared.state.current.pair.velocity.operator.layout.faces face

theorem faceWord_val (prepared : Prepared) (face : Fin (faceCount prepared)) :
    (faceWord prepared face).val = face.val := FaceTable.wordOfFin_val _ _

theorem visit_value (prepared : Prepared) (stage : Usize) (visit : Visit)
    (valid : ValidVisit prepared stage visit) :
    QuarticSquares.rowValue visit.row = sourceRowQ prepared stage visit.face := by
  have retained := (QuarticRow.successful_exact (converted visit.captured) visit.row valid.2).2.1
  simp only [QuarticSquares.rowValue, retained, rational_row, sourceRowQ, valid.1]

theorem canonical_words (prepared : Prepared) (visits : List Visit)
    (canonical : Canonical visits) (length : visits.length = faceCount prepared) :
    visits.map Visit.face = List.ofFn (faceWord prepared) := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_ofFn, length]
  · intro index in_visits in_faces
    have inside : index < visits.length := by simpa only [List.length_map] using in_visits
    have index_value : (visits[index]'inside).face.val = index := by
      calc
        _ = (visits.map (fun visit => visit.face.val))[index]'(by simpa using inside) := by simp
        _ = (List.range visits.length)[index]'(by simpa using inside) :=
          List.getElem_of_eq canonical (by simpa using inside)
        _ = index := by simp
    simp only [List.getElem_map, List.getElem_ofFn]
    apply UScalar.eq_of_val_eq
    rw [faceWord_val]
    exact index_value

/-- Coverage is derived from the source-owned cursor and the actual completion
test; no declared face list or supplied residual trace is an input. -/
theorem complete_raw_squares (prepared : Prepared) (stage : Usize) (sum : Sum)
    (prior : OwnerPrefix prepared stage sum) (finished : Core.complete sum = ok true) :
    (denote sum.numerator : ℚ) / 2 ^ 8592 =
      ∑ face : Fin (faceCount prepared), sourceRowQ prepared stage (faceWord prepared face) ^ 2 := by
  obtain ⟨visits, history, canonical, valid⟩ := prior.visits
  have count := complete_count prepared stage sum prior finished
  have exact_prior := QuarticSquares.reachable_exact sum.limit (visits.map Visit.row) sum history
  have length : visits.length = faceCount prepared := by
    have visited : sum.count.val = visits.length := by simpa only [List.length_map] using exact_prior.2.1
    exact visited.symm.trans count
  have lattice := (QuarticSquares.reachable_lattice sum.limit (visits.map Visit.row) sum history).2
  simp only [List.map_map, Function.comp_def] at lattice
  have exact_rows : visits.map (fun visit => QuarticSquares.rowValue visit.row ^ 2) =
      visits.map (fun visit => sourceRowQ prepared stage visit.face ^ 2) := by
    apply List.map_congr_left
    intro visit inside
    rw [visit_value prepared stage visit (valid visit inside)]
  rw [exact_rows] at lattice
  have words := canonical_words prepared visits canonical length
  have all_faces := congrArg
    (fun faces : List Usize => (faces.map (fun face => sourceRowQ prepared stage face ^ 2)).sum) words
  simp only [List.map_map, Function.comp_def, List.map_ofFn, List.sum_ofFn] at all_faces
  exact lattice.trans all_faces

private theorem first_source_unique (prepared : Prepared)
    (first second : NavierChannel3AccuracySource.cartesian.channel3.ChannelPair3)
    (first_source : SourceHost.firstSource prepared first)
    (second_source : SourceHost.firstSource prepared second) : first = second := by
  cases forcing : prepared.receipt.forcing <;>
    simp only [SourceHost.firstSource, forcing] at first_source second_source
  · exact first_source.trans second_source.symm
  · exact Option.some.inj (first_source.symm.trans second_source)

def originalScaled (prepared : Prepared) (admitted : AdmittedIntegerLayout (SourceHost.grid prepared))
    (selected : SourceHost.Selection) (domain : SourceHost.Domain prepared selected.first)
    (stage : Fin (StageAlgebra.count (SourceTemporal.method (SourceHost.method prepared))))
    (face : FaceTable.Faces (SourceHost.grid prepared)) : ℝ :=
  StageResidual.scaledResidual (SourceTemporal.method (SourceHost.method prepared))
    (SourceHost.grid prepared) admitted
    (SourceHost.coefficients prepared.state.current.pair.velocity.operator.inverse domain.inverseNonnegative)
    (SourceHost.coefficients prepared.state.current.pair.velocity.operator.rates domain.ratesNonnegative)
    (SourceRows.wordQ prepared.receipt.timestep.bits : ℝ)
    (SourceHost.faceReal (SourceHost.grid prepared)
      (alloc.vec.Vec.deref prepared.state.current.pair.velocity.values) domain.old)
    (SourceHost.forceStages prepared selected.first domain.toStageShapes)
    (SourceHost.velocityStages prepared selected.first domain.toStageShapes)
    (SourceHost.pressureStages prepared selected.first domain.toStageShapes) stage face

theorem source_row_scaled (prepared : Prepared) (admitted : AdmittedIntegerLayout (SourceHost.grid prepared))
    (stage : Fin (StageAlgebra.count (SourceTemporal.method (SourceHost.method prepared))))
    (selected : SourceHost.Selection)
    (chosen : SourceHost.selection prepared (SourceTemporal.stageWord (SourceHost.method prepared) stage) = some selected)
    (domain : SourceHost.Domain prepared selected.first) (face : FaceTable.Faces (SourceHost.grid prepared)) :
    (sourceRowQ prepared (SourceTemporal.stageWord (SourceHost.method prepared) stage) (faceWord prepared face) : ℝ) =
      4 * originalScaled prepared admitted selected domain stage face := by
  have first := (SourceHost.selection_contacts prepared stage selected chosen).1
  have shaped := SourceHost.selection_shapes prepared stage selected chosen domain.toStageShapes
  obtain ⟨captured, actual⟩ := SourceHost.ordinary_success prepared admitted stage face selected chosen shaped
  have native_face : faceWord prepared face = FaceTable.wordOfFin (SourceHost.grid prepared).faces face := by
    apply UScalar.eq_of_val_eq
    rw [faceWord_val, FaceTable.wordOfFin_val]
  have native_call := actual
  rw [← native_face] at native_call
  have domain_all : ∀ other, SourceHost.firstSource prepared other → SourceHost.Domain prepared other := by
    intro other original
    have same := first_source_unique prepared other selected.first original first
    subst other
    exact domain
  obtain ⟨observed_stage, observed_face, observed_selection, observed_domain, stage_same, face_same,
    selected_same, _, meaning⟩ := SourceHost.successful_scaledResidual prepared admitted _ _ captured actual domain_all
  have same_stage : observed_stage = stage := Fin.ext (by
    have value := congrArg UScalar.val stage_same
    simpa only [SourceTemporal.stageWord_val] using value.symm)
  subst observed_stage
  have same_face : observed_face = face := Fin.ext (by
    have value := congrArg UScalar.val face_same
    simpa only [FaceTable.wordOfFin_val] using value.symm)
  subst observed_face
  have same_selection : observed_selection = selected := Option.some.inj (selected_same.symm.trans chosen)
  subst observed_selection
  have same_domain : observed_domain = domain := Subsingleton.elim _ _
  subst observed_domain
  simpa only [sourceRowQ, native_call, originalScaled] using meaning

/-- The exact unweighted original scaled residual sum. In particular, no
division by sigma*dt is hidden in this consumer. -/
theorem complete_scaled_squares (prepared : Prepared) (admitted : AdmittedIntegerLayout (SourceHost.grid prepared))
    (stage : Fin (StageAlgebra.count (SourceTemporal.method (SourceHost.method prepared))))
    (selected : SourceHost.Selection)
    (chosen : SourceHost.selection prepared (SourceTemporal.stageWord (SourceHost.method prepared) stage) = some selected)
    (domain : SourceHost.Domain prepared selected.first) (sum : Sum)
    (prior : OwnerPrefix prepared (SourceTemporal.stageWord (SourceHost.method prepared) stage) sum)
    (finished : Core.complete sum = ok true) :
    (denote sum.numerator : ℝ) / 2 ^ 8592 =
      16 * ∑ face : FaceTable.Faces (SourceHost.grid prepared),
        originalScaled prepared admitted selected domain stage face ^ 2 := by
  have rational := complete_raw_squares prepared _ sum prior finished
  have real_value := congrArg (fun number : ℚ => (number : ℝ)) rational
  push_cast at real_value
  rw [real_value]
  calc
    _ = ∑ face : FaceTable.Faces (SourceHost.grid prepared),
        (4 * originalScaled prepared admitted selected domain stage face) ^ 2 := by
      apply Finset.sum_congr rfl
      intro face _
      rw [source_row_scaled prepared admitted stage selected chosen domain face]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro face _
      ring

end
end Navier.Channel3.Certificate.SourceSquaresMeaning
