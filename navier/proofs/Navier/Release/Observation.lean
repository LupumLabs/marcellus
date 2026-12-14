import Navier.Release.Word
import Navier.Spatial.Observation

/-! Exact release residuals supply the physical observation radius with coefficient one. -/

namespace Navier.Release.WordSubject

open scoped NNReal

noncomputable section

def radius (subject : WordSubject) : ℝ≥0 :=
  ⟨(subject.residual : ℝ), by
    rw [subject.residual_denotes]
    exact Endpoint.distance_nonneg _ _⟩

theorem observation (subject : WordSubject) (constant : ℝ≥0) :
    subject.lattice.grid.ObservationBound constant
      (fun i => (Endpoint.decode (subject.candidate i).val : ℝ))
      ((subject.lattice.grid.barycentric subject.lattice.point).reset
        (subject.lattice.stockValue (SourceProofs.Word.magnitude subject.stock.val))
        (fun i => (Endpoint.decode (subject.source i).val : ℝ))) subject.radius := by
  apply Spatial.Grid.ObservationBound.of_amount
  change Endpoint.distance _ _ ≤ (subject.residual : ℝ)
  rw [subject.residual_denotes]
  exact le_rfl

theorem transported_observation (subject : WordSubject) (constant : ℝ≥0) (exposure : Transport.Exposure) :
    subject.lattice.grid.ObservationBound constant
      (exposure.flow subject.cells (fun i => (Endpoint.decode (subject.candidate i).val : ℝ)))
      (exposure.flow subject.cells ((subject.lattice.grid.barycentric subject.lattice.point).reset
        (subject.lattice.stockValue (SourceProofs.Word.magnitude subject.stock.val))
        (fun i => (Endpoint.decode (subject.source i).val : ℝ)))) subject.radius :=
  (subject.observation constant).transport exposure

end
end Navier.Release.WordSubject

/-- info: 'Navier.Release.WordSubject.radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.WordSubject.radius

/-- info: 'Navier.Release.WordSubject.observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.WordSubject.observation

/-- info: 'Navier.Release.WordSubject.transported_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.WordSubject.transported_observation
