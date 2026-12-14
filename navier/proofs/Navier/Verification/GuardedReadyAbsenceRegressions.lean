import Navier.Verification.GuardedReadyAbsence

/-! Original occurrence thresholds and declared-only whole-interval coverage. -/

namespace Navier.Verification.GuardedReadyAbsenceRegressions

open Aeneas Aeneas.Std Result NavierEpisodeProducerSource
open hybrid.reference_episode hybrid.reference_episode.guarded
open Navier.SourceProofs.Arithmetic
open Navier.Verification.GuardedContinuationInvariant
open Navier.Verification.OwnedManifest
open Navier.Verification.GuardedReadyAbsence

set_option autoImplicit false
set_option exponentiation.threshold 16384
set_option maxRecDepth 8192

theorem prospective_radius_does_not_replace_incoming (staged : StagedEpisodeDelay) (manifest : Manifest)
    (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared)
    (different : staged.source.radius ≠ staged.snapshot.radius) :
    ready.saved.execution.bound.inherited ≠ staged.snapshot.radius := by
  rw [(ready_inherited_source_radius staged manifest prepared ready).2]
  exact different

theorem duplicate_cells_keep_both_thresholds (staged : StagedEpisodeDelay) (manifest : Manifest)
    (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared)
    (coherent : PolygonConstruction.CoherentSlabs (analysisInput staged manifest prepared ready))
    (duration : Duration.Valid staged.prepared.assessment.duration)
    (first second : Nat) (first_inside : first < manifest.count.val) (second_inside : second < manifest.count.val)
    (same_cell : (boundaryAt manifest first).cell.val = (boundaryAt manifest second).cell.val) :
    ∃ cell : Fin (analysisRing staged manifest prepared ready).cells,
      cell.val = (boundaryAt manifest first).cell.val ∧
      ∀ initial : Navier.Endpoint.State (analysisRing staged manifest prepared ready),
        Navier.Endpoint.distance (sourceState staged manifest prepared ready) initial ≤
          (PolygonMeaning.amountRadius staged.source.radius : ℝ) →
        ∀ time ∈ Set.Icc 0 (preparedDuration prepared),
          (analysisRing staged manifest prepared ready).endpoint time initial cell <
            min (PolygonCellGuard.wordValue (boundaryAt manifest first).threshold.bits)
              (PolygonCellGuard.wordValue (boundaryAt manifest second).threshold.bits) := by
  have checked := ready_declared_manifest_below staged manifest prepared ready coherent duration
  obtain ⟨first_cell, first_original, first_below⟩ := checked first first_inside
  obtain ⟨second_cell, second_original, second_below⟩ := checked second second_inside
  have cells : first_cell = second_cell := Fin.ext (first_original.trans (same_cell.trans second_original.symm))
  rw [← cells] at second_below
  refine ⟨first_cell, first_original, ?_⟩
  intro initial initialBound time within
  exact (lt_min_iff).2 ⟨first_below initial initialBound time within, second_below initial initialBound time within⟩

/-- A large unlisted cell is compatible with separation of the listed occurrences. -/
theorem unlisted_cell_is_not_covered (staged : StagedEpisodeDelay) (manifest : Manifest)
    (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared)
    (coherent : PolygonConstruction.CoherentSlabs (analysisInput staged manifest prepared ready))
    (duration : Duration.Valid staged.prepared.assessment.duration)
    (cell : Fin (analysisRing staged manifest prepared ready).cells) (threshold : ℝ)
    (unlisted : ∀ entry, entry < manifest.count.val → cell.val ≠ (boundaryAt manifest entry).cell.val)
    (above : threshold < sourceState staged manifest prepared ready cell) :
    DeclaredBelow staged manifest prepared ready ∧
      (∀ entry, entry < manifest.count.val → cell.val ≠ (boundaryAt manifest entry).cell.val) ∧
      threshold < (analysisRing staged manifest prepared ready).endpoint 0
        (sourceState staged manifest prepared ready) cell := by
  refine ⟨ready_declared_manifest_below staged manifest prepared ready coherent duration, unlisted, ?_⟩
  rw [Navier.Endpoint.Ring.endpoint_zero]
  exact above

theorem original_interval_includes_both_cuts (staged : StagedEpisodeDelay) (manifest : Manifest)
    (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared)
    (coherent : PolygonConstruction.CoherentSlabs (analysisInput staged manifest prepared ready))
    (duration : Duration.Valid staged.prepared.assessment.duration)
    (entry : Nat) (inside : entry < manifest.count.val) :
    ∃ cell : Fin (analysisRing staged manifest prepared ready).cells,
      cell.val = (boundaryAt manifest entry).cell.val ∧
      ∀ initial : Navier.Endpoint.State (analysisRing staged manifest prepared ready),
        Navier.Endpoint.distance (sourceState staged manifest prepared ready) initial ≤
          (PolygonMeaning.amountRadius staged.source.radius : ℝ) →
        (analysisRing staged manifest prepared ready).endpoint 0 initial cell <
            PolygonCellGuard.wordValue (boundaryAt manifest entry).threshold.bits ∧
          (analysisRing staged manifest prepared ready).endpoint (preparedDuration prepared) initial cell <
            PolygonCellGuard.wordValue (boundaryAt manifest entry).threshold.bits := by
  obtain ⟨cell, original, below⟩ :=
    ready_declared_manifest_below staged manifest prepared ready coherent duration entry inside
  refine ⟨cell, original, ?_⟩
  intro initial initialBound
  have nonnegative : 0 ≤ preparedDuration prepared := by unfold preparedDuration; positivity
  exact ⟨below initial initialBound 0 ⟨le_refl _, nonnegative⟩,
    below initial initialBound (preparedDuration prepared) ⟨nonnegative, le_refl _⟩⟩

end Navier.Verification.GuardedReadyAbsenceRegressions

/-- info: 'Navier.Verification.GuardedReadyAbsenceRegressions.prospective_radius_does_not_replace_incoming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyAbsenceRegressions.prospective_radius_does_not_replace_incoming
/-- info: 'Navier.Verification.GuardedReadyAbsenceRegressions.duplicate_cells_keep_both_thresholds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyAbsenceRegressions.duplicate_cells_keep_both_thresholds
/-- info: 'Navier.Verification.GuardedReadyAbsenceRegressions.unlisted_cell_is_not_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyAbsenceRegressions.unlisted_cell_is_not_covered
/-- info: 'Navier.Verification.GuardedReadyAbsenceRegressions.original_interval_includes_both_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyAbsenceRegressions.original_interval_includes_both_cuts
