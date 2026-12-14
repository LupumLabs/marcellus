import Navier.JunctionSource.Soundness
import Navier.JunctionContinuation.NamedTrace

namespace Navier.JunctionSource

open NavierJunctionSource
open Navier.JunctionContinuation

variable {rates : EdgeRates} {square : Square} {sectors : EdgeSectors}

/-- Every named trajectory from this contact starts in exactly one sector
retained by the Rust checker and follows that sector's affine solution. -/
theorem checked_germ (enclosed : SquareEnclosed rates square)
    (accepted : check_edge rates = .ok (some sectors)) (potential : square.PotentialCompatible)
    {y z : ℝ → ℝ} {duration : ℝ} (path : NamedTrace square y z duration) :
    ∃! s : Sector, enters sectors s = true ∧ square.OpenGerm s y z duration := by
  obtain ⟨nonzero, membership⟩ := check_edge_sound_complete enclosed accepted
  simpa only [membership] using path.germ nonzero potential

/-- Each retained sector is realized for positive time in the local affine
model. Continuation up to a subsequent physical guard needs its own proof. -/
theorem checked_sector_iff_realizable (enclosed : SquareEnclosed rates square)
    (accepted : check_edge rates = .ok (some sectors)) (s : Sector)
    {duration : ℝ} (positive : 0 < duration) :
    enters sectors s = true ↔ ∃ y z : ℝ → ℝ,
      NamedTrace square y z duration ∧ square.OpenGerm s y z duration := by
  rw [(check_edge_sound_complete enclosed accepted).2 s]
  constructor
  · intro inward
    refine ⟨_, _, Square.namedTrace_of_strictInward inward positive,
      duration, ⟨positive, le_rfl⟩, ?_, fun _ _ => ⟨rfl, rfl⟩⟩
    intro t ht
    exact ⟨directed_evolve_pos (by simpa using inward.1) ht.1,
      directed_evolve_pos (by simpa using inward.2) ht.1⟩
  · rintro ⟨_, _, _, germ⟩
    exact germ.strictInward

end Navier.JunctionSource
