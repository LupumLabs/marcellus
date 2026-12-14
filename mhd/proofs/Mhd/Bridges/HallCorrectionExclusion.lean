import Mhd.Bridges.HallCorrection
import Mhd.Hall.HallPlanarPair

/-! Every trial on the two-branch family defeats at least one scalar check or premise. -/

namespace Mhd.HallCorrection

open Mhd.Generated.HallCorrection HallMidpoint NativeHallGuide
open HallGuideCovariance (exactSector)
open HallPlanarPair

theorem planar_exclusion {n : ℕ} (hn : 13 ≤ n) {d t : ℝ} (hd : 0 < d) (ht : 0 < t)
    (G : ℝ) {c : Density (Site n)} {X : AddGroupNorm (exactSector (grid n d hd))}
    {R : Module.End ℝ (exactSector (grid n d hd))} {α η ε b σ EX : ℝ} {w : Bounds}
    (cert : CorrectionBounds (grid n d hd) (fun _ ↦ 1) (guide G) (2*t)
      (start n d t) c X R α η ε b σ EX)
    (covers : Outward w (2*t) α η ε b σ) :
    check w ≠ Aeneas.Std.Result.ok (.Ok ()) := by
  intro run
  obtain ⟨_, _, _, hu⟩ := endpoint cert covers run
  exact endpoint_ne hn hd ht G ((hu _ (endpoint_root hn hd ht G true)).trans
    (hu _ (endpoint_root hn hd ht G false)).symm)

end Mhd.HallCorrection
