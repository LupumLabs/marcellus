import Mhd.Bridges.RankOneKypMomentSeparator
import Mhd.Bridges.RankOneKypMomentMargin

/-! A single normalized constant suffices on the entire pilot. -/

namespace Mhd.RankOneKypMomentCover.Separator

open Aeneas Aeneas.Std
open Mhd.Generated.RankOneKypMomentCover.moment_cover.kernel
open Mhd.Certificates.PositiveDefinite Bernstein

def pilot : Cell := ⟨⟨193152#u32,195840#u32⟩,⟨57600#u32,72960#u32⟩⟩
def constantRows := scale 100000000 constant
def constantShift := 1367 * 10000028884

theorem constant_checks :
    ∀ i j, check (coeff pilot (Sparse.shifted constantRows constantShift) i j) = true := by
  decide +kernel

theorem constant_covered (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Covered E .Pilot :=
  ⟨pilot, rfl, Replay.excludes (rows := constantRows) (margin := constantShift)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Sparse.shifted_eval constantRows constantShift) constant_checks⟩

end Mhd.RankOneKypMomentCover.Separator
