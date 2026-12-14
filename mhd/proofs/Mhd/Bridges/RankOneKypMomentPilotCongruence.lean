import Mhd.Bridges.RankOneKypMomentPilotData
import Mhd.Certificates.Congruence

/-! Apply the same weighted congruence certificate to every pilot coefficient. -/

namespace Mhd.RankOneKypMomentCover.Pilot

open Mhd.Certificates.Congruence
open Bernstein

/-- Common triangular basis for all coefficients of the first pilot leaf. -/
def pilotP : Mat 8 :=
  ![![68, 0, 21, 134, 151, 240, -442, -99],
    ![0, 43, 84, 9, 44, 87, -153, -69],
    ![0, 0, 114, 13, 60, 119, -190, -15],
    ![0, 0, 0, 128, 109, 124, -255, -87],
    ![0, 0, 0, 0, 126, 42, -108, -21],
    ![0, 0, 0, 0, 0, 119, -136, -36],
    ![0, 0, 0, 0, 0, 0, 91, -1],
    ![0, 0, 0, 0, 0, 0, 0, 116]]

def pilotD : Fin 8 → ℤ := ![7, 4, 15, 17, 17, 15, 25, 12]

theorem pilot_valid : valid pilotP pilotD = true := by decide +kernel

theorem pilot_dominates : ∀ i j, dominates pilotP pilotD (coeff cell table i j) = true := by
  decide +kernel

theorem pilot_check (i : Fin 7) (j : Fin 3) :
    Mhd.Certificates.PositiveDefinite.check (coeff cell table i j) = true :=
  sound pilot_valid (pilot_dominates i j)

end Mhd.RankOneKypMomentCover.Pilot
