import Mhd.Frontiers.RankOneKypEqualSpeed
import Mhd.Bridges.RankOneKypWitnessAeneasBridge
import Mhd.Bridges.RankOneKypWideWitnessBridge

/-! The two extracted strict checkers certify a first speed above the collision. -/

namespace Mhd.RankOneKypEqualSpeedBridge

open Aeneas Aeneas.Std Result RankOneKypCollisionBase RankOneKypQuartic

section Grid

open Mhd.Generated.RankOneKypWitness.grid_witness.kernel
open RankOneKypWitnessAeneasBridge

theorem grid_speed (r : Root) {w : Witness} {audit : WitnessAudit}
    (h : verify_witness w = ok (.Ok audit)) : r.W < ratioValue w.w :=
  speed_gt_of_strict r (verify_witness_sound h).1

end Grid

section Wide

open Mhd.Generated.RankOneKypWideWitness.grid_witness.kernel
open Mhd.Generated.RankOneKypWideWitness.wide_witness.kernel
open RankOneKypWideWitness RankOneKypWideWitnessBridge

theorem wide_speed (r : Root) {w : Witness}
    (h : verify_witness w = ok (.Ok ())) : r.W < ratioValue w.w :=
  speed_gt_of_strict r (verify_witness_sound h)

end Wide
end Mhd.RankOneKypEqualSpeedBridge
