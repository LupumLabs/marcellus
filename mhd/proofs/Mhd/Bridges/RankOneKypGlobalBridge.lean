import Mhd.Frontiers.RankOneKypOpening
import Mhd.Bridges.RankOneKypWitnessAeneasBridge
import Mhd.Bridges.RankOneKypWideWitnessBridge

/-! The global obstruction applies to the exact values of both extracted witness checkers. -/

namespace Mhd.RankOneKypGlobalBridge

open RankOneKypOpening

open Generated.RankOneKypWitness.grid_witness.kernel RankOneKypWitnessAeneasBridge in
theorem audit_gt_227 {w : Witness} {audit : WitnessAudit}
    (h : verify_witness w = .ok (.Ok audit)) : 227 < ratioValue audit.objective := by
  obtain ⟨hf, _, he⟩ := verify_witness_sound h
  rw [he]
  exact cost_gt_227_of_strict hf

open Generated.RankOneKypWideWitness.grid_witness.kernel
  Generated.RankOneKypWideWitness.wide_witness.kernel RankOneKypWideWitness in
theorem wide_cost_gt_227 {w : Witness} (h : verify_witness w = .ok (.Ok ())) :
    227 < 32 * ratioValue w.w ^ 2 * ratioValue w.rho * (7 - 5 * ratioValue w.rho) :=
  cost_gt_227_of_strict (RankOneKypWideWitnessBridge.verify_witness_sound h)

open Generated.RankOneKypWitness.grid_witness.kernel RankOneKypWitnessAeneasBridge in
theorem audit_gt_220 {w : Witness} {audit : WitnessAudit}
    (h : verify_witness w = .ok (.Ok audit)) : 220 < ratioValue audit.objective := by
  exact lt_trans (by norm_num) (audit_gt_227 h)

open Generated.RankOneKypWideWitness.grid_witness.kernel
  Generated.RankOneKypWideWitness.wide_witness.kernel RankOneKypWideWitness in
theorem wide_cost_gt_220 {w : Witness} (h : verify_witness w = .ok (.Ok ())) :
    220 < 32 * ratioValue w.w ^ 2 * ratioValue w.rho * (7 - 5 * ratioValue w.rho) :=
  lt_trans (by norm_num) (wide_cost_gt_227 h)

open Generated.RankOneKypWitness.grid_witness.kernel RankOneKypWitnessAeneasBridge in
theorem audit_gt_200 {w : Witness} {audit : WitnessAudit}
    (h : verify_witness w = .ok (.Ok audit)) : 200 < ratioValue audit.objective := by
  exact lt_trans (by norm_num) (audit_gt_220 h)

open Generated.RankOneKypWideWitness.grid_witness.kernel
  Generated.RankOneKypWideWitness.wide_witness.kernel RankOneKypWideWitness in
theorem wide_cost_gt_200 {w : Witness} (h : verify_witness w = .ok (.Ok ())) :
    200 < 32 * ratioValue w.w ^ 2 * ratioValue w.rho * (7 - 5 * ratioValue w.rho) :=
  lt_trans (by norm_num) (wide_cost_gt_220 h)

end Mhd.RankOneKypGlobalBridge
