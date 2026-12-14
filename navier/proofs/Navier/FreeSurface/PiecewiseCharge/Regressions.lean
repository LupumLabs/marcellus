import Navier.FreeSurface.PiecewiseCharge.History
import Navier.FreeSurface.PiecewiseCharge.EndpointEnergy
import Navier.FreeSurface.PiecewiseCharge.TestAdapters
import Navier.FreeSurface.PiecewiseCharge.Interfaces
import Navier.FreeSurface.PiecewiseCharge.MomentBridge

/-! Exact controls for the sign, temporal-value and semantic-clock boundaries.
These mathematical controls do not stand in for source/native qualification.
-/

namespace Navier.FreeSurface.PiecewiseCharge.Regressions

open TensorCell

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

def controlCell : CellData where
  parameters := fun _ => 1
  duration := 1/10
  states := fun _ => ⟨fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ => 0⟩
  dual := fun _ => ⟨fun _ _ _ => 0,fun _ _ _ => 0⟩
  endpointLoad := fun _ _ j p => if j=1 then (if p=0 then 1 else 2) else 0

theorem longitudinal_opposite_phase_signs :
    controlCell.longitudinal 0 0 0=-2 ∧ controlCell.longitudinal 0 1 0=1 := by
  norm_num [CellData.longitudinal,controlCell,parameterScales,waveX,waveY,otherPhase]

theorem transverse_wave_cross_sign :
    ({controlCell with endpointLoad := fun _ _ j _ => if j=1 then 3 else if j=2 then 5 else 0}
      : CellData).transverseLoad 2 0 0=-1 := by
  norm_num [CellData.transverseLoad,controlCell,waveX,waveY,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,show (2 : Fin 3)≠1 by decide]

theorem original_duration_rate :
    scalarCurve (scalarRatePowers (1/10) (scalarPowers ![0,1/3,1])) (2/7)=10 := by
  norm_num [scalarCurve,scalarRatePowers,scalarPowers,interpolate,powerValue,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem temporal_packets_are_values :
    scalarPowers ![0,1,0]=![0,9/2,-9/2] := by
  norm_num [scalarPowers,interpolate,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem nonconstant_dual_time_square : scalarTimeMoment (scalarPowers ![0,1,0])=27/40 := by
  norm_num [scalarTimeMoment,scalarPowers,interpolate,Fin.sum_univ_succ,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem signed_cross_terms_retained :
    scalarTimeMoment ![1,1,0]=7/3 ∧ scalarTimeMoment ![1,1,0]≠1+1/3 := by
  norm_num [scalarTimeMoment,Fin.sum_univ_succ]

def originalTenth : ℚ := 3602879701896397/36028797018963968
def recordedThreeTenths : ℚ := 5404319552844595/18014398509481984

theorem original_duration_accumulation_is_not_rounded_clock :
    (3 : ℚ)*originalTenth-recordedThreeTenths=1/36028797018963968 ∧
      (3 : ℚ)*originalTenth≠recordedThreeTenths := by
  norm_num [originalTenth,recordedThreeTenths]

theorem physical_half_recurrence_control :
    EnergyHistory.radiusStep 0 16 8 1=4 := by
  norm_num [EnergyHistory.radiusStep]

end
end Navier.FreeSurface.PiecewiseCharge.Regressions
