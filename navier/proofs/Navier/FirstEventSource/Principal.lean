import Navier.FirstEventSource.Soundness
import Navier.Tunnel.FirstEvent.EmptyCorridor

/-! Source-checked first-event fixture with positions in metres and times in seconds. -/

namespace Navier.FirstEventSource

open Aeneas.Std NavierFirstEventSource
open Navier.Tunnel.FirstEvent

/-- Each position word is one ten-thousandth of a metre. The common time denominator
is divisible by both denominators of the certified finish bracket. -/
def principal : FirstEventInput where
  x := ⟨145#i64, 100#i64, 3800#i64, 19950#i64, 20050#i64⟩
  y := ⟨(-178)#i64, (-250)#i64, 100#i64, 950#i64, 1050#i64⟩
  z := ⟨615#i64, 500#i64, 730#i64, (-50)#i64, 50#i64⟩
  finish := 3705#i64
  gate_lower := (-40)#i64
  gate_upper := 40#i64
  time_denominator := 799995#i64
  earliest_tick := 142044#i64
  latest_tick := 142756#i64
  horizon_tick := 319998#i64

theorem principal_accepted : check_first_event principal = .ok (.Ok .GateHit) := by rfl

theorem principal_decoded : decode (1 / 10000) principal = EmptyCorridor.certificate := by
  unfold decode EmptyCorridor.certificate
  congr 1
  all_goals try (congr 1 <;> funext i <;> cases i)
  all_goals norm_num [principal, sourceAxis, decodeWord, decodeTime, Point.xyz, IScalar.ofInt_val_eq]

theorem principal_first_finish (q : StoppedPath EmptyCorridor.geometry EmptyCorridor.certificate) :
    FirstFinish EmptyCorridor.geometry EmptyCorridor.certificate q.path .gateHit q.path.endTime := by
  have checked := check_first_event_stopping_time (g := EmptyCorridor.geometry) (unit := 1 / 10000)
    (by norm_num) principal_accepted
  rw [principal_decoded] at checked
  exact checked EmptyCorridor.coverage q

theorem principal_nonempty :
    Nonempty (StoppedPath EmptyCorridor.geometry EmptyCorridor.certificate) := EmptyCorridor.nonempty

theorem principal_reference_first_finish :
    FirstFinish EmptyCorridor.geometry EmptyCorridor.certificate EmptyCorridor.reference.path .gateHit (89 / 500) :=
  principal_first_finish EmptyCorridor.reference

end Navier.FirstEventSource
