import Navier.StationaryReplayCapture.Signs

/-! Concrete executions of the emitted integer leaves. -/

namespace Navier.StationaryReplayCapture

open Aeneas Aeneas.Std Result NavierStationaryReplayCapture
open replay (Comparison Edge)

private def edges : Slice Edge :=
  ⟨[⟨0#usize, 0#usize, 2#i128⟩, ⟨0#usize, 1#usize, 3#i128⟩], by scalar_tac⟩

private def values : Slice I128 := ⟨[7#i128, (-2)#i128], by scalar_tac⟩
private def masses : Slice I128 := ⟨[5#i128, 11#i128], by scalar_tac⟩
private def other : Slice I128 := ⟨[2#i128, 3#i128], by scalar_tac⟩
private def incoming : Slice Usize := ⟨[1#usize], by scalar_tac⟩
private def overflowing : Slice I128 :=
  ⟨[170141183460469231731687303715884105727#i128, 0#i128], by scalar_tac⟩

#guard match replay.fold_forward edges 0#usize values,
    replay.fold_weighted_adjoint edges incoming 1#usize masses values,
    replay.fold_pairing masses values other with
  | ok (some row), ok (some adjoint), ok (some pair) =>
    row.val == 8 && adjoint.val == 105 && pair.val == 4
  | _, _, _ => false

#guard match replay.fold_forward edges 0#usize overflowing,
    replay.fold_weighted_adjoint edges incoming 0#usize masses values with
  | ok none, ok none => true
  | _, _ => false

private def earlier : Slice Comparison := ⟨[⟨(-1)#i128, 0#i128⟩], by scalar_tac⟩
private def residues : Slice Comparison :=
  ⟨[⟨1#i128, 1#i128⟩, ⟨2#i128, 3#i128⟩, ⟨(-2)#i128, 0#i128⟩, ⟨0#i128, 0#i128⟩],
    by scalar_tac⟩
private def missing : Slice Comparison :=
  ⟨[⟨1#i128, 1#i128⟩, ⟨2#i128, 3#i128⟩, ⟨0#i128, 0#i128⟩], by scalar_tac⟩
private def unsafeResidue : Slice Comparison :=
  ⟨[⟨1#i128, 1#i128⟩, ⟨2#i128, 3#i128⟩, ⟨2#i128, 0#i128⟩, ⟨0#i128, 0#i128⟩],
    by scalar_tac⟩

#guard match replay.check_signs earlier residues 2#usize 2#usize 2#usize,
    replay.check_signs earlier missing 2#usize 2#usize 2#usize,
    replay.check_signs earlier unsafeResidue 2#usize 2#usize 2#usize with
  | ok true, ok false, ok false => true
  | _, _, _ => false

end Navier.StationaryReplayCapture
