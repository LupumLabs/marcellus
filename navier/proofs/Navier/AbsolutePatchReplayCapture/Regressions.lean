import Navier.AbsolutePatchReplayCapture.Correctness

/-! Concrete replay of cancellation, signed products, and a missing run. -/

namespace Navier.AbsolutePatchReplayCapture

open Aeneas Aeneas.Std Result NavierAbsolutePatchReplayCapture
open replay (ReplayTerm ReplayGroup)

private def terms : Slice ReplayTerm :=
  ⟨[⟨0#usize, 7#i128⟩, ⟨0#usize, (-7)#i128⟩, ⟨1#usize, (-2)#i128⟩, ⟨2#usize, 3#i128⟩], by scalar_tac⟩

private def groups : Slice ReplayGroup :=
  ⟨[⟨2#usize, (-10)#i128, 10#i128⟩, ⟨1#usize, 4#i128, 6#i128⟩,
    ⟨1#usize, (-2)#i128, 5#i128⟩], by scalar_tac⟩

private def missingGroup : Slice ReplayGroup :=
  ⟨[⟨2#usize, (-10)#i128, 10#i128⟩, ⟨1#usize, 4#i128, 6#i128⟩], by scalar_tac⟩

#guard match replay.replay terms groups with
  | ok (some (lower, upper)) => lower.val == -18 && upper.val == 7
  | _ => false

#guard match replay.replay terms missingGroup with
  | ok none => true
  | _ => false

end Navier.AbsolutePatchReplayCapture
