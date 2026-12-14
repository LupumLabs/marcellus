import Navier.CyclicTail.FiveReplay
import Navier.CyclicTail.FiveData.S011

/-! Kernel replay for the 454 coordinates of sector 011. -/

namespace Navier.CyclicTail.Lattice.Five.S011

set_option autoImplicit false

set_option maxHeartbeats 3000000 in
theorem index_ok : indexing ![false, true, true] codes 454 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem positive : Positive ![false, true, true] := by
  refine positive_of_batches raw index_ok (by decide) ?_
  intro b hb
  norm_num at hb
  interval_cases b <;> decide +kernel

end Navier.CyclicTail.Lattice.Five.S011
