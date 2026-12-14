import Navier.CyclicTail.FiveReplay
import Navier.CyclicTail.FiveData.S000

/-! Kernel replay for the 447 coordinates of sector 000. -/

namespace Navier.CyclicTail.Lattice.Five.S000

set_option autoImplicit false

set_option maxHeartbeats 3000000 in
theorem index_ok : indexing ![false, false, false] codes 447 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem positive : Positive ![false, false, false] := by
  refine positive_of_batches raw index_ok (by decide) ?_
  intro b hb
  norm_num at hb
  interval_cases b <;> decide +kernel

end Navier.CyclicTail.Lattice.Five.S000
