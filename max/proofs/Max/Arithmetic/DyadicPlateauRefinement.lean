import Max.Arithmetic.DyadicGapRefinement
import Max.Arithmetic.DyadicPlateau

/-! Two adjacent replay totals can certify every subsequent depth at once. -/

namespace Max.Arithmetic.DyadicRowRefinement.BlockReplay

open DyadicBlock DyadicExchange DyadicPencil.Evaluation

set_option autoImplicit false

variable {n V W : ℕ} {U U' Z : ℤ} (r : BlockReplay n 9 U) (s : BlockReplay n 9 U')
  (hn : 1 ≤ n) (hv : 3 ≤ V) (hu : depth (U - 1) = V)
  (hu' : depth (U' - 1) = ((V + 1 : ℕ) : ℕ∞))

include hn hv hu hu' in
/-- The target base needs no word representation or separate coefficient bound. -/
theorem tail_threshold (step : s.total ≤ r.total + 1) (hw : V ≤ W) (hz : depth (Z - 1) = W)
    (k : ℕ) :
    Bound n (unit 9 Z) k ↔ k ≤ min (plateau n) (r.total + (W - V)) := by
  rw [r.total_eq hn hv hu, s.total_eq hn (by omega) hu'] at step
  rw [actual_threshold hn (by omega) hz, ← actualDepth, r.total_eq hn hv hu,
    final_segment hn hv step hw]

include hn hv hu hu' in
/-- A unit step pins down the first stable depth, including when the
second sample is the first value on the plateau. -/
theorem onset (step : s.total = r.total + 1) (hw : 3 ≤ W) :
    actualDepth n W = plateau n ↔ V + (plateau n - r.total) ≤ W := by
  rw [r.total_eq hn hv hu, s.total_eq hn (by omega) hu'] at step
  rw [r.total_eq hn hv hu]
  have hi := actual_le_plateau hn (show 3 ≤ V+1 by omega)
  by_cases h : V ≤ W
  · rw [final_segment hn hv step.le h]
    omega
  constructor
  · intro he
    have he' := (flat_iff hn hw).mpr he
    have := final_segment hn hw (by omega) (show W ≤ V by omega)
    omega
  omega

end Max.Arithmetic.DyadicRowRefinement.BlockReplay
