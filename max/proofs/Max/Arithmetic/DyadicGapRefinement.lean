import Max.Arithmetic.DyadicBlockRefinement
import Max.Arithmetic.DyadicPrefixGap

/-! Transport the correction to the weighted coefficient bound from a
bounded replay. The target still needs its own coefficient bound. -/

namespace Max.Arithmetic.DyadicRowRefinement.BlockReplay

open DyadicBlock DyadicExchange DyadicPencil.Evaluation DyadicPencil.Evaluation.Deletion

set_option autoImplicit false

variable {n m V : ℕ} {U W : ℤ} (r : BlockReplay n 9 U)
  (hn : 1 ≤ n) (hv : 3 ≤ V) (hu : depth (U - 1) = V)

include hn hv hu in
theorem total_eq : r.total = actualDepth n V := by
  apply le_antisymm
  · exact (actual_threshold hn hv hu).mp ((r.threshold hn _).mpr le_rfl)
  exact (r.threshold hn _).mp ((actual_threshold hn hv hu).mpr le_rfl)

private theorem same_excess (hv : 3 ≤ V) (same : m % period V = n % period V) :
    excess m V = excess n V := by
  rw [excess, excess, (cost_remainder hv m).1, (cost_remainder hv m).2,
    (cost_remainder hv n).1, (cost_remainder hv n).2, same,
    Nat.add_sub_add_left, Nat.add_sub_add_left]

include hn hv hu in
/-- A single replay tests separation throughout its residue class. -/
theorem separated_iff (same : m % period V = n % period V) :
    Separated m (2 ^ V) ↔ (r.total : ℕ∞) = weightedDepth n V := by
  rw [← excess_zero_iff, same_excess hv same, r.total_eq hn hv hu, actual_eq hn hv,
    envelope_eq hn hv, ← ENat.coe_add, ENat.coe_inj, Nat.add_eq_left]

include hn hv hu in
/-- No bound on the target order m is imposed by the captured word sizes.
Cross addition avoids subtraction at infinite depth. -/
theorem transport (hm : 1 ≤ m) (same : m % period V = n % period V)
    (hw : depth (W - 1) = V) (k : ℕ) :
    Bound m (unit 9 W) k ↔ (k : ℕ∞) + weightedDepth n V ≤ weightedDepth m V + r.total := by
  rw [actual_threshold hm hv hw, r.total_eq hn hv hu, actual_eq hn hv,
    ← add_assoc, add_right_comm, envelope_eq hn hv, envelope_eq hm hv,
    ← ENat.coe_add, ← ENat.coe_add, ← ENat.coe_add, ENat.coe_le_coe,
    Nat.add_le_add_iff_right]
  have e := actual_eq hm hv
  rw [same_excess hv same, envelope_eq hm hv, ← ENat.coe_add, ENat.coe_inj] at e
  exact iff_of_eq (congrArg (k ≤ ·) e)

end Max.Arithmetic.DyadicRowRefinement.BlockReplay
