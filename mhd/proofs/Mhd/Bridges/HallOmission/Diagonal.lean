import Mhd.Bridges.HallOmission.Bound
import Mhd.Hall.Reversal.Delayed

/-! Use a rational upper bound for the first omitted diagonal weight. -/

namespace Mhd.HallReversal.Omission

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallOmission
open Delayed

variable {V T : Type*} [NormedAddCommGroup V]

/-- No coupling charge is needed in the diagonal model. The retained
prediction may itself have error. The time window may share one tail cap. -/
theorem diagonal_bound {m : MassRecord} {b : SurvivalBounds} {t : U32} {e : LossEstimate}
    (run : certify m b t = ok (.Ok e)) (v : T → V → ℝ) (W : T → ℕ → ℝ)
    (s : T) (z : V) (x : Hidden) (n : ℕ) (q : ℝ)
    (hw : ∀ j, 0 ≤ W s j) (hm : Antitone (W s))
    (total : mass z x = units m m.total.val)
    (low : ‖z‖ ^ 2 + ∑ i, ‖coordinates n x i‖ ^ 2 = units m m.retained.val)
    (model : |v s z + measured (W s) (coordinates n x) - q| ≤
      units m b.model_error.val * units m m.retained.val)
    (cap : W s n ≤ units m b.tail_survival.val) :
    |loss v W s z x - ((e.numerator.val : ℝ) / e.denominator.val - q)| ≤ units m t.val := by
  obtain ⟨valid, cost⟩ := (accepts_iff m b t).mp ⟨e, run⟩
  have high : units m (m.total.val - m.retained.val) =
      residual (‖x‖ ^ 2) (coordinates n x) := by
    unfold units at total low ⊢
    rw [Nat.cast_sub valid.2.2.1, sub_div, ← total, ← low, Delayed.residual, mass]
    ring
  obtain ⟨hr, _, lo, hi⟩ := survival_interval hw hm n x
  have tail := hi.trans (add_le_add_right (mul_le_mul_of_nonneg_right cap hr) _)
  have hc : 0 ≤ 2 * units m b.coupling.val *
      Real.sqrt (units m m.retained.val * residual (‖x‖ ^ 2) (coordinates n x)) := by
    unfold units
    positivity
  apply le_trans _ cost
  rw [loss, total, (decoded run).2, budget, radius, high, abs_le]
  obtain ⟨hl, hu⟩ := abs_le.mp model
  constructor <;> linarith only [lo, tail, hl, hu, hc]

end Mhd.HallReversal.Omission
