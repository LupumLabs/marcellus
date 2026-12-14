import Mhd.Bridges.HallOmission.Diagonal
import Mhd.Hall.Reversal.Nonlinear

/-! An exact delayed prediction for any representable mass split at scale 100000.
The transfer allowance is a hypothesis on loss, not a finite-period cutoff. -/

namespace Mhd.HallReversal.Omission

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallOmission
open Delayed Collision

def rampCap : SurvivalBounds := ⟨0#u32, 0#u32, 16664#u32⟩

theorem ramp_accepts (m : MassRecord) (scale : m.scale.val = 100000)
    (unit : m.total.val ≤ m.scale.val) (part : m.retained.val ≤ m.total.val) :
    ∃ e, certify m rampCap 8332#u32 = ok (.Ok e) := by
  apply (accepts _ _ _).mpr
  change (0 < m.scale.val ∧ m.total.val ≤ m.scale.val ∧ m.retained.val ≤ m.total.val ∧
    16664 ≤ m.scale.val) ∧ 2 * 0 * m.retained.val + 16664 * (m.total.val - m.retained.val) ≤
      2 * m.scale.val * 8332 ∧ 0 ^ 2 * m.retained.val * (m.total.val - m.retained.val) * 16 ≤ _
  simp only [Nat.zero_pow (by decide : 0 < 2), zero_mul, mul_zero, zero_add]
  omega

variable {V T : Type*} [NormedAddCommGroup V]

/-- Count both signs. Every time from the stated delay uses the same rational
offset. The retained survival is evaluated at that time. -/
theorem ramp_loss (s : OrderedSpectrum) (v : T → V → ℝ) (time : T → ℝ)
    (u : T) (delay : 1 / 1000 ≤ time u) (z : V) (x : Hidden) (n : ℕ) (hn : 2 ≤ n)
    (m : MassRecord) (scale : m.scale.val = 100000)
    (total : mass z x = units m m.total.val)
    (low : ‖z‖ ^ 2 + ∑ i, ‖coordinates n x i‖ ^ 2 = units m m.retained.val)
    {e : LossEstimate} (run : certify m rampCap 8332#u32 = ok (.Ok e))
    (physical : ℝ) (transfer : |physical - loss v (weights time s.γ) u z x| ≤ 0.01668) :
    |physical - ((e.numerator.val : ℝ) / e.denominator.val -
      (v u z + measured (weights time s.γ u) (coordinates n x)))| ≤ 0.1 := by
  obtain ⟨hw, hm, upper⟩ := s.delayed_weights time u delay
  have cap : weights time s.γ u n ≤ units m rampCap.tail_survival.val := by
    have h := upper n hn
    change _ ≤ units m 16664
    rw [units, scale]
    norm_num
    linarith
  have h := diagonal_bound run v (weights time s.γ) u z x n
    (v u z + measured (weights time s.γ u) (coordinates n x)) hw hm total low
    (by rw [sub_self, abs_zero]; unfold units; positivity) cap
  apply (abs_sub_le _ (loss v (weights time s.γ) u z x) _).trans
  refine (add_le_add transfer h).trans ?_
  change (0.01668 : ℝ) + units m 8332 ≤ 0.1
  norm_num [units, scale]

/-- One quadratic reading suffices for the same executable loss estimate.
No individual slow amplitude is an input to the prediction. -/
theorem quadratic_loss (s : OrderedSpectrum) (v : T → V → ℝ) (time : T → ℝ)
    (u : T) (delay : 1 / 1000 ≤ time u) (z : V) (x : Hidden)
    (m : MassRecord) (scale : m.scale.val = 100000)
    (total : mass z x = units m m.total.val)
    (low : ‖z‖ ^ 2 + slowMass x = units m m.retained.val)
    {e : LossEstimate} (run : certify m rampCap 8332#u32 = ok (.Ok e))
    (physical : ℝ) (transfer : |physical - loss v (weights time s.γ) u z x| ≤ 0.01668) :
    |physical - ((e.numerator.val : ℝ) / e.denominator.val -
      (v u z + weights time s.γ u 0 * slowMass x))| ≤ 0.1 := by
  have h := ramp_loss s v time u delay z x 2 le_rfl m scale total
    (by rw [Fin.sum_univ_two]; exact low) run physical transfer
  rw [s.measured_pair time u x] at h
  exact h

end Mhd.HallReversal.Omission
