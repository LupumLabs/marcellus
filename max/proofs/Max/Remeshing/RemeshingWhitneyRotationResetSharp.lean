import Max.Remeshing.RemeshingWhitneyRotationResetGain
import Max.Remeshing.RemeshingWhitneyRotationResetNative

/-! The sharp bound in the original physical masses at either starting mesh. -/

namespace Max.RemeshingWhitneyRotationReset

open RecurrentStepCertificate (Path)
open RemeshingPhaseCertificate (propagate)

set_option autoImplicit false

noncomputable section

theorem native_gain_value :
    amplitudeGain = (17 / 16) * (13507 / 11200 + Real.sqrt 1550833 / 2240) := rfl

/-- All full native inputs and all stopping paths obey the sharp physical energy bound. -/
theorem native_path_energy_le {v w : Bool} (p : Path RegisteredEdge v w) (x : State v) :
    physical w (propagate registeredMenu.action p x) ≤ amplitudeGain * physical v x := by
  cases p with
  | nil =>
    simpa only [RemeshingPhaseCertificate.propagate_nil] using
      le_mul_of_one_le_left (physical_nonneg v x) amplitudeGain_gt_one.le
  | snoc p e =>
    rw [propagate_snoc, physical_lift]
    exact (energy_run_le (word (p.snoc e)) (read v x)).trans
      (mul_le_mul_of_nonneg_left (physical_read_le v x) (zero_le_one.trans amplitudeGain_gt_one.le))

private def resetPath (v : Bool) : Path RegisteredEdge v (!v) :=
  (Path.nil : Path RegisteredEdge v v).snoc (chooseEdge v .reset)

/-- An explicit lifted input attains the gain after just one reset, from either mesh. -/
theorem native_reset_attains (v : Bool) :
    let x := lift v resetMaximizer
    0 < physical v x ∧
      physical (!v) (propagate registeredMenu.action (resetPath v) x) =
        amplitudeGain * physical v x := by
  dsimp only
  rw [physical_lift, resetPath, propagate_snoc, physical_lift, read_lift]
  exact ⟨resetMaximizer_pos, by simpa [word, chooseEdge] using resetMaximizer_attains⟩

/-- The exact gain is necessary even with the starting mesh fixed. -/
theorem native_sharp_squared_gain (v : Bool) (g : ℝ) :
    (∀ (w : Bool) (p : Path RegisteredEdge v w) (x : State v),
      physical w (propagate registeredMenu.action p x) ≤ g * physical v x) ↔ amplitudeGain ≤ g := by
  constructor
  · intro bound
    have h := bound (!v) (resetPath v) (lift v resetMaximizer)
    rw [(native_reset_attains v).2] at h
    exact le_of_mul_le_mul_right h (native_reset_attains v).1
  · intro h w p x
    exact (native_path_energy_le p x).trans (mul_le_mul_of_nonneg_right h (physical_nonneg v x))

/-- The attaining one-edge reset increases physical energy. -/
theorem native_reset_increases_physical_energy (v : Bool) :
    ∃ x : State v, physical v x < physical (!v) (propagate registeredMenu.action (resetPath v) x) := by
  refine ⟨lift v resetMaximizer, ?_⟩
  rw [(native_reset_attains v).2]
  exact lt_mul_of_one_lt_left (native_reset_attains v).1 amplitudeGain_gt_one

end

end Max.RemeshingWhitneyRotationReset

/-- info: 'Max.RemeshingWhitneyRotationReset.native_reset_attains' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.native_reset_attains

/-- info: 'Max.RemeshingWhitneyRotationReset.native_sharp_squared_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.native_sharp_squared_gain
