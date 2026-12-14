import Navier.Endpoint.JointGuard.NonlinearReplay.Envelope
import Navier.Endpoint.JointGuard.NonlinearReplay.Variation

/-! The fixed physical difference observation on the two registered meshes. -/

noncomputable section

namespace Navier.Endpoint.JointGuard.NonlinearReplay

open DirectionalBenchmark.Replay
open MeasureTheory

/-- The cell count is one more than the number of interior faces. -/
def registeredVolumeMesh (n : ℕ) (shifted : Bool) : VolumeMesh where
  interiorFaces := n
  volume := (registeredOverlap (n + 1) (Nat.succ_pos n) shifted).oldMass
  volume_pos := (registeredOverlap (n + 1) (Nat.succ_pos n) shifted).oldMass_pos

/-- Switching uses the same physical intersection table in the comparison and
the conditional variation proof. A stay needs no overlap action. -/
def registeredSwitch (n : ℕ) (shifted : Bool) :
    ForcingRemap (registeredVolumeMesh n shifted) (registeredVolumeMesh n (!shifted)) where
  overlap := registeredOverlap (n + 1) (Nat.succ_pos n) shifted
  oldVolume := rfl
  newVolume := rfl
  variation_le density := registered_densityPullback_variation_le (n + 1) (Nat.succ_pos n) shifted density

/-- Remove the registered volume exactly once before pulling back a weight density. -/
def registeredGapDensity (n : ℕ) (shifted : Bool) (i : (registeredVolumeMesh n shifted).Cell) : ℝ :=
  registeredGapWeight (n + 1) (Nat.succ_pos n) shifted i / (registeredVolumeMesh n shifted).volume i

theorem registeredGapDensity_variation (n : ℕ) (shifted : Bool) :
    interiorVariation (registeredGapDensity n shifted) ≤ 3 / 16 :=
  registered_gap_density_variation_le (n + 1) (Nat.succ_pos n) shifted

private def registeredLeadingWeight (n : ℕ) (shifted : Bool) (i : (registeredVolumeMesh n shifted).Cell) : ℝ :=
  ∫ x in physicalCellLeft (n + 1) (Nat.succ_pos n) shifted i..
    physicalCellRight (n + 1) (Nat.succ_pos n) shifted i, 1 + x

def registeredLeadingDensity (n : ℕ) (shifted : Bool) (i : (registeredVolumeMesh n shifted).Cell) : ℝ :=
  registeredLeadingWeight n shifted i / (registeredVolumeMesh n shifted).volume i

theorem registeredLeadingDensity_variation (n : ℕ) (shifted : Bool) :
    interiorVariation (registeredLeadingDensity n shifted) ≤ 1 :=
  registered_leading_density_variation_le (n + 1) (Nat.succ_pos n) shifted

private theorem observe_integrated_weight (n : ℕ) (shifted : Bool)
    (weight value : (registeredVolumeMesh n shifted).Cell → ℝ) :
    observeDensity (registeredVolumeMesh n shifted).volume
      (fun i => weight i / (registeredVolumeMesh n shifted).volume i) value =
        ∑ i, weight i * value i := by
  apply Finset.sum_congr rfl
  intro i _
  field_simp [((registeredVolumeMesh n shifted).volume_pos i).ne']

def registeredLeadingGuard (n : ℕ) (shifted : Bool)
    (value : (registeredVolumeMesh n shifted).Cell → ℝ) : ℝ :=
  cellGuardReading (n + 1) (Nat.succ_pos n) shifted (fun x => 1 + x) (37 / 24) value

theorem registeredLeadingGuard_eq (n : ℕ) (shifted : Bool)
    (value : (registeredVolumeMesh n shifted).Cell → ℝ) :
    registeredLeadingGuard n shifted value =
      observeDensity (registeredVolumeMesh n shifted).volume (registeredLeadingDensity n shifted) value -
        37 / 24 := by
  change (∑ i, registeredLeadingWeight n shifted i * value i) - 37 / 24 =
    observeDensity (registeredVolumeMesh n shifted).volume
      (fun i => registeredLeadingWeight n shifted i / (registeredVolumeMesh n shifted).volume i) value - 37 / 24
  rw [observe_integrated_weight]

def registeredGuardDifference (n : ℕ) (shifted : Bool)
    (value : (registeredVolumeMesh n shifted).Cell → ℝ) : ℝ :=
  registeredLeadingGuard n shifted value -
    cellGuardReading (n + 1) (Nat.succ_pos n) shifted
      (fun x => 1 + x + DirectionalBenchmark.chi x / 16) (37 / 24 + 1 / 100) value

theorem registeredGuardDifference_eq (n : ℕ) (shifted : Bool)
    (value : (registeredVolumeMesh n shifted).Cell → ℝ) :
    registeredGuardDifference n shifted value = 1 / 100 +
      observeDensity (registeredVolumeMesh n shifted).volume (registeredGapDensity n shifted) value := by
  have sameRow : observeDensity (registeredVolumeMesh n shifted).volume (registeredGapDensity n shifted) value =
      ∑ i, registeredGapWeight (n + 1) (Nat.succ_pos n) shifted i * value i :=
    observe_integrated_weight n shifted _ value
  rw [sameRow]
  simp only [registeredGuardDifference, registeredLeadingGuard, cellGuardReading,
    registeredGapWeight_is_guard_difference, sub_mul, Finset.sum_sub_distrib]
  ring

/-- Bind the numerical comparison to the two fixed integrated guard readings.
The state difference must come from the verified common route. -/
theorem registered_bracket_gap_error_le {n : ℕ} {shifted : Bool}
    (run : ForcingRun (registeredVolumeMesh n shifted)) (accepted : run.RespectsTube)
    (before : run.elapsed ≤ 5 / 8) (nonlinear affine : (registeredVolumeMesh n shifted).Cell → ℝ)
    (related : nonlinear - affine = run.error) :
    |registeredGuardDifference n shifted nonlinear - registeredGuardDifference n shifted affine| ≤
      differenceForcingBudget (5 / 8) := by
  simp only [registeredGuardDifference_eq, add_sub_add_left_eq_sub, ← observeDensity_sub]
  rw [related]
  exact run.abs_bracket_difference_le accepted (registeredGapDensity n shifted)
    (registeredGapDensity_variation n shifted) before

/-- A cut supplies both observations at the same elapsed time. The post-cut pair
comes from the same registered transfer applied to both incoming states. -/
theorem registered_bracket_cut_bounds {n : ℕ} {shifted : Bool}
    (prior : ForcingRun (registeredVolumeMesh n shifted)) (accepted : prior.RespectsTube)
    (before : prior.elapsed ≤ 5 / 8) (nonlinear affine : (registeredVolumeMesh n shifted).Cell → ℝ)
    (related : nonlinear - affine = prior.error) :
    let action := registeredSwitch n shifted
    let next := ForcingRun.remap prior action
    next.elapsed = prior.elapsed ∧
      |registeredGuardDifference n shifted nonlinear - registeredGuardDifference n shifted affine| ≤
        differenceForcingBudget (5 / 8) ∧
      |registeredGuardDifference n (!shifted) (action.overlap.remap nonlinear) -
        registeredGuardDifference n (!shifted) (action.overlap.remap affine)| ≤
        differenceForcingBudget (5 / 8) := by
  dsimp only
  let action := registeredSwitch n shifted
  let next := ForcingRun.remap prior action
  exact ⟨rfl, registered_bracket_gap_error_le prior accepted before nonlinear affine related,
    registered_bracket_gap_error_le next accepted before (action.overlap.remap nonlinear)
      (action.overlap.remap affine) (prior.error_remap_pair action nonlinear affine related)⟩

/-- The integrated leading guard uses the same accepted route and physical clock. -/
theorem registered_leading_error_le {n : ℕ} {shifted : Bool}
    (run : ForcingRun (registeredVolumeMesh n shifted)) (accepted : run.RespectsTube)
    (nonlinear affine : (registeredVolumeMesh n shifted).Cell → ℝ)
    (related : nonlinear - affine = run.error) :
    |registeredLeadingGuard n shifted nonlinear - registeredLeadingGuard n shifted affine| ≤
      (16 / 3) * differenceForcingBudget run.elapsed := by
  simp only [registeredLeadingGuard_eq, sub_sub_sub_cancel_right, ← observeDensity_sub]
  rw [related]
  exact run.abs_observed_leading_le accepted (registeredLeadingDensity n shifted)
    (registeredLeadingDensity_variation n shifted)

end Navier.Endpoint.JointGuard.NonlinearReplay
