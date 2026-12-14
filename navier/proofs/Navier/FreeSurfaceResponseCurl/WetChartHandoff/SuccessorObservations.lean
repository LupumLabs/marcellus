import Navier.FreeSurfaceResponseCurl.WetChartHandoff.Successor

/-! Paired readouts in the common height coordinates and updated wet mass. -/

namespace Navier.FreeSurfaceResponseCurl.WetChartHandoff.SuccessorBranch

open NonlinearWetStage ReciprocalGraph
open WetVolume (Ldl)
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι]
  {c : FrozenCell n ι} {b : c.Branch} {ball : c.Ball b} {candidate : c.StoredCandidate b ball}

local notation "V" => Coordinates (Fin n)
local notation "H" => HeightEnergy ι
local notation "Z" => EnergyState V H

private theorem height_error {refresh : Bool} (s : SuccessorBranch c b candidate refresh)
    (obs : HeightObserver) (stored exactEnd : Z) {radius : ℝ}
    (endpoint : ‖s.metric.state stored - exactEnd‖ ≤ radius) :
    let p := c.receipt.parameters
    let band := c.rows.band
    let read := fun h : H => obs.measure p band (heightPhases h)
    |read stored.snd - read (s.metric.unscale exactEnd).snd| ≤
      ‖observerDual p band (obs.weights band)‖ * radius := by
  dsimp only
  let p := c.receipt.parameters
  let band := c.rows.band
  let observer := observerDual p band (obs.weights band)
  have read (h : H) : obs.measure p band (heightPhases h) = inner ℝ observer (s.metric.height h) := by
    rw [← obs.observe p band, heightCoordinates_phase h s.metric p band]
    exact finiteMetric_height s.massFactor.upper s.massFactor.pivot _ s.massFactor.pivot_pos
      (phaseStiffness_pos p band)
  rw [read, read, ← inner_sub_right]
  have difference : s.metric.height stored.snd - s.metric.height (s.metric.unscale exactEnd).snd =
      (s.metric.state stored - exactEnd).snd := by
    simp [Metric.state, Metric.unscale]
  rw [difference]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((WithLp.norm_snd_le (p := 2) V _).trans endpoint) (norm_nonneg _))

variable (held : SuccessorBranch c b candidate false) (updated : SuccessorBranch c b candidate true)

/-- The signed updated-minus-held point or quarter-square height reading
uses both branch endpoint radii in the same stiffness-weighted dual. -/
theorem paired_height_radius (obs : HeightObserver) (heldStored updatedStored heldExact updatedExact : Z)
    {heldRadius updatedRadius : ℝ}
    (heldBound : ‖held.metric.state heldStored - heldExact‖ ≤ heldRadius)
    (updatedBound : ‖updated.metric.state updatedStored - updatedExact‖ ≤ updatedRadius) :
    let p := c.receipt.parameters
    let band := c.rows.band
    let read := fun h : H => obs.measure p band (heightPhases h)
    |(read updatedStored.snd - read heldStored.snd) -
      (read (updated.metric.unscale updatedExact).snd - read (held.metric.unscale heldExact).snd)| ≤
      ‖observerDual p band (obs.weights band)‖ * (updatedRadius + heldRadius) := by
  intro p band read
  have rearrange : (read updatedStored.snd - read heldStored.snd) -
      (read (updated.metric.unscale updatedExact).snd - read (held.metric.unscale heldExact).snd) =
      (read updatedStored.snd - read (updated.metric.unscale updatedExact).snd) -
        (read heldStored.snd - read (held.metric.unscale heldExact).snd) := by ring
  rw [rearrange, mul_add]
  exact (abs_sub _ _).trans (add_le_add (height_error updated obs _ _ updatedBound)
    (height_error held obs _ _ heldBound))

private theorem metric_velocity_sq {refresh : Bool} (s : SuccessorBranch c b candidate refresh)
    (v : V) : ‖s.metric.velocity v‖ ^ 2 = inner ℝ v (rowMap s.mass v) := by
  rw [← s.massFactor.mass_eq (phaseStiffness c.receipt.parameters c.rows.band)
    (phaseStiffness_pos c.receipt.parameters c.rows.band)]
  simp only [metric, Metric.mass, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearEquiv.coe_coe, real_inner_self_eq_norm_sq]

theorem updated_mass_norm_le (comparison : Ldl ((2 : ℝ) • held.mass - updated.mass)) (v : V) :
    ‖updated.metric.velocity v‖ ≤ Real.sqrt 2 * ‖held.metric.velocity v‖ := by
  have row : rowMap ((2 : ℝ) • held.mass - updated.mass) v =
      (2 : ℝ) • rowMap held.mass v - rowMap updated.mass v := by
    apply PiLp.ext
    intro i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, rowMap_apply,
      Matrix.sub_apply, Matrix.smul_apply, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]
  have passive := comparison.nonnegative v
  rw [row, inner_sub_right, real_inner_smul_right, ← metric_velocity_sq, ← metric_velocity_sq] at passive
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  exact sub_nonneg.mp passive

private theorem velocity_error {refresh : Bool} (s : SuccessorBranch c b candidate refresh)
    (stored exactEnd : Z) {radius : ℝ} (endpoint : ‖s.metric.state stored - exactEnd‖ ≤ radius) :
    ‖s.metric.velocity (stored.fst - (s.metric.unscale exactEnd).fst)‖ ≤ radius := by
  have difference : s.metric.velocity (stored.fst - (s.metric.unscale exactEnd).fst) =
      (s.metric.state stored - exactEnd).fst := by
    simp [Metric.state, Metric.unscale]
  rw [difference]
  exact (WithLp.norm_fst_le (p := 2) V _).trans endpoint

/-- Convert the held error to the updated wet metric using the positive
factorization of twice the held mass minus the updated mass. -/
theorem paired_velocity_radius (comparison : Ldl ((2 : ℝ) • held.mass - updated.mass))
    (heldStored updatedStored heldExact updatedExact : Z) {heldRadius updatedRadius : ℝ}
    (heldBound : ‖held.metric.state heldStored - heldExact‖ ≤ heldRadius)
    (updatedBound : ‖updated.metric.state updatedStored - updatedExact‖ ≤ updatedRadius) :
    |‖updated.metric.velocity (updatedStored.fst - heldStored.fst)‖ -
      ‖updated.metric.velocity ((updated.metric.unscale updatedExact).fst -
        (held.metric.unscale heldExact).fst)‖| ≤ updatedRadius + Real.sqrt 2 * heldRadius := by
  let S := updated.metric.velocity
  let stored := updatedStored.fst - heldStored.fst
  let actual := (updated.metric.unscale updatedExact).fst - (held.metric.unscale heldExact).fst
  let updateError := updatedStored.fst - (updated.metric.unscale updatedExact).fst
  let heldError := heldStored.fst - (held.metric.unscale heldExact).fst
  have same : stored - actual = updateError - heldError := by
    dsimp only [stored, actual, updateError, heldError]
    abel
  change |‖S stored‖ - ‖S actual‖| ≤ _
  calc
    _ ≤ ‖S stored - S actual‖ := abs_norm_sub_norm_le _ _
    _ = ‖S updateError - S heldError‖ := by rw [← map_sub, ← map_sub, same]
    _ ≤ ‖S updateError‖ + ‖S heldError‖ := norm_sub_le _ _
    _ ≤ _ :=
      add_le_add (velocity_error updated _ _ updatedBound)
        ((updated_mass_norm_le held updated comparison heldError).trans
          (mul_le_mul_of_nonneg_left (velocity_error held _ _ heldBound) (Real.sqrt_nonneg _)))

end
end Navier.FreeSurfaceResponseCurl.WetChartHandoff.SuccessorBranch
