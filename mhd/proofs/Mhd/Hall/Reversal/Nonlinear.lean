import Mhd.Hall.Reversal.CollisionBudget

/-! One quadratic measurement can replace two linear measurements for tied modes. -/

namespace Mhd.HallReversal.Collision

open Delayed

noncomputable section

/-- A single time-independent real reading. -/
def slowMass (x : Hidden) : ℝ := ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2

theorem slowMass_bounds (x : Hidden) : 0 ≤ slowMass x ∧ slowMass x ≤ ‖x‖ ^ 2 := by
  have h := (survival_interval (w := fun _ => 0) (fun _ => le_rfl)
    (fun _ _ _ => le_rfl) 2 x).1
  rw [Delayed.residual, Fin.sum_univ_two] at h
  exact ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), sub_nonneg.mp h⟩

variable {T V : Type*} [NormedAddCommGroup V]

def fromMass (v : T → V → ℝ) (W : T → ℕ → ℝ) (u : T) (z : V) (m a : ℝ) : ℝ :=
  m - (v u z + (W u 0 * a + W u 2 * (m - ‖z‖ ^ 2 - a) / 2))

/-- Once the two weights agree, the coordinate predictor factors through their
combined mass. This loses the phase information needed for continuation. -/
theorem fromMass_eq (v : T → V → ℝ) (W : T → ℕ → ℝ) (u : T)
    (tie : W u 0 = W u 1) (z : V) (x : Hidden) :
    fromMass v W u z (mass z x) (slowMass x) =
      predict v W u z (mass z x) (coordinates 2 x) := by
  rw [fromMass, slowMass, predict, measured, Delayed.residual, Fin.sum_univ_two, Fin.sum_univ_two]
  change _ = _ - (_ + (W u 0 * ‖x 0‖ ^ 2 + W u 1 * ‖x 1‖ ^ 2 + _))
  rw [← tie, ← mul_add]
  rfl

theorem OrderedSpectrum.tied_pair (s : OrderedSpectrum) (time : T → ℝ) (u : T) :
    weights time s.γ u 0 = weights time s.γ u 1 := by
  have first (i : ℕ) (hi : i < 2) : s.x i = firstEven :=
    (slow_iff (s.positive i) (s.trace i)).mp ((s.threshold_iff i).mpr hi)
  simp only [weights, OrderedSpectrum.γ, first 0 (by decide), first 1 (by decide)]

theorem OrderedSpectrum.measured_pair (s : OrderedSpectrum) (time : T → ℝ) (u : T)
    (x : Hidden) :
    measured (weights time s.γ u) (coordinates 2 x) = weights time s.γ u 0 * slowMass x := by
  rw [measured, Fin.sum_univ_two, slowMass, mul_add]
  change _ + weights time s.γ u 1 * ‖x 1‖ ^ 2 = _
  rw [← s.tied_pair time u]
  rfl

theorem OrderedSpectrum.one_quadratic_reading (s : OrderedSpectrum)
    (v : T → V → ℝ) (time : T → ℝ) (u : T) (delay : 1 / 1000 ≤ time u)
    (z : V) (x : Hidden) (unit : mass z x ≤ 1) :
    |loss v (weights time s.γ) u z x -
      fromMass v (weights time s.γ) u z (mass z x) (slowMass x)| < 0.08332 := by
  obtain ⟨hw, hm, upper⟩ := s.delayed_weights time u delay
  rw [fromMass_eq v _ u (s.tied_pair time u)]
  apply lt_of_le_of_lt (predict_error v u hw hm 2 z x)
  have hr := (survival_interval hw hm 2 x).2.1
  have hx : ‖x‖ ^ 2 ≤ 1 := (le_add_of_nonneg_left (sq_nonneg ‖z‖)).trans unit
  linarith [mul_le_mul_of_nonneg_left (hr.trans hx) (hw 2), upper 2 le_rfl]

end

end Mhd.HallReversal.Collision
