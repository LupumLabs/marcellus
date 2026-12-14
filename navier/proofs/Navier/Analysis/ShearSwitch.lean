import Navier.Analysis.ShearMixing
import Navier.Analysis.ShearSupport
import Navier.Analysis.ShearTransverse

/-!
# Two probes suffice to bracket the global mixing threshold

At the high weight use an upper comparison over supporting directions.
At the low weight only the local improving trials are needed. The fixed
set of readings supplies monotonicity between and outside the probes.
-/

namespace Navier.Shear.Nonlinear.Crossover

open Set Support

set_option autoImplicit false
noncomputable section

variable {P : Set (ℂ × ℂ)} {V lo hi d a b B r c : ℝ} {F G : ℝ → ℝ}

/-- No continuity or monotonicity assumption on a fitted slope.
The two transverse comparisons may be constructed independently. -/
theorem two_probes (pure : (0, V) ∈ pairs P)
    (low : Bounds P lo) (high : Bounds P hi) (pos : 0 < hi)
    (left : TransverseLaw F d a B r) (right : TransverseLaw G d b B r)
    (rise : 0 < a) (fall : b ≤ 0) (scale : 0 < c)
    (trial : ∀ t ∈ Ioo (0 : ℝ) 1, F 0 < F t →
      ∃ A D : ℂ, ‖A‖^2 + ‖D‖^2 = 1 ∧ lo * V + c * (F t - F 0) ≤ squared P lo A D)
    (upper : ∀ A D : ℂ, ‖A‖^2 + ‖D‖^2 = 1 →
      squared P hi A D ≤ hi * V + c * (G (‖A‖^2) - G 0)) :
    ∃ w ∈ Ioc lo hi, MixingThreshold (pairs P) V w := by
  have cap : peak P hi ≤ hi * V := by
    obtain ⟨A, D, unit, eq⟩ := high.squared_max.1
    have drop : G (‖A‖^2) ≤ G 0 := by
      rcases (sq_nonneg ‖A‖).eq_or_lt with zero | gt
      · rw [← zero]
      exact ((right.pure_iff.mpr fall) _ ⟨gt, by linarith only [unit, sq_nonneg ‖D‖]⟩).le
    exact eq ▸ (upper A D unit).trans (le_of_sub_nonpos (by
      linarith only [mul_nonpos_of_nonneg_of_nonpos scale.le (sub_nonpos.mpr drop)]))
  have bound : PureBound (pairs P) V hi := by
    refine ⟨pure, ?_, pos.le, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨sq_nonneg _, sq_nonneg _, (mul_le_mul_iff_right₀ pos).mp ?_⟩
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans ((high.le_peak hy).trans cap)
    · rintro _ ⟨y, hy, rfl⟩
      have h := (high.le_peak hy).trans cap
      change ‖y.1‖^2 ≤ hi * (V - ‖y.2‖^2)
      unfold energy at h
      linarith only [h]
  obtain ⟨t, ht, gain⟩ := left.improve rise
  obtain ⟨A, D, unit, lower⟩ := trial t ht gain
  have win : lo * V < peak P lo :=
    (lt_add_of_pos_right _ (mul_pos scale (sub_pos.mpr gain))).trans_le
      (lower.trans (low.squared_max.2 ⟨A, D, unit, rfl⟩))
  exact ⟨_, ⟨(bound.threshold.switch low.weight).2.mp win, bound.threshold.least bound⟩,
    bound.threshold⟩

/-- A polynomial perturbation of arbitrarily high order doubles the
threshold. Both arcs share the pure point and its tangent. -/
def detectorArc (n : ℕ) (c : ℝ) : Set (ℝ × ℝ) :=
  (fun t : ℝ => (t * (1 - t + c * t^n), 2 - t)) '' Icc (0 : ℝ) 1

theorem distant_contact (n : ℕ) (hn : 1 ≤ n) :
    MixingThreshold (detectorArc n 0) 2 1 ∧
    (∀ z ∈ detectorArc n 0, z.1 + z.2 = 2 → z = (0,2)) ∧
    MixingThreshold (detectorArc n 2) 2 2 ∧
    (2,1) ∈ detectorArc n 2 := by
  have pure (q : ℝ) : (0,2) ∈ detectorArc n q :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have energy (q : ℝ) (hq : 0 ≤ q) : ∀ z ∈ detectorArc n q, 0 ≤ z.1 ∧ z.2 ∈ Icc (0 : ℝ) 2 := by
    rintro _ ⟨t, ⟨lo, hi⟩, rfl⟩
    exact ⟨mul_nonneg lo (add_nonneg (sub_nonneg.mpr hi) (by positivity)),
      by dsimp; constructor <;> linarith⟩
  have far : (2,1) ∈ detectorArc n 2 := ⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num⟩
  refine ⟨⟨⟨pure 0, energy 0 le_rfl, zero_le_one, ?_⟩, ?_⟩, ?_,
    ⟨⟨pure 2, energy 2 (by norm_num), by norm_num, ?_⟩, ?_⟩, far⟩
  · rintro _ ⟨t, _, rfl⟩
    dsimp
    linarith only [sq_nonneg t]
  · rintro u ⟨lo, hi⟩
    refine ⟨_, ⟨(1-u)/2, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
    dsimp
    linarith only [sq_pos_of_pos (sub_pos.mpr hi)]
  · rintro _ ⟨t, _, rfl⟩ eq
    dsimp at eq
    have zero : t = 0 := by nlinarith
    simp [zero]
  · rintro _ ⟨t, ⟨lo, hi⟩, rfl⟩
    have small : t^n ≤ t := by simpa using pow_le_pow_of_le_one lo hi hn
    dsimp
    linarith only [mul_le_mul_of_nonneg_left small lo, mul_le_mul_of_nonneg_left hi lo]
  · rintro u ⟨_, hi⟩
    exact ⟨_, far, by dsimp; linarith⟩

end
end Navier.Shear.Nonlinear.Crossover

/-- info: 'Navier.Shear.Nonlinear.Crossover.two_probes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.two_probes

/-- info: 'Navier.Shear.Nonlinear.Crossover.distant_contact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.distant_contact
