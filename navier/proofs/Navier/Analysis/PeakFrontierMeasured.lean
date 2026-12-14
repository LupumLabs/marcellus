import Navier.Analysis.PeakFrontier
import Navier.Analysis.OrbitTransfer
import Navier.Analysis.TrialSelection

/-!
# Rate acceleration center data

The same measured correction bounds the norm of the exact velocity.
The mixed term needs only the action of the second derivative on the
moving unit vector. Pay the full operator norm on the angle error alone.
-/

namespace Navier.Analysis.PeakFrontier

open Filter Topology Set ReducedCurvature MeasuredOrbit
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : ℝ → E →L[ℝ] E} {u z : E} {v : ℝ → E} {μ : ℝ → ℝ} {t : ℝ}

/-- The second-derivative action on the true oriented top vector. -/
theorem measured_second_action (m : Measurements M u z) (f : Family M) (ht : t ∈ cell)
    (h : ∀ᶠ s in 𝓝 t, EigenpairAt M v μ s) (sign : 0 < ⟪u, v t⟫_ℝ)
    (high : 0.9661 < μ t) :
    ‖deriv (deriv M) t (v t)‖ ≤ 2.32 := by
  obtain ⟨_, sym, cap, sep⟩ := (m.neighborhood f ht).self_of_nhds
  have p := h.self_of_nhds
  have top := trial_complement_bound sym cap p.unit p.eigen high
  have angle := (rayleigh_enclosure p.sym p.unit p.eigen high top m.unit
    (show ⟪u, M t u⟫_ℝ = ray M u t from rfl) sep).2.2
  have small : ‖M t u - ray M u t • u‖ / (ray M u t - 0.9661) ≤ 0.000055 := by
    rw [div_le_iff₀ (sub_pos.mpr sep)]
    linarith only [m.residual_drift f ht, (abs_le.mp (m.ray_drift f ht)).1, m.value.1]
  have sine := angle.trans (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (sub_nonneg.mpr sep.le))
    small 2)
  have near := direction_error p.unit m.unit sign.le sine (ε := 0.0000551)
    (by norm_num) (by norm_num)
  have bound := ((deriv (deriv M) t).le_of_opNorm_le (m.accel t ht) (v t - u)).trans
    (mul_le_mul_of_nonneg_left near (by norm_num))
  rw [map_sub] at bound
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add bound
    (m.second_action f ht)).trans (by norm_num))

private theorem jet_bound {K : ℝ} (m : Measurements M u z) (ht : t ∈ cell)
    (h : ∀ᶠ s in 𝓝 t, EigenpairAt M v μ s) (b : Bounds M (v t) z (μ t) t)
    (act : ‖deriv (deriv M) t (v t)‖ ≤ 2.32)
    (jerk : |⟪v t, deriv (deriv (deriv M)) t (v t)⟫_ℝ| ≤ K) :
    |⟪v t, deriv (deriv (deriv M)) t (v t)⟫_ℝ +
      6 * (⟪deriv v t, deriv (deriv M) t (v t)⟫_ℝ +
        ⟪deriv v t, deriv M t (deriv v t)⟫_ℝ - deriv μ t * ‖deriv v t‖ ^ 2)| ≤ K + 72.3 := by
  have small : ‖deriv v t‖ ≤ 1.438 := by
    refine (motion_speed h (by norm_num) b.gap z).trans ?_
    exact (add_le_add m.size (div_le_div_of_nonneg_right b.solve (by norm_num))).trans
      (by norm_num)
  have mixed := (abs_real_inner_le_norm (deriv v t) _).trans
    (mul_le_mul small act (norm_nonneg _) (by norm_num))
  have quad := (abs_real_inner_le_norm (deriv v t) _).trans
    (mul_le_mul small (((deriv M t).le_of_opNorm_le (m.speed t ht) (deriv v t)).trans
      (mul_le_mul_of_nonneg_left small (by norm_num))) (norm_nonneg _) (by norm_num))
  have sl : |deriv μ t * ‖deriv v t‖ ^ 2| ≤ 0.0001 * 1.438 ^ 2 := by
    rw [(eigenvalue_deriv h).deriv, abs_mul, abs_of_nonneg (sq_nonneg ‖deriv v t‖)]
    exact mul_le_mul b.slope (pow_le_pow_left₀ (norm_nonneg _) small 2)
      (sq_nonneg _) (by norm_num)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp jerk, abs_le.mp mixed, abs_le.mp quad, abs_le.mp sl]

private theorem scalar_bound {a d e j K : ℝ} (large : 1.03219 ≤ a)
    (slope : |d| ≤ 0.0001) (curve : |e| ≤ 2.01) (jet : |j| ≤ K + 72.3) :
    |(j / a - 3 * (e / a) * (d / a) + 2 * (d / a) ^ 3) / 2| ≤
      (K + 72.3) / 2.06438 + 0.001 := by
  have pos : 0 < a := by linarith
  have div {x y : ℝ} (b : |x| ≤ y) : |x / a| ≤ y := by
    rw [abs_div, abs_of_pos pos, div_le_iff₀ pos]
    exact b.trans (le_mul_of_one_le_right ((abs_nonneg _).trans b) (by linarith))
  have first : |j / a| ≤ (K + 72.3) / 1.03219 := by
    rw [abs_div, abs_of_pos pos]
    exact div_le_div₀ ((abs_nonneg _).trans jet) jet (by norm_num) large
  have mixed : |3 * (e / a) * (d / a)| ≤ 3 * 2.01 * 0.0001 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (div curve) (by norm_num)) (div slope)
      (abs_nonneg _) (by norm_num)
  have cube : |2 * (d / a) ^ 3| ≤ 2 * 0.0001 ^ 3 := by
    rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (div slope) 3)
      (by norm_num)
  rw [abs_le]
  norm_num at first ⊢
  constructor <;> linarith only [abs_le.mp first, abs_le.mp mixed, abs_le.mp cube]

/-- A scalar test on the leading direction, after orientation by the fixed trial. -/
def DirectionalBound (M : ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) (u : E) (t K : ℝ) : Prop :=
  ∀ v : ℝ → E, (∀ᶠ s in 𝓝 t, EigenpairAt M v μ s) → 0 < ⟪u, v t⟫_ℝ → 0.9661 < μ t →
    |⟪v t, deriv (deriv (deriv M)) t (v t)⟫_ℝ| ≤ K

private theorem uniform_bound (m : Measurements M u z) (ht : t ∈ cell) :
    DirectionalBound M μ u t 12900 := by
  intro v h _ _
  have p := h.self_of_nhds
  have jerk := (abs_real_inner_le_norm (v t) _).trans
    (mul_le_mul_of_nonneg_left ((deriv (deriv (deriv M)) t).le_of_opNorm_le
      (m.jerk t ht) (v t)) (norm_nonneg _))
  rw [p.unit, one_mul, mul_one] at jerk
  exact jerk

variable [CompleteSpace E]
  (m : Measurements M u z) (f : Family M)
  (edge : ∀ t, IsLeast {a : ℝ | ∀ x : E, ⟪x, M t x⟫_ℝ ≤ a * ‖x‖ ^ 2} (μ t))

include m f edge

/-- The measured data bound the third derivative on the entire closed
cell, with ordinary two-sided derivatives also at the endpoints. -/
theorem frontier_third_of_directional {K : ℝ} (ht : t ∈ cell)
    (directional : DirectionalBound M μ u t K) :
    ∃ j : ℝ, HasDerivAt (deriv (deriv (fun s => Real.log (μ s) / 2))) j t ∧
      |j| ≤ (K + 72.3) / 2.06438 + 0.001 := by
  obtain ⟨v, hv⟩ := trial_selection (c := 0.9661) m.unit (fun s _ ha => (edge s).2 ha)
    (fun s => (edge s).1) (fun _ hs => m.neighborhood f hs)
  obtain ⟨h, sign⟩ := hv t ht
  have upper := (edge t).1 u
  rw [m.unit, one_pow, mul_one] at upper
  have high := (m.neighborhood f ht).self_of_nhds.2.2.2.trans_le upper
  have b := m.bounds f ht h sign high
  have jet := jet_bound m ht h b (measured_second_action m f ht h sign high)
    (directional v h sign high)
  have dd := Eventually.of_forall f.diff₂ (f := 𝓝 t)
  have d₃ := eigenvalue_third h dd (f.diff₃ t) (by norm_num) b.gap
  have curve : |deriv (deriv μ) t| ≤ 2.01 := by
    have nonneg := motion_nonneg h (by norm_num) b.gap
    have en := (motion_bounds h (by norm_num) b.gap z).2
    have lim := en.trans (add_le_add b.energy (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) b.solve 2) (by norm_num)))
    norm_num at lim
    rw [(eigenvalue_second h (f.diff₂ t)).deriv, abs_le]
    constructor <;> linarith only [nonneg, lim, b.fixed.1, b.fixed.2]
  refine ⟨_, log_third h dd d₃ (lt_trans (by norm_num) high),
    scalar_bound b.value.1 ?_ curve jet⟩
  rw [(eigenvalue_deriv h).deriv]
  exact b.slope

/-- The operator norm alone supplies a fallback scalar bound. -/
theorem frontier_third (ht : t ∈ cell) :
    ∃ j : ℝ, HasDerivAt (deriv (deriv (fun s => Real.log (μ s) / 2))) j t ∧ |j| ≤ 6285 := by
  obtain ⟨j, d, b⟩ := frontier_third_of_directional m f edge ht (uniform_bound m ht)
  exact ⟨j, d, b.trans (by norm_num)⟩

/-- Apply directly to the time selected by the global continuation theorem.
The rate variable can be either the original rate or its center increment. -/
theorem frontier_acceleration_of_directional {K : ℝ} {T : ℝ → ℝ} {r : ℝ} (ht : T r ∈ cell)
    (directional : DirectionalBound M μ u (T r) K)
    (speed : ∀ᶠ q in 𝓝 r, HasDerivAt T
      (-deriv (deriv (fun s => Real.log (μ s) / 2)) (T q))⁻¹ q)
    (bounds : deriv T r ∈ Icc 1 (100 / 49)) :
    HasDerivAt (deriv T)
      (deriv (deriv (deriv (fun s => Real.log (μ s) / 2))) (T r) * (deriv T r) ^ 3) r ∧
      |deriv (deriv T) r| ≤ ((K + 72.3) / 2.06438 + 0.001) * (100 / 49) ^ 3 := by
  obtain ⟨j, third, small⟩ := frontier_third_of_directional m f edge ht directional
  have nz : deriv (deriv (fun s => Real.log (μ s) / 2)) (T r) ≠ 0 := by
    intro zero
    have d := speed.self_of_nhds.deriv
    rw [zero, neg_zero, inv_zero] at d
    linarith only [d, bounds.1]
  have acc := peak_acceleration nz third speed
  rw [third.deriv, acc.deriv, abs_mul, abs_pow, abs_of_pos (show 0 < deriv T r by
    linarith only [bounds.1])]
  exact ⟨acc, mul_le_mul small (pow_le_pow_left₀ (by linarith only [bounds.1]) bounds.2 3)
    (pow_nonneg (by linarith only [bounds.1]) 3) ((abs_nonneg _).trans small)⟩

/-- The scalar ceiling 129 gives a rate acceleration below 829. -/
theorem frontier_acceleration_129 {T : ℝ → ℝ} {r : ℝ} (ht : T r ∈ cell)
    (directional : DirectionalBound M μ u (T r) 129)
    (speed : ∀ᶠ q in 𝓝 r, HasDerivAt T
      (-deriv (deriv (fun s => Real.log (μ s) / 2)) (T q))⁻¹ q)
    (bounds : deriv T r ∈ Icc 1 (100 / 49)) :
    HasDerivAt (deriv T)
      (deriv (deriv (deriv (fun s => Real.log (μ s) / 2))) (T r) * (deriv T r) ^ 3) r ∧
      |deriv (deriv T) r| ≤ 829 := by
  obtain ⟨d, b⟩ := frontier_acceleration_of_directional m f edge ht directional speed bounds
  exact ⟨d, b.trans (by norm_num)⟩

/-- The rate acceleration using only the uniform operator norm ceiling. -/
theorem frontier_acceleration {T : ℝ → ℝ} {r : ℝ} (ht : T r ∈ cell)
    (speed : ∀ᶠ q in 𝓝 r, HasDerivAt T
      (-deriv (deriv (fun s => Real.log (μ s) / 2)) (T q))⁻¹ q)
    (bounds : deriv T r ∈ Icc 1 (100 / 49)) :
    HasDerivAt (deriv T)
      (deriv (deriv (deriv (fun s => Real.log (μ s) / 2))) (T r) * (deriv T r) ^ 3) r ∧
      |deriv (deriv T) r| ≤ 53500 := by
  obtain ⟨d, b⟩ := frontier_acceleration_of_directional m f edge ht (uniform_bound m ht) speed bounds
  exact ⟨d, b.trans (by norm_num)⟩

end
end Navier.Analysis.PeakFrontier

/-- info: 'Navier.Analysis.PeakFrontier.frontier_third' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakFrontier.frontier_third

/-- info: 'Navier.Analysis.PeakFrontier.frontier_acceleration' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakFrontier.frontier_acceleration

/-- info: 'Navier.Analysis.PeakFrontier.measured_second_action' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakFrontier.measured_second_action

/-- info: 'Navier.Analysis.PeakFrontier.frontier_third_of_directional' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakFrontier.frontier_third_of_directional

/-- info: 'Navier.Analysis.PeakFrontier.frontier_acceleration_of_directional' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakFrontier.frontier_acceleration_of_directional

/-- info: 'Navier.Analysis.PeakFrontier.frontier_acceleration_129' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakFrontier.frontier_acceleration_129
