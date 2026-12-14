import Navier.Analysis.PeakFrontierMeasured

/-!
# Signed acceleration from the same two measured vectors

Use the generator identity on the leading direction to replace the third
derivative of the Gramian by its second derivative. Transport the signed
combination as a whole from the center, retaining the cancellation between
the fixed and moving terms. The small parallel component of the correction
is needed here because the third variation uses the actual tangent vector.
-/

namespace Navier.Analysis.PeakFrontier

open Filter Topology Set ReducedCurvature MeasuredOrbit
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : ℝ → E →L[ℝ] E} {B : E →L[ℝ] E} {u z : E} {v : ℝ → E} {μ : ℝ → ℝ} {t : ℝ}

/-- Signed center tests. The sign convention for the generator is G′ = -G B. -/
structure SignedCenter (M : ℝ → E →L[ℝ] E) (B : E →L[ℝ] E) (u z : E) : Prop where
  generator : ‖B u‖ ≤ 3.59
  parallel : |⟪u, z⟫_ℝ| ≤ 0.000001
  variation : -2 * ⟪B u, deriv (deriv M) center u⟫_ℝ +
    6 * (⟪z, deriv (deriv M) center u⟫_ℝ + ⟪z, deriv M center z⟫_ℝ) ∈ Icc (-2.081) (-2.078)

/-- Only the scalar identity on an oriented leading eigenvector is required. -/
def ThirdIdentity (M : ℝ → E →L[ℝ] E) (B : E →L[ℝ] E) (μ : ℝ → ℝ) (u : E) (t : ℝ) : Prop :=
  ∀ v : ℝ → E, (∀ᶠ s in 𝓝 t, EigenpairAt M v μ s) → 0 < ⟪u, v t⟫_ℝ → 0.9661 < μ t →
    ⟪v t, deriv (deriv (deriv M)) t (v t)⟫_ℝ =
      -2 * ⟪B (v t), deriv (deriv M) t (v t)⟫_ℝ

omit [InnerProductSpace ℝ E] in
private theorem triangle {x y z : E} {p q : ℝ}
    (a : ‖x - y‖ ≤ p) (b : ‖y - z‖ ≤ q) : ‖x - z‖ ≤ p + q := by
  rw [← dist_eq_norm] at a b ⊢
  exact (dist_triangle _ _ _).trans (add_le_add a b)

private theorem pairing_error {x y a b : E} {p q r s : ℝ}
    (dx : ‖x - a‖ ≤ p) (dy : ‖y - b‖ ≤ q) (x₀ : ‖a‖ ≤ r) (y₁ : ‖y‖ ≤ s) :
    |⟪x, y⟫_ℝ - ⟪a, b⟫_ℝ| ≤ p * s + r * q := by
  have h := (abs_real_inner_le_norm (x - a) y).trans
    (mul_le_mul dx y₁ (norm_nonneg _) ((norm_nonneg _).trans dx))
  have k := (abs_real_inner_le_norm a (y - b)).trans
    (mul_le_mul x₀ dy (norm_nonneg _) ((norm_nonneg _).trans x₀))
  rw [inner_sub_left] at h
  rw [inner_sub_right] at k
  exact (abs_sub_le _ _ _).trans (add_le_add h k)

private theorem velocity_error (h : ∀ᶠ s in 𝓝 t, EigenpairAt M v μ s)
    (b : Bounds M (v t) z (μ t) t) (size : ‖z‖ ≤ 1.432)
    (near : ‖v t - u‖ ≤ 0.0000551) (parallel : |⟪u, z⟫_ℝ| ≤ 0.000001) :
    ‖deriv v t - z‖ ≤ 0.0056 := by
  let y := z - ⟪v t, z⟫_ℝ • v t
  have unit := h.self_of_nhds.unit
  have perp : ⟪v t, y⟫_ℝ = 0 := by simp [y, inner_sub_right, real_inner_smul_right, unit]
  have null : shift (μ t) (M t) (v t) = 0 := by
    rw [shift_apply, h.self_of_nhds.eigen, sub_self]
  have act : shift (μ t) (M t) y = shift (μ t) (M t) z := by simp [y, null]
  have dist : ‖deriv v t - y‖ ≤ 0.00549 := by
    have low := b.gap (deriv v t - y) (by rw [inner_sub_right, tangent h, perp, sub_zero])
    have le := low.trans (real_inner_le_norm _ _)
    rw [map_sub, motion_solve h, act] at le
    have upper := le.trans (mul_le_mul_of_nonneg_left b.solve (norm_nonneg _))
    rcases (norm_nonneg (deriv v t - y)).eq_or_lt with eq | pos
    · rw [← eq]
      norm_num
    apply le_of_mul_le_mul_left _ pos
    linarith only [upper, pos]
  have align : ‖y - z‖ ≤ 0.000081 := by
    have d := (abs_real_inner_le_norm (v t - u) z).trans
      (mul_le_mul near size (norm_nonneg _) (by norm_num))
    rw [inner_sub_left] at d
    have small := (abs_sub_abs_le_abs_sub _ _).trans d
    unfold y
    rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, unit, mul_one]
    linarith only [small, parallel]
  exact (triangle dist align).trans (by norm_num)

private theorem oriented_distance (m : Measurements M u z) (f : Family M) (ht : t ∈ cell)
    (h : ∀ᶠ s in 𝓝 t, EigenpairAt M v μ s) (sign : 0 < ⟪u, v t⟫_ℝ)
    (high : 0.9661 < μ t) : ‖v t - u‖ ≤ 0.0000551 := by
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
  exact direction_error p.unit m.unit sign.le sine (by norm_num) (by norm_num)

private theorem derivative_drift (m : Measurements M u z) (f : Family M) (ht : t ∈ cell) :
    ‖deriv M t - deriv M center‖ ≤ 0.00233 := by
  have hc : MeasuredOrbit.center ∈ cell := by norm_num [cell, MeasuredOrbit.center]
  refine ((convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (f.diff₂ s).hasDerivAt.hasDerivWithinAt) m.accel hc ht).trans ?_
  rw [Real.norm_eq_abs]
  have close : |t - MeasuredOrbit.center| ≤ 0.00001 := by
    rw [abs_le]
    unfold MeasuredOrbit.center
    constructor <;> linarith only [ht.1, ht.2]
  linarith only [close]

private theorem quadratic_error (m : Measurements M u z) (f : Family M) (ht : t ∈ cell)
    {w : E} (near : ‖w - z‖ ≤ 0.0056) (size : ‖w‖ ≤ 1.438) :
    |⟪w, deriv M t w⟫_ℝ - ⟪z, deriv M center z⟫_ℝ| ≤ 0.0725 := by
  have d := ((deriv M t).le_of_opNorm_le (m.speed t ht) (w - z)).trans
    (mul_le_mul_of_nonneg_left near (by norm_num))
  rw [map_sub] at d
  have δ := ((deriv M t - deriv M center).le_of_opNorm_le (derivative_drift m f ht) z).trans
    (mul_le_mul_of_nonneg_left m.size (by norm_num))
  rw [sub_apply] at δ
  have act := ((deriv M t).le_of_opNorm_le (m.speed t ht) w).trans
    (mul_le_mul_of_nonneg_left size (by norm_num))
  exact (pairing_error near (triangle d δ) m.size act).trans (by norm_num)

private theorem signed_comparison (m : Measurements M u z) (f : Family M) (ht : t ∈ cell)
    (h : ∀ᶠ s in 𝓝 t, EigenpairAt M v μ s) (sign : 0 < ⟪u, v t⟫_ℝ)
    (high : 0.9661 < μ t) (data : SignedCenter M B u z) (op : ‖B‖ ≤ 1657 / 60)
    (drift : ‖deriv (deriv M) t u - deriv (deriv M) center u‖ ≤ 0.0091)
    (identity : ThirdIdentity M B μ u t) :
    ⟪v t, deriv (deriv (deriv M)) t (v t)⟫_ℝ +
      6 * (⟪deriv v t, deriv (deriv M) t (v t)⟫_ℝ + ⟪deriv v t, deriv M t (deriv v t)⟫_ℝ -
        deriv μ t * ‖deriv v t‖ ^ 2) ∈ Icc (-2.95) (-1.21) := by
  have b := m.bounds f ht h sign high
  have near := oriented_distance m f ht h sign high
  have vel := velocity_error h b m.size near data.parallel
  have size : ‖deriv v t‖ ≤ 1.438 :=
    (norm_le_norm_sub_add _ z).trans ((add_le_add vel m.size).trans (by norm_num))
  have change := ((deriv (deriv M) t).le_of_opNorm_le (m.accel t ht) (v t - u)).trans
    (mul_le_mul_of_nonneg_left near (by norm_num))
  rw [map_sub] at change
  have dy : ‖deriv (deriv M) t (v t) - deriv (deriv M) center u‖ ≤ 0.022 :=
    (triangle change drift).trans (by norm_num)
  have action : ‖deriv (deriv M) t (v t)‖ ≤ 2.197 :=
    (norm_le_norm_sub_add _ _).trans ((add_le_add dy m.second).trans (by norm_num))
  have dx := (B.le_of_opNorm_le op (v t - u)).trans
    (mul_le_mul_of_nonneg_left near (by norm_num))
  rw [map_sub] at dx
  have fixed := pairing_error dx dy data.generator action
  have mixed := pairing_error vel dy m.size action
  have quad := quadratic_error m f ht vel size
  have sl : |deriv μ t * ‖deriv v t‖ ^ 2| ≤ 0.0001 * 1.438 ^ 2 := by
    rw [(eigenvalue_deriv h).deriv, abs_mul, abs_of_nonneg (sq_nonneg ‖deriv v t‖)]
    exact mul_le_mul b.slope (pow_le_pow_left₀ (norm_nonneg _) size 2)
      (sq_nonneg _) (by norm_num)
  rw [identity v h sign high]
  constructor <;> linarith only [data.variation.1, data.variation.2, abs_le.mp fixed,
    abs_le.mp mixed, abs_le.mp quad, abs_le.mp sl]

private theorem signed_log {a d e j : ℝ} (value : a ∈ Icc 1.03219 1.03231)
    (slope : |d| ≤ 0.0001) (curve : |e| ≤ 2.01) (jet : j ∈ Icc (-2.95) (-1.21)) :
    (j / a - 3 * (e / a) * (d / a) + 2 * (d / a) ^ 3) / 2 ∈ Icc (-1.43) (-0.58) := by
  have pos : 0 < a := by linarith only [value.1]
  have div {x y : ℝ} (b : |x| ≤ y) : |x / a| ≤ y := by
    rw [abs_div, abs_of_pos pos, div_le_iff₀ pos]
    exact b.trans (le_mul_of_one_le_right ((abs_nonneg _).trans b) (by linarith only [value.1]))
  have lower : -2.859 ≤ j / a := by
    rw [le_div_iff₀ pos]
    linarith only [value.1, jet.1]
  have upper : j / a ≤ -1.17 := by
    rw [div_le_iff₀ pos]
    linarith only [value.2, jet.2]
  have mixed : |3 * (e / a) * (d / a)| ≤ 3 * 2.01 * 0.0001 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (div curve) (by norm_num)) (div slope)
      (abs_nonneg _) (by norm_num)
  have cube : |2 * (d / a) ^ 3| ≤ 2 * 0.0001 ^ 3 := by
    rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (div slope) 3)
      (by norm_num)
  constructor <;> linarith only [lower, upper, abs_le.mp mixed, abs_le.mp cube]

variable [CompleteSpace E]
  (m : Measurements M u z) (f : Family M)
  (edge : ∀ t, IsLeast {a : ℝ | ∀ x : E, ⟪x, M t x⟫_ℝ ≤ a * ‖x‖ ^ 2} (μ t))

include m f edge

/-- Both third derivatives are strictly negative. The least form bound
provides the oriented branch, so a numerical eigenvector is unnecessary. -/
theorem frontier_signed_third (ht : t ∈ cell)
    (data : SignedCenter M B u z) (op : ‖B‖ ≤ 1657 / 60)
    (drift : ‖deriv (deriv M) t u - deriv (deriv M) center u‖ ≤ 0.0091)
    (identity : ThirdIdentity M B μ u t) :
    ∃ j k : ℝ, HasDerivAt (deriv (deriv μ)) j t ∧ j ∈ Icc (-2.95) (-1.21) ∧
      HasDerivAt (deriv (deriv (fun s => Real.log (μ s) / 2))) k t ∧
      k ∈ Icc (-1.43) (-0.58) := by
  obtain ⟨v, hv⟩ := trial_selection (c := 0.9661) m.unit (fun s _ ha => (edge s).2 ha)
    (fun s => (edge s).1) (fun _ hs => m.neighborhood f hs)
  obtain ⟨h, sign⟩ := hv t ht
  have upper := (edge t).1 u
  rw [m.unit, one_pow, mul_one] at upper
  have high := (m.neighborhood f ht).self_of_nhds.2.2.2.trans_le upper
  have b := m.bounds f ht h sign high
  have jet := signed_comparison m f ht h sign high data op drift identity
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
  refine ⟨_, _, d₃, jet, log_third h dd d₃ (lt_trans (by norm_num) high),
    signed_log b.value ?_ curve jet⟩
  rw [(eigenvalue_deriv h).deriv]
  exact b.slope

/-- Negative acceleration of the selected peak time. The derivative
bounds on time use the same rate units as the inverse slope law. -/
theorem frontier_signed_acceleration {T : ℝ → ℝ} {r : ℝ} (ht : T r ∈ cell)
    (data : SignedCenter M B u z) (op : ‖B‖ ≤ 1657 / 60)
    (drift : ‖deriv (deriv M) (T r) u - deriv (deriv M) center u‖ ≤ 0.0091)
    (identity : ThirdIdentity M B μ u (T r))
    (speed : ∀ᶠ q in 𝓝 r, HasDerivAt T
      (-deriv (deriv (fun s => Real.log (μ s) / 2)) (T q))⁻¹ q)
    (bounds : deriv T r ∈ Icc 1 (100 / 49)) :
    HasDerivAt (deriv T)
      (deriv (deriv (deriv (fun s => Real.log (μ s) / 2))) (T r) * (deriv T r) ^ 3) r ∧
      deriv (deriv T) r ∈ Icc (-12.2) (-0.58) := by
  obtain ⟨_, k, _, _, third, small⟩ := frontier_signed_third m f edge ht data op drift identity
  have nz : deriv (deriv (fun s => Real.log (μ s) / 2)) (T r) ≠ 0 := by
    intro zero
    have d := speed.self_of_nhds.deriv
    rw [zero, neg_zero, inv_zero] at d
    linarith only [d, bounds.1]
  have acc := peak_acceleration nz third speed
  have pos : 0 ≤ deriv T r := by linarith only [bounds.1]
  have lo : 1 ≤ deriv T r ^ 3 := one_le_pow₀ bounds.1
  have hi := pow_le_pow_left₀ pos bounds.2 3
  rw [third.deriv, acc.deriv]
  refine ⟨acc, ?_, ?_⟩
  · linarith only [hi, mul_le_mul_of_nonneg_right small.1 (pow_nonneg pos 3)]
  linarith only [lo, mul_le_mul_of_nonneg_right small.2 (pow_nonneg pos 3)]

end
end Navier.Analysis.PeakFrontier

/-- info: 'Navier.Analysis.PeakFrontier.frontier_signed_third' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakFrontier.frontier_signed_third

/-- info: 'Navier.Analysis.PeakFrontier.frontier_signed_acceleration' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.PeakFrontier.frontier_signed_acceleration
