import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
A positive reference velocity floor and separated slopes give an inverse-square
squared velocity error for bounded-slope timed panels. An action gap follows
when action stability controls that error.
-/

open MeasureTheory Set
open scoped BigOperators Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.CurvatureGap

noncomputable section

/-- A lower bound on slope separation in physical time, in either turning direction. -/
def ChangingSlope (slope : ℝ → ℝ) (κ a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, κ * |t - u| ≤ |slope t - slope u|

/-- A signed upper bound on the derivative supplies the separation used for a decreasing
reference slope in the five-cell calculation. -/
theorem changingSlope_of_deriv_le_neg {slope : ℝ → ℝ} {κ a b : ℝ}
    (hc : ContinuousOn slope (Icc a b)) (hd : DifferentiableOn ℝ slope (Ioo a b))
    (hr : ∀ t ∈ Ioo a b, deriv slope t ≤ -κ) : ChangingSlope slope κ a b := by
  have ordered (t u : ℝ) (ht : t ∈ Icc a b) (hu : u ∈ Icc a b) (htu : t ≤ u) :
      κ * |t - u| ≤ |slope t - slope u| := by
    have h := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hc
      (by simpa only [interior_Icc] using hd) (by simpa only [interior_Icc] using hr)
      t ht u hu htu
    rw [abs_of_nonpos (sub_nonpos.mpr htu)]
    linarith [le_abs_self (slope t - slope u)]
  intro t ht u hu
  rcases le_total t u with h | h
  · exact ordered t u ht hu h
  · simpa only [abs_sub_comm u t, abs_sub_comm (slope u) (slope t)] using ordered u t hu ht h

/-- The second moment about the midpoint gives the sharp constant for affine slopes. -/
theorem centered_second_moment (a b : ℝ) :
    (∫ t in a..b, (t - (a + b) / 2) ^ 2) = (b - a) ^ 3 / 12 := by
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ 2), integral_pow]
  ring

/-- Reflection pairs opposite times. An affine slope with derivative of
magnitude κ attains `1/12` when the comparison is its midpoint value. -/
theorem scalar_variance_bound {slope : ℝ → ℝ} {κ a b : ℝ} (k : ℝ)
    (hab : a ≤ b) (hκ : 0 ≤ κ) (hchange : ChangingSlope slope κ a b)
    (hint : IntervalIntegrable (fun t => (slope t - k) ^ 2) volume a b) :
    κ ^ 2 * (b - a) ^ 3 / 12 ≤ ∫ t in a..b, (slope t - k) ^ 2 := by
  let error := fun t => (slope t - k) ^ 2
  have hreflect : IntervalIntegrable (fun t => error (a + b - t)) volume a b := by
    simpa only [add_sub_cancel_left, add_sub_cancel_right] using
      (hint.comp_sub_left (a + b)).symm
  have hsum := hint.add hreflect
  have hmid : IntervalIntegrable (fun t : ℝ => (2 * κ ^ 2) * (t - (a + b) / 2) ^ 2)
      volume a b :=
    ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).intervalIntegrable ..
  have hle := intervalIntegral.integral_mono_on hab hmid hsum (by
    intro t ht
    have hu : a + b - t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hpair : (κ * (t - (a + b - t))) ^ 2 ≤ (slope t - slope (a + b - t)) ^ 2 :=
      sq_le_sq.mpr (by simpa only [abs_mul, abs_of_nonneg hκ] using hchange t ht _ hu)
    change _ ≤ (slope t - k) ^ 2 + (slope (a + b - t) - k) ^ 2
    nlinarith only [hpair, sq_nonneg (slope t + slope (a + b - t) - 2 * k)])
  have heq : (∫ t in a..b, error (a + b - t)) = ∫ t in a..b, error t := by
    rw [intervalIntegral.integral_comp_sub_left]
    simp
  rw [intervalIntegral.integral_const_mul, centered_second_moment,
    intervalIntegral.integral_add hint hreflect, heq] at hle
  dsimp [error] at hle
  linarith

/-- The reference velocity is `(x, x * s)`. Its squared distance to any velocity
`(u, k * u)` on the competing line dominates its squared normal component.
The clock rate `u` may vanish or have either sign. -/
theorem line_projection_bound {a x s k K : ℝ} (u : ℝ) (ha : 0 ≤ a) (hx : a ≤ x)
    (hk : |k| ≤ K) :
    a ^ 2 / (1 + K ^ 2) * (s - k) ^ 2 ≤ (x - u) ^ 2 + (x * s - k * u) ^ 2 := by
  have hK : 0 ≤ K := (abs_nonneg k).trans hk
  have hksq : k ^ 2 ≤ K ^ 2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg hK] using hk)
  have hxsq : a ^ 2 ≤ x ^ 2 := (sq_le_sq₀ ha (ha.trans hx)).mpr hx
  have hn : a ^ 2 * (s - k) ^ 2 ≤ x ^ 2 * (s - k) ^ 2 :=
    mul_le_mul_of_nonneg_right hxsq (sq_nonneg _)
  have herr : 0 ≤ (x - u) ^ 2 + (x * s - k * u) ^ 2 := by positivity
  have hden := mul_le_mul_of_nonneg_right (add_le_add_left hksq 1) herr
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1 + K ^ 2)]
  nlinarith only [hn, hden, sq_nonneg ((x - u) + k * (x * s - k * u))]

/-- A geometric line equation implies the velocity line equation almost everywhere on
the physical panel. The identity of derivatives holds throughout its open interior. -/
theorem velocity_on_line_of_affine_trace {x y : ℝ → ℝ} {a b c k : ℝ}
    (hline : EqOn y (fun t => c + k * x t) (Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Ioc a b), deriv y t = k * deriv x t := by
  apply ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
  have heq : y =ᶠ[𝓝 t] (fun u => c + k * x u) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using hline (Ioo_subset_Icc_self hu)
  rw [heq.deriv_eq, deriv_const_add, deriv_const_mul_field]

/-- Reference velocity on the observed prefix is `(first t, first t * slope t)`. -/
structure TurningReference (τ a κ : ℝ) where
  first : ℝ → ℝ
  slope : ℝ → ℝ
  floor_pos : 0 < a
  rate_pos : 0 < κ
  first_ge : ∀ t ∈ Icc 0 τ, a ≤ first t
  continuous_slope : ContinuousOn slope (Icc 0 τ)
  changing : ChangingSlope slope κ 0 τ

/-- Physical velocities on `P` straight, bounded-slope panels. Only knots `0,…,P` and
slopes `0,…,P-1` are used. Equal knots and arbitrary pauses within a panel are allowed. -/
structure LinePanels (P : ℕ) (K : ℝ) where
  first : ℝ → ℝ
  second : ℝ → ℝ
  knot : ℕ → ℝ
  slope : ℕ → ℝ
  start : knot 0 = 0
  ordered : MonotoneOn knot (Iic P)
  slope_bound : ∀ i < P, |slope i| ≤ K
  on_line : ∀ i < P, ∀ᵐ t ∂volume.restrict (Ioc (knot i) (knot (i + 1))),
    second t = slope i * first t

variable {P : ℕ} {τ a κ K : ℝ}

/-- The endpoint of a panel after clipping to the observation prefix. -/
def LinePanels.clippedKnot (p : LinePanels P K) (τ : ℝ) (i : ℕ) : ℝ := min (p.knot i) τ

/-- Physical duration of a listed panel after clipping. -/
def LinePanels.duration (p : LinePanels P K) (τ : ℝ) (i : ℕ) : ℝ :=
  p.clippedKnot τ (i + 1) - p.clippedKnot τ i

private theorem clipped_step (p : LinePanels P K) (τ : ℝ) {i : ℕ} (hi : i < P) :
    p.clippedKnot τ i ≤ p.clippedKnot τ (i + 1) :=
  min_le_min_right τ (p.ordered hi.le hi (Nat.le_succ i))

private theorem clipped_interval_subset (p : LinePanels P K) {τ : ℝ} (hτ : 0 ≤ τ)
    {i : ℕ} (hi : i < P) :
    Icc (p.clippedKnot τ i) (p.clippedKnot τ (i + 1)) ⊆ Icc 0 τ := by
  have hstart : 0 ≤ p.knot i := p.start ▸ p.ordered (Nat.zero_le P) hi.le (Nat.zero_le i)
  exact Icc_subset_Icc (le_min hstart hτ) (min_le_right ..)

theorem LinePanels.sum_durations (p : LinePanels P K) (hτ : 0 ≤ τ) (hcover : τ ≤ p.knot P) :
    ∑ i ∈ Finset.range P, p.duration τ i = τ := by
  calc
    _ = p.clippedKnot τ P - p.clippedKnot τ 0 := Finset.sum_range_sub (p.clippedKnot τ) P
    _ = τ := by simp [clippedKnot, p.start, hτ, hcover]

theorem LinePanels.cube_le_sum_cubed_durations (p : LinePanels P K) (hτ : 0 ≤ τ)
    (hcover : τ ≤ p.knot P) :
    τ ^ 3 / (P : ℝ) ^ 2 ≤ ∑ i ∈ Finset.range P, p.duration τ i ^ 3 := by
  have hd (i : ℕ) (hi : i ∈ Finset.range P) : 0 ≤ p.duration τ i :=
    sub_nonneg.mpr (clipped_step p τ (Finset.mem_range.mp hi))
  simpa only [p.sum_durations hτ hcover, Finset.card_range] using
    pow_sum_div_card_le_sum_pow hd 2

/-- Squared Euclidean difference of actual velocity and reference velocity, in physical time. -/
def velocityError (r : TurningReference τ a κ) (p : LinePanels P K) (t : ℝ) : ℝ :=
  (r.first t - p.first t) ^ 2 + (r.first t * r.slope t - p.second t) ^ 2

/-- Coefficient of the sum of cubed durations in the prefix velocity estimate. -/
def gapCoefficient (a κ K : ℝ) : ℝ := a ^ 2 / (1 + K ^ 2) * κ ^ 2 / 12

theorem gapCoefficient_pos (ha : 0 < a) (hκ : 0 < κ) (K : ℝ) : 0 < gapCoefficient a κ K := by
  unfold gapCoefficient
  positivity

private theorem error_integrable_on_panel (r : TurningReference τ a κ) (p : LinePanels P K)
    (hτ : 0 ≤ τ) (hint : IntervalIntegrable (velocityError r p) volume 0 τ)
    (i : ℕ) (hi : i < P) : IntervalIntegrable (velocityError r p) volume
      (p.clippedKnot τ i) (p.clippedKnot τ (i + 1)) := by
  apply hint.mono_set
  rw [uIcc_of_le (clipped_step p τ hi), uIcc_of_le hτ]
  exact clipped_interval_subset p hτ hi

/-- Each clipped panel pays the sharp scalar-variance bound times the normal projection
factor. The estimate also holds for a panel entirely past the observation time. -/
theorem panel_velocity_gap (r : TurningReference τ a κ) (p : LinePanels P K)
    (hτ : 0 ≤ τ) (hint : IntervalIntegrable (velocityError r p) volume 0 τ)
    (i : ℕ) (hi : i < P) :
    gapCoefficient a κ K * p.duration τ i ^ 3 ≤
      ∫ t in p.clippedKnot τ i..p.clippedKnot τ (i + 1), velocityError r p t := by
  let l := p.clippedKnot τ i
  let u := p.clippedKnot τ (i + 1)
  let k := p.slope i
  have hlu : l ≤ u := clipped_step p τ hi
  have hsub : Icc l u ⊆ Icc 0 τ := clipped_interval_subset p hτ hi
  have hs : IntervalIntegrable (fun t => (r.slope t - k) ^ 2) volume l u :=
    (((r.continuous_slope.mono hsub).sub continuousOn_const).pow 2).intervalIntegrable_of_Icc hlu
  have hvar := scalar_variance_bound k hlu r.rate_pos.le
    (fun t ht v hv => r.changing t (hsub ht) v (hsub hv)) hs
  have hsub' : Ioc l u ⊆ Ioc (p.knot i) (p.knot (i + 1)) := by
    intro t ht
    have htτ : t ≤ τ := ht.2.trans (min_le_right ..)
    exact ⟨lt_of_not_ge (fun h => ht.1.not_ge (le_min h htτ)), ht.2.trans (min_le_left ..)⟩
  have hline := ae_restrict_of_ae_restrict_of_subset hsub' (p.on_line i hi)
  have hproj : (∫ t in l..u, a ^ 2 / (1 + K ^ 2) * (r.slope t - k) ^ 2) ≤
      ∫ t in l..u, velocityError r p t := by
    apply intervalIntegral.integral_mono_ae_restrict hlu (hs.const_mul _)
      (error_integrable_on_panel r p hτ hint i hi)
    apply ae_restrict_of_ae_eq_of_ae_restrict Ioc_ae_eq_Icc
    filter_upwards [hline, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t he ht
    simpa only [velocityError, he] using
      line_projection_bound (p.first t) r.floor_pos.le (r.first_ge t (hsub (Ioc_subset_Icc_self ht)))
        (p.slope_bound i hi) (s := r.slope t)
  rw [intervalIntegral.integral_const_mul] at hproj
  calc
    _ = a ^ 2 / (1 + K ^ 2) * (κ ^ 2 * (u - l) ^ 3 / 12) := by
      unfold gapCoefficient LinePanels.duration
      dsimp [u, l]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hvar (by positivity)).trans hproj

/-- The panel error integrals add to the actual squared velocity error on the whole
prefix, even when clipping deletes panels or a clock pauses on a set of positive measure. -/
theorem cubed_durations_le_velocity_error (r : TurningReference τ a κ) (p : LinePanels P K)
    (hτ : 0 ≤ τ) (hcover : τ ≤ p.knot P)
    (hint : IntervalIntegrable (velocityError r p) volume 0 τ) :
    gapCoefficient a κ K * (∑ i ∈ Finset.range P, p.duration τ i ^ 3) ≤
      ∫ t in (0 : ℝ)..τ, velocityError r p t := by
  calc
    _ = ∑ i ∈ Finset.range P, gapCoefficient a κ K * p.duration τ i ^ 3 := Finset.mul_sum ..
    _ ≤ ∑ i ∈ Finset.range P,
          ∫ t in p.clippedKnot τ i..p.clippedKnot τ (i + 1), velocityError r p t :=
      Finset.sum_le_sum fun i hi => panel_velocity_gap r p hτ hint i (Finset.mem_range.mp hi)
    _ = _ := by
      rw [intervalIntegral.sum_integral_adjacent_intervals (error_integrable_on_panel r p hτ hint)]
      simp [LinePanels.clippedKnot, p.start, hτ, hcover]

/-- The squared prefix velocity error costs at least a fixed positive constant over `P²`
for every positive observation time. -/
theorem inverse_square_velocity_gap (r : TurningReference τ a κ) (p : LinePanels P K)
    (hτ : 0 ≤ τ) (hcover : τ ≤ p.knot P)
    (hint : IntervalIntegrable (velocityError r p) volume 0 τ) :
    gapCoefficient a κ K * τ ^ 3 / (P : ℝ) ^ 2 ≤ ∫ t in (0 : ℝ)..τ, velocityError r p t := by
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (p.cube_le_sum_cubed_durations hτ hcover)
    (gapCoefficient_pos r.floor_pos r.rate_pos K).le).trans
      (cubed_durations_le_velocity_error r p hτ hcover hint)

/-- A feasible optimal reference and a quadratic deficit along its feasible mixtures
give the required stability. Letting the competitor's mixture weight tend to zero
retains the full coefficient of the squared velocity error. -/
theorem stability_of_optimal_mixtures (r : TurningReference τ a κ) (p : LinePanels P K)
    (mixedAction : ℝ → ℝ) {σ action referenceAction : ℝ}
    (hmin : ∀ h ∈ Ioo (0 : ℝ) 1, referenceAction ≤ mixedAction h)
    (hmix : ∀ h ∈ Ioo (0 : ℝ) 1, mixedAction h ≤
      (1 - h) * referenceAction + h * action -
        h * (1 - h) * (σ * ∫ t in (0 : ℝ)..τ, velocityError r p t)) :
    σ * (∫ t in (0 : ℝ)..τ, velocityError r p t) ≤ action - referenceAction := by
  let D := σ * ∫ t in (0 : ℝ)..τ, velocityError r p t
  have hnear : Ioo (0 : ℝ) 1 ⊆ {h : ℝ | (1 - h) * D ≤ action - referenceAction} := by
    intro h hh
    have hb : referenceAction ≤ (1 - h) * referenceAction + h * action - h * (1 - h) * D :=
      (hmin h hh).trans (hmix h hh)
    exact le_of_mul_le_mul_left (a := h) (by nlinarith only [hb]) hh.1
  have hclosed : IsClosed {h : ℝ | (1 - h) * D ≤ action - referenceAction} :=
    isClosed_le ((continuous_const.sub continuous_id).mul continuous_const) continuous_const
  have hzero : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  have hlim : (1 - (0 : ℝ)) * D ≤ action - referenceAction := closure_minimal hnear hclosed hzero
  simpa only [sub_zero, one_mul, D] using hlim

/-- An action that controls the squared prefix velocity error inherits the panel gap.
The stability coefficient belongs to the physical action and reference in the premise. -/
theorem action_gap_of_stability (r : TurningReference τ a κ) (p : LinePanels P K)
    (hτ : 0 ≤ τ) (hcover : τ ≤ p.knot P)
    (hint : IntervalIntegrable (velocityError r p) volume 0 τ)
    {σ action referenceAction : ℝ} (hσ : 0 < σ)
    (stability : σ * (∫ t in (0 : ℝ)..τ, velocityError r p t) ≤ action - referenceAction) :
    referenceAction + σ * gapCoefficient a κ K * τ ^ 3 / (P : ℝ) ^ 2 ≤ action := by
  have h := (mul_le_mul_of_nonneg_left (inverse_square_velocity_gap r p hτ hcover hint) hσ.le).trans
    stability
  calc
    _ = referenceAction + σ * (gapCoefficient a κ K * τ ^ 3 / (P : ℝ) ^ 2) := by ring
    _ ≤ _ := by linarith only [h]

/-- A budget within `δ` of the reference action forces a lower bound on the number
of listed geometric panels. -/
theorem panel_count_of_budget (r : TurningReference τ a κ) (p : LinePanels P K)
    (hτ : 0 < τ) (hcover : τ ≤ p.knot P)
    (hint : IntervalIntegrable (velocityError r p) volume 0 τ)
    {σ action referenceAction δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    (stability : σ * (∫ t in (0 : ℝ)..τ, velocityError r p t) ≤ action - referenceAction)
    (hbudget : action ≤ referenceAction + δ) :
    σ * gapCoefficient a κ K * τ ^ 3 / δ ≤ (P : ℝ) ^ 2 := by
  have hP : P ≠ 0 := by
    intro hp
    subst P
    exact hτ.not_ge (p.start ▸ hcover)
  have hgap := action_gap_of_stability r p hτ.le hcover hint hσ stability
  have hle : σ * gapCoefficient a κ K * τ ^ 3 / (P : ℝ) ^ 2 ≤ δ := by
    linarith only [hgap, hbudget]
  apply (div_le_iff₀ hδ).mpr
  rw [mul_comm ((P : ℝ) ^ 2) δ]
  exact (div_le_iff₀ (by positivity)).mp hle

/-- The constants from the five-cell prefix. The premise is the physical
factor-four velocity estimate for the stated reference and competitor. -/
theorem five_cell_action_gap_of_stability
    (r : TurningReference (1 / 16) (4 / 5) (1 / 128)) (p : LinePanels P 3)
    (hcover : 1 / 16 ≤ p.knot P)
    (hint : IntervalIntegrable (velocityError r p) volume 0 (1 / 16))
    {action referenceAction : ℝ}
    (stability : (∫ t in (0 : ℝ)..(1 / 16), velocityError r p t) ≤
      4 * (action - referenceAction)) :
    referenceAction + (8 / (125 * 4 * 12 * 128 ^ 2 * 16 ^ 3)) / (P : ℝ) ^ 2 ≤ action := by
  have h := action_gap_of_stability r p (by norm_num) hcover hint
    (σ := 1 / 4) (action := action) (referenceAction := referenceAction)
    (by norm_num) (by linarith only [stability])
  norm_num [gapCoefficient] at h ⊢
  exact h

namespace Control

/-- Both reference components are positive and the slope rises at unit rate. -/
def affineReference : TurningReference 1 1 1 where
  first := fun _ => 1
  slope := fun t => t + 1 / 2
  floor_pos := zero_lt_one
  rate_pos := zero_lt_one
  first_ge := fun _ _ => le_rfl
  continuous_slope := continuous_id.continuousOn.add continuousOn_const
  changing := by
    intro t _ u _
    simp

/-- A single diagonal panel uses the pointwise orthogonal projection of the reference
velocity as its clock. Its two velocity components have mean one on the unit interval. -/
def diagonalPanel : LinePanels 1 1 where
  first := fun t => (3 + 2 * t) / 4
  second := fun t => (3 + 2 * t) / 4
  knot := fun i => (i : ℝ)
  slope := fun _ => 1
  start := Nat.cast_zero
  ordered := fun _ _ _ _ h => Nat.cast_le.mpr h
  slope_bound := by simp
  on_line := by simp

/-- The full one-panel velocity bound is attained, with exact positive cost `1/24`. -/
theorem affine_diagonal_attains :
    (∫ t in (0 : ℝ)..1, velocityError affineReference diagonalPanel t) = gapCoefficient 1 1 1 ∧
      gapCoefficient 1 1 1 = 1 / 24 := by
  constructor
  · calc
      _ = ∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) * (t - (0 + 1) / 2) ^ 2 := by
        apply intervalIntegral.integral_congr
        intro t _
        unfold velocityError affineReference diagonalPanel
        dsimp only
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, centered_second_moment]
        norm_num [gapCoefficient]
  · norm_num [gapCoefficient]

/-- The reference velocity (t, t²) and horizontal velocity (t, 0) have
fifth-order squared error at the vanishing first component. -/
theorem turning_at_zero_speed (h : ℝ) (hh : 0 ≤ h) :
    ChangingSlope (fun t => t) 1 0 h ∧
    (¬ ∃ a > 0, ∀ t ∈ Icc 0 h, a ≤ t) ∧
    (∫ t in (0 : ℝ)..h, (t - t) ^ 2 + (t * t - 0) ^ 2) = h ^ 5 / 5 := by
  refine ⟨fun t _ u _ => by simp, ?_, ?_⟩
  · rintro ⟨a, positive, floor⟩
    exact positive.not_ge (floor 0 ⟨le_rfl, hh⟩)
  · calc
      _ = ∫ t in (0 : ℝ)..h, t ^ 4 :=
        intervalIntegral.integral_congr (fun t _ => by ring)
      _ = _ := by rw [integral_pow]; norm_num

end Control

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.CurvatureGap
