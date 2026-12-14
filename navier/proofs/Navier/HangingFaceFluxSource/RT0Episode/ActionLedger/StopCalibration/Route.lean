import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Lower

/-! # The calibrated route

Take coefficients `a, b, c` continuous and elliptic on `[0, 1]` and a momentum `s` with
`s² < c` there. The calibrated slope `u_s` and the length density `ψ = F(x, u_s)` are
continuous and `ψ > 0`. If the total rise `∫₀¹ u_s` is one, the graph `y = ∫₀ˣ u_s` joins
`(0, 0)` to `(1, 1)`. Run it at constant metric speed `ℓ/τ`, `ℓ = ∫₀¹ ψ`, on `[0, τ]`
through the inverse of the metric arclength, and stop at `(1, 1)` afterwards. The result is a
Lipschitz route in the unit square with forward rates. It reaches `x₁ = 1` exactly at `τ`, its
form equals `(ℓ/τ)²` on `(0, τ)`, its rates vanish after `τ`, and `ℓ = ∫₀¹ φ_s + s`. So it
attains the calibrated bound of `calibration_action`. Where `u_s` is not differentiable, the
velocity of the route is not differentiable at the corresponding time.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Route

open PotentialLower (Coord rate AC)
open Slope

noncomputable section

/-- Coefficients and momentum for which the calibrated route is built on `[0, 1]`. -/
structure Admissible (a b c : ℝ → ℝ) (s : ℝ) : Prop where
  ca : ContinuousOn a (Icc 0 1)
  cb : ContinuousOn b (Icc 0 1)
  cc : ContinuousOn c (Icc 0 1)
  elliptic : ∀ x ∈ Icc (0 : ℝ) 1, Elliptic (a x) (b x) (c x)
  below : ∀ x ∈ Icc (0 : ℝ) 1, s ^ 2 < c x

/-- The calibrated slope `u_s(x)`. -/
def slopeAt (a b c : ℝ → ℝ) (s x : ℝ) : ℝ := slope (a x) (b x) (c x) s

/-- The metric length density `ψ(x) = F(x, u_s(x))` of the calibrated graph. -/
def speedAt (a b c : ℝ → ℝ) (s x : ℝ) : ℝ := length (a x) (b x) (c x) (slopeAt a b c s x)

/-- `φ_s(x) = min_{u ≥ 0} (F(x, u) - su)`. -/
def costAt (a b c : ℝ → ℝ) (s x : ℝ) : ℝ := cost (a x) (b x) (c x) s

variable {a b c : ℝ → ℝ} {s : ℝ}

namespace Admissible

theorem root_continuousOn (h : Admissible a b c s) :
    ContinuousOn (fun x => root (a x) (b x) (c x) s) (Icc 0 1) := by
  have c0 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : c x ≠ 0 := (h.elliptic x hx).c_pos.ne'
  have σ0 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : Real.sqrt (c x - s ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (by linarith [h.below x hx])).ne'
  exact (h.cb.neg.div h.cc c0).add ((continuousOn_const.mul
    (Real.continuous_sqrt.comp_continuousOn ((h.ca.mul h.cc).sub (h.cb.pow 2)))).div
    (h.cc.mul (Real.continuous_sqrt.comp_continuousOn (h.cc.sub continuousOn_const)))
    fun x hx => mul_ne_zero (c0 x hx) (σ0 x hx))

theorem slope_continuousOn (h : Admissible a b c s) : ContinuousOn (slopeAt a b c s) (Icc 0 1) :=
  continuousOn_const.sup h.root_continuousOn

theorem speed_continuousOn (h : Admissible a b c s) :
    ContinuousOn (speedAt a b c s) (Icc 0 1) := by
  have hu := h.slope_continuousOn
  exact Real.continuous_sqrt.comp_continuousOn
    ((h.ca.add ((continuousOn_const.mul h.cb).mul hu)).add (h.cc.mul (hu.pow 2)))

theorem cost_continuousOn (h : Admissible a b c s) : ContinuousOn (costAt a b c s) (Icc 0 1) :=
  h.speed_continuousOn.sub (continuousOn_const.mul h.slope_continuousOn)

theorem speed_pos (h : Admissible a b c s) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < speedAt a b c s x :=
  (h.elliptic x hx).length_pos _

end Admissible

theorem slopeAt_nonneg (x : ℝ) : 0 ≤ slopeAt a b c s x := le_max_left _ _

/-! ## Arclength and clock -/

/-- `Φ(x) = ∫₀ˣ ψ`, with `ψ` frozen outside `[0, 1]`. -/
def arc (a b c : ℝ → ℝ) (s x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, frozen (speedAt a b c s) y

/-- `Y(x) = ∫₀ˣ u_s`, with `u_s` frozen outside `[0, 1]`. -/
def height (a b c : ℝ → ℝ) (s x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, frozen (slopeAt a b c s) y

namespace Admissible

theorem frozen_speed_pos (h : Admissible a b c s) (x : ℝ) :
    0 < frozen (speedAt a b c s) x :=
  h.speed_pos ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem arc_hasDerivAt (h : Admissible a b c s) (x : ℝ) :
    HasDerivAt (arc a b c s) (frozen (speedAt a b c s) x) x :=
  ((frozen_continuous h.speed_continuousOn).integral_hasStrictDerivAt 0 x).hasDerivAt

theorem height_hasDerivAt (h : Admissible a b c s) (x : ℝ) :
    HasDerivAt (height a b c s) (frozen (slopeAt a b c s) x) x :=
  ((frozen_continuous h.slope_continuousOn).integral_hasStrictDerivAt 0 x).hasDerivAt

theorem arc_strictMono (h : Admissible a b c s) : StrictMono (arc a b c s) :=
  strictMono_of_hasDerivAt_pos h.arc_hasDerivAt h.frozen_speed_pos

theorem height_monotone (h : Admissible a b c s) : Monotone (height a b c s) :=
  monotone_of_hasDerivAt_nonneg h.height_hasDerivAt fun _ => slopeAt_nonneg _

theorem arc_surjective (h : Admissible a b c s) : Function.Surjective (arc a b c s) := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    h.speed_continuousOn
  set m := speedAt a b c s x₀
  have hm : 0 < m := h.speed_pos hx₀
  have floor (x : ℝ) : m ≤ frozen (speedAt a b c s) x :=
    hmin ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have gap : Monotone fun x => arc a b c s x - m * x :=
    monotone_of_hasDerivAt_nonneg (fun x => (h.arc_hasDerivAt x).sub
      ((hasDerivAt_id' x).const_mul m)) fun x => by
        simp only [Pi.zero_apply, mul_one]
        linarith [floor x]
  have zero : arc a b c s 0 = 0 := intervalIntegral.integral_same
  refine (continuous_iff_continuousAt.2 fun x => (h.arc_hasDerivAt x).continuousAt).surjective
    ?_ ?_
  · refine tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono fun x hx => ?_)
      (tendsto_id.const_mul_atTop hm)
    have g := gap hx
    simp only [zero, mul_zero, sub_zero] at g
    change m * x ≤ arc a b c s x
    linarith
  · refine tendsto_atBot_mono' atBot ((eventually_le_atBot 0).mono fun x hx => ?_)
      (tendsto_id.const_mul_atBot hm)
    have g := gap hx
    simp only [zero, mul_zero, sub_zero] at g
    change arc a b c s x ≤ m * x
    linarith

/-- The metric arclength as an order isomorphism of `ℝ`. -/
def arcIso (h : Admissible a b c s) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective _ h.arc_strictMono h.arc_surjective

theorem arcIso_symm_arc (h : Admissible a b c s) (x : ℝ) : h.arcIso.symm (arc a b c s x) = x :=
  StrictMono.orderIsoOfSurjective_symm_apply_self _ h.arc_strictMono h.arc_surjective x

theorem arc_arcIso_symm (h : Admissible a b c s) (y : ℝ) : arc a b c s (h.arcIso.symm y) = y :=
  StrictMono.orderIsoOfSurjective_self_symm_apply _ h.arc_strictMono h.arc_surjective y

/-- The clock of constant metric speed `ℓ/τ`: `x₁(t) = Φ⁻¹(ℓ t/τ)` with `ℓ = Φ(1)`. -/
def clock (h : Admissible a b c s) (τ t : ℝ) : ℝ := h.arcIso.symm (arc a b c s 1 * t / τ)

theorem clock_hasDerivAt (h : Admissible a b c s) (τ t : ℝ) :
    HasDerivAt (h.clock τ) ((frozen (speedAt a b c s) (h.clock τ t))⁻¹ * (arc a b c s 1 / τ))
      t := by
  set ℓ := arc a b c s 1
  have inv : HasDerivAt h.arcIso.symm (frozen (speedAt a b c s) (h.arcIso.symm (ℓ * t / τ)))⁻¹
      (ℓ * t / τ) :=
    HasDerivAt.of_local_left_inverse h.arcIso.symm.continuous.continuousAt
      (h.arc_hasDerivAt _) (h.frozen_speed_pos _).ne'
      (Eventually.of_forall fun y => h.arc_arcIso_symm y)
  have lin : HasDerivAt (fun t => ℓ * t / τ) (ℓ / τ) t := by
    simpa using ((hasDerivAt_id' t).const_mul ℓ).div_const τ
  exact inv.comp t lin

theorem clock_continuous (h : Admissible a b c s) (τ : ℝ) : Continuous (h.clock τ) :=
  continuous_iff_continuousAt.2 fun t => (h.clock_hasDerivAt τ t).continuousAt

theorem clock_zero (h : Admissible a b c s) (τ : ℝ) : h.clock τ 0 = 0 := by
  have z : arc a b c s 0 = 0 := intervalIntegral.integral_same
  have e := h.arcIso_symm_arc 0
  rw [z] at e
  rw [clock, mul_zero, zero_div, e]

theorem clock_tau (h : Admissible a b c s) {τ : ℝ} (hτ : 0 < τ) : h.clock τ τ = 1 := by
  rw [clock, mul_div_assoc, div_self hτ.ne', mul_one, h.arcIso_symm_arc]

theorem ell_pos (h : Admissible a b c s) : 0 < arc a b c s 1 := by
  have : arc a b c s 0 = 0 := intervalIntegral.integral_same
  rw [← this]
  exact h.arc_strictMono zero_lt_one

theorem clock_strictMono (h : Admissible a b c s) {τ : ℝ} (hτ : 0 < τ) :
    StrictMono (h.clock τ) := by
  intro t t' htt
  exact h.arcIso.symm.strictMono (by
    have := h.ell_pos
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left htt this) hτ)

theorem clock_mem (h : Admissible a b c s) {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Icc 0 τ) :
    h.clock τ t ∈ Icc (0 : ℝ) 1 := by
  have m := (h.clock_strictMono hτ).monotone
  constructor
  · rw [← h.clock_zero τ]
    exact m ht.1
  · rw [← h.clock_tau hτ]
    exact m ht.2

theorem clock_lt_one (h : Admissible a b c s) {τ t : ℝ} (hτ : 0 < τ) (ht : t < τ) :
    h.clock τ t < 1 := by
  rw [← h.clock_tau hτ]
  exact h.clock_strictMono hτ ht

/-! ## The route -/

/-- The calibrated graph on the clock up to `τ`, then stopped at `(1, 1)`. For `0 < τ` the two
pieces meet at `τ` exactly when the total rise `∫₀¹ u_s` is one, as `route_spec` assumes;
otherwise the second coordinate jumps there. -/
def route (h : Admissible a b c s) (τ : ℝ) : ℝ → Coord :=
  ActiveControls.glue τ (fun t => (h.clock τ t, height a b c s (h.clock τ t))) fun _ => (1, 1)

/-- The clock speed `x₁' = ψ(x₁)⁻¹ ℓ/τ`. -/
def clockSpeed (h : Admissible a b c s) (τ t : ℝ) : ℝ :=
  (frozen (speedAt a b c s) (h.clock τ t))⁻¹ * (arc a b c s 1 / τ)

theorem clockSpeed_pos (h : Admissible a b c s) {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    0 < h.clockSpeed τ t :=
  mul_pos (inv_pos.2 (h.frozen_speed_pos _)) (div_pos h.ell_pos hτ)

theorem clockSpeed_continuous (h : Admissible a b c s) (τ : ℝ) :
    Continuous (h.clockSpeed τ) :=
  (((frozen_continuous h.speed_continuousOn).comp (h.clock_continuous τ)).inv₀
    fun _ => (h.frozen_speed_pos _).ne').mul continuous_const

theorem height_clock_hasDerivAt (h : Admissible a b c s) (τ t : ℝ) :
    HasDerivAt (fun t => height a b c s (h.clock τ t))
      (frozen (slopeAt a b c s) (h.clock τ t) * h.clockSpeed τ t) t :=
  (h.height_hasDerivAt _).comp t (h.clock_hasDerivAt τ t)

theorem route_rate_left (h : Admissible a b c s) {τ t : ℝ} (ht : t < τ) :
    rate (h.route τ) t =
      (h.clockSpeed τ t, frozen (slopeAt a b c s) (h.clock τ t) * h.clockSpeed τ t) := by
  rw [route, ActiveControls.rate_glue_left ht]
  simp only [rate, (h.clock_hasDerivAt τ t).deriv, (h.height_clock_hasDerivAt τ t).deriv]
  rfl

theorem route_rate_right (h : Admissible a b c s) {τ t : ℝ} (ht : τ < t) :
    rate (h.route τ) t = (0, 0) := by
  rw [route, ActiveControls.rate_glue_right ht]
  simp only [rate, deriv_const]

theorem route_left (h : Admissible a b c s) {τ t : ℝ} (ht : t ≤ τ) :
    h.route τ t = (h.clock τ t, height a b c s (h.clock τ t)) :=
  ActiveControls.glue_left ht

theorem route_right (h : Admissible a b c s) {τ t : ℝ} (ht : τ < t) : h.route τ t = (1, 1) :=
  ActiveControls.glue_right ht

theorem height_zero : height a b c s 0 = 0 := intervalIntegral.integral_same

theorem height_one :
    height a b c s 1 = ∫ x in (0 : ℝ)..1, slopeAt a b c s x := by
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  exact frozen_eq hx

/-- `ℓ = ∫₀¹ ψ = ∫₀¹ φ_s + s ∫₀¹ u_s`. -/
theorem ell_eq (h : Admissible a b c s) :
    arc a b c s 1 = (∫ x in (0 : ℝ)..1, costAt a b c s x) +
      s * ∫ x in (0 : ℝ)..1, slopeAt a b c s x := by
  have e : arc a b c s 1 = ∫ x in (0 : ℝ)..1, speedAt a b c s x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    exact frozen_eq hx
  have ic := h.cost_continuousOn.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have iu := h.slope_continuousOn.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  rw [e, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add ic
    (iu.const_mul s)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [costAt, cost, speedAt, slopeAt]
  ring

private theorem lipschitz_of_deriv {f : ℝ → Coord} {f₁ f₂ : ℝ → ℝ} {p q : ℝ}
    (h₁ : ∀ t ∈ Icc p q, HasDerivAt (fun u => (f u).1) (f₁ t) t)
    (h₂ : ∀ t ∈ Icc p q, HasDerivAt (fun u => (f u).2) (f₂ t) t)
    (c₁ : ContinuousOn f₁ (Icc p q)) (c₂ : ContinuousOn f₂ (Icc p q)) :
    ActiveControls.Lipschitz f p q := by
  obtain ⟨K, hK⟩ := CornerDominance.lipschitz_of_hasDerivAt h₁ c₁
  obtain ⟨L, hL⟩ := CornerDominance.lipschitz_of_hasDerivAt h₂ c₂
  exact ⟨max K L, hK.weaken (le_max_left _ _), hL.weaken (le_max_right _ _)⟩

/-- The calibrated route with unit rise: Lipschitz on `[0, T]` with forward rates in the unit
square, from `(0, 0)` to `(1, 1)`, reaching `x₁ = 1` exactly at `τ` with strict prefix, with form
`(ℓ/τ)²` on `(0, τ)` and zero rates on `(τ, T)`. -/
theorem route_spec (h : Admissible a b c s) {τ T : ℝ} (hτ : 0 < τ) (hT : τ < T)
    (rise : ∫ x in (0 : ℝ)..1, slopeAt a b c s x = 1) :
    ActiveControls.Lipschitz (h.route τ) 0 T ∧ AC (h.route τ) 0 T ∧ h.route τ 0 = (0, 0) ∧
      h.route τ T = (1, 1) ∧
      (∀ t ∈ Icc (0 : ℝ) T, h.route τ t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) T),
        0 ≤ (rate (h.route τ) t).1 ∧ 0 ≤ (rate (h.route τ) t).2) ∧
      h.route τ τ = (1, 1) ∧ (∀ t ∈ Ico (0 : ℝ) τ, (h.route τ t).1 < 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) τ,
        form a b c (h.route τ t) (rate (h.route τ) t) = (arc a b c s 1 / τ) ^ 2) ∧
      (∀ t ∈ Ioo τ T, rate (h.route τ) t = (0, 0)) := by
  have h1 : height a b c s 1 = 1 := by rw [height_one, rise]
  have heightMem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : height a b c s x ∈ Icc (0 : ℝ) 1 := by
    constructor
    · rw [← height_zero (a := a) (b := b) (c := c) (s := s)]
      exact h.height_monotone hx.1
    · rw [← h1]
      exact h.height_monotone hx.2
  have lipL : ActiveControls.Lipschitz
      (fun t => (h.clock τ t, height a b c s (h.clock τ t))) 0 τ :=
    lipschitz_of_deriv (fun t _ => h.clock_hasDerivAt τ t)
      (fun t _ => h.height_clock_hasDerivAt τ t) (h.clockSpeed_continuous τ).continuousOn
      ((((frozen_continuous h.slope_continuousOn).comp (h.clock_continuous τ)).mul
        (h.clockSpeed_continuous τ)).continuousOn)
  have lipR : ActiveControls.Lipschitz (fun _ => ((1, 1) : Coord)) τ T :=
    lipschitz_of_deriv (f₁ := fun _ => 0) (f₂ := fun _ => 0)
      (fun t _ => hasDerivAt_const t (1 : ℝ)) (fun t _ => hasDerivAt_const t (1 : ℝ))
      continuousOn_const continuousOn_const
  have seam : ((h.clock τ τ, height a b c s (h.clock τ τ)) : Coord) = (1, 1) := by
    rw [h.clock_tau hτ, h1]
  refine ⟨lipL.glue lipR seam, (lipL.glue lipR seam).ac (hτ.le.trans hT.le), ?_, ?_,
    fun t ht => ?_, ?_, ?_,
    fun t ht => ?_, fun t ht => ?_, fun t ht => h.route_rate_right ht.1⟩
  · rw [h.route_left hτ.le, h.clock_zero, height_zero]
  · exact h.route_right hT
  · rcases le_or_gt t τ with h' | h'
    · rw [h.route_left h']
      have m := h.clock_mem hτ ⟨ht.1, h'⟩
      exact ⟨m, heightMem m⟩
    · rw [h.route_right h']
      exact ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
  · filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne τ)] with t hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · rw [h.route_rate_left h']
      exact ⟨(h.clockSpeed_pos hτ t).le,
        mul_nonneg (slopeAt_nonneg _) (h.clockSpeed_pos hτ t).le⟩
    · rw [h.route_rate_right h']
      exact ⟨le_rfl, le_rfl⟩
  · rw [h.route_left le_rfl, seam]
  · rw [h.route_left ht.2.le]
    exact h.clock_lt_one hτ ht.2
  · have mem := h.clock_mem hτ ⟨ht.1.le, ht.2.le⟩
    rw [h.route_left ht.2.le, h.route_rate_left ht.2]
    have sq := (h.elliptic _ mem).length_sq (slopeAt a b c s (h.clock τ t))
    have pos := h.speed_pos mem
    simp only [form, clockSpeed, frozen_eq mem]
    change _ = _ at sq
    unfold speedAt
    unfold speedAt at pos
    unfold quad at sq
    field_simp
    linear_combination (-(arc a b c s 1) ^ 2) * sq

/-! ## The velocity kink -/

/-- The time at which the clock passes `x₀`. -/
def passage (τ x₀ : ℝ) : ℝ := arc a b c s x₀ * τ / arc a b c s 1

theorem clock_passage (h : Admissible a b c s) {τ : ℝ} (hτ : 0 < τ) (x₀ : ℝ) :
    h.clock τ (passage (a := a) (b := b) (c := c) (s := s) τ x₀) = x₀ := by
  have := h.ell_pos
  rw [clock, passage, show arc a b c s 1 * (arc a b c s x₀ * τ / arc a b c s 1) / τ =
    arc a b c s x₀ by field_simp, h.arcIso_symm_arc]

theorem passage_mem (h : Admissible a b c s) {τ x₀ : ℝ} (hτ : 0 < τ) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    passage (a := a) (b := b) (c := c) (s := s) τ x₀ ∈ Ioo 0 τ := by
  have ℓ := h.ell_pos
  have z : arc a b c s 0 = 0 := intervalIntegral.integral_same
  have p : 0 < arc a b c s x₀ := z ▸ h.arc_strictMono hx₀.1
  have q : arc a b c s x₀ < arc a b c s 1 := h.arc_strictMono hx₀.2
  show 0 < arc a b c s x₀ * τ / arc a b c s 1 ∧ arc a b c s x₀ * τ / arc a b c s 1 < τ
  constructor
  · exact div_pos (mul_pos p hτ) ℓ
  · rw [div_lt_iff₀ ℓ]
    nlinarith

/-- If the calibrated slope is not differentiable at `x₀ ∈ (0, 1)`, the velocity of the route
is not differentiable at the time the clock passes `x₀`: the route is not `C²` there. -/
theorem rate_not_differentiableAt (h : Admissible a b c s) {τ x₀ : ℝ} (hτ : 0 < τ)
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (kink : ¬ DifferentiableAt ℝ (slopeAt a b c s) x₀) :
    ¬ DifferentiableAt ℝ (rate (h.route τ)) (passage (a := a) (b := b) (c := c) (s := s) τ x₀) := by
  intro hd
  set t₀ := passage (a := a) (b := b) (c := c) (s := s) τ x₀
  have ht₀ := h.passage_mem hτ hx₀
  set g : ℝ → ℝ := fun t => (rate (h.route τ) t).2 / (rate (h.route τ) t).1
  have hg : DifferentiableAt ℝ g t₀ := by
    refine hd.snd.div hd.fst ?_
    rw [h.route_rate_left ht₀.2]
    exact (h.clockSpeed_pos hτ t₀).ne'
  -- `ξ ↦ Φ(ξ) τ/ℓ` inverts the clock and is differentiable at `x₀`.
  set p : ℝ → ℝ := fun ξ => arc a b c s ξ * τ / arc a b c s 1
  have hp : DifferentiableAt ℝ p x₀ :=
    ((h.arc_hasDerivAt x₀).differentiableAt.mul_const τ).div_const _
  have hpx : p x₀ = t₀ := rfl
  have comp : DifferentiableAt ℝ (g ∘ p) x₀ := by
    rw [← hpx] at hg
    exact hg.comp x₀ hp
  have pc : ContinuousAt p x₀ := hp.continuousAt
  have near : ∀ᶠ ξ in 𝓝 x₀, ξ ∈ Ioo (0 : ℝ) 1 ∧ p ξ ∈ Ioo 0 τ := by
    have e₁ : ∀ᶠ ξ in 𝓝 x₀, ξ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhds hx₀.1 hx₀.2
    have e₂ : ∀ᶠ ξ in 𝓝 x₀, p ξ ∈ Ioo 0 τ :=
      pc.preimage_mem_nhds (by rw [hpx]; exact Ioo_mem_nhds ht₀.1 ht₀.2)
    exact e₁.and e₂
  have eq : slopeAt a b c s =ᶠ[𝓝 x₀] g ∘ p := by
    filter_upwards [near] with ξ ⟨hξ, hpξ⟩
    have cl : h.clock τ (p ξ) = ξ := h.clock_passage hτ ξ
    simp only [Function.comp, g]
    rw [h.route_rate_left hpξ.2, cl, frozen_eq ⟨hξ.1.le, hξ.2.le⟩]
    field_simp [(h.clockSpeed_pos hτ (p ξ)).ne']
  exact kink (eq.differentiableAt_iff.2 comp)

end Admissible

/-! ## Continuity of the total rise in the momentum -/

/-- The total rise `U(s) = ∫₀¹ u_s` is continuous on `[s₀, s₁]` when every such `s` satisfies
`s² < c` on `[0, 1]`. -/
theorem rise_continuousOn {s₀ s₁ : ℝ} (ca : ContinuousOn a (Icc 0 1))
    (cb : ContinuousOn b (Icc 0 1)) (cc : ContinuousOn c (Icc 0 1))
    (ell : ∀ x ∈ Icc (0 : ℝ) 1, Elliptic (a x) (b x) (c x))
    (below : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (0 : ℝ) 1, s ^ 2 < c x) :
    ContinuousOn (fun s => ∫ x in (0 : ℝ)..1, slopeAt a b c s x) (Icc s₀ s₁) := by
  have clampMem (x : ℝ) : max 0 (min 1 x) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have fa := frozen_continuous ca
  have fb := frozen_continuous cb
  have fc := frozen_continuous cc
  set F : Icc s₀ s₁ → ℝ → ℝ := fun s x =>
    max 0 (root (frozen a x) (frozen b x) (frozen c x) s) with hF
  have cont : Continuous fun p : Icc s₀ s₁ × ℝ => F p.1 p.2 := by
    have sc : Continuous fun p : Icc s₀ s₁ × ℝ => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have ac' : Continuous fun p : Icc s₀ s₁ × ℝ => frozen a p.2 := fa.comp continuous_snd
    have bc' : Continuous fun p : Icc s₀ s₁ × ℝ => frozen b p.2 := fb.comp continuous_snd
    have cc' : Continuous fun p : Icc s₀ s₁ × ℝ => frozen c p.2 := fc.comp continuous_snd
    have c0 (p : Icc s₀ s₁ × ℝ) : frozen c p.2 ≠ 0 := (ell _ (clampMem p.2)).c_pos.ne'
    have σ0 (p : Icc s₀ s₁ × ℝ) : Real.sqrt (frozen c p.2 - (p.1 : ℝ) ^ 2) ≠ 0 :=
      (Real.sqrt_pos.2 (by
        have := below _ p.1.2 _ (clampMem p.2)
        simp only [frozen]
        linarith)).ne'
    refine continuous_const.max ?_
    exact (bc'.neg.div cc' c0).add ((sc.mul (Real.continuous_sqrt.comp
      ((ac'.mul cc').sub (bc'.pow 2)))).div (cc'.mul (Real.continuous_sqrt.comp
      (cc'.sub (sc.pow 2)))) fun p => mul_ne_zero (c0 p) (σ0 p))
  have U := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := F) cont 0 1
  rw [continuousOn_iff_continuous_restrict]
  refine U.congr fun s => ?_
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  simp only [hF, frozen_eq hx, slopeAt, Slope.slope]

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Route
