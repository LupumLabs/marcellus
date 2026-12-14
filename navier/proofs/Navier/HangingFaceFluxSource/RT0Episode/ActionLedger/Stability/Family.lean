import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.StopCalibration.Display

/-! # The two-cell rational family

Cells `S₁ = diag(1, 0)` over `m₁ = 1 + x₂` and `S₂ = diag(0, 1)` over `m₂ = 1` give the action
`v₁²/(1 + x₂) + v₂²`. On `[0, 1]` from `(0, 0)` to `(1, ε²)`, `0 ≤ ε ≤ 1/4`, put
`k = (1 + (2/3)ε³)/(1 + ε²)`, `t* = 2ε/k` and the affine costate `P = (2k, 2kε - k²t)`.
Completing the square in each cell against `P` gives the exact identity
`∫ L = k²(1 + ε²) + ∫ (v₁ - k(1 + x₂))²/(1 + x₂) + (v₂ - P₂⁺/2)² + P₂⁻ v₂`
for every absolutely continuous competitor with `v₂ ≥ 0` and integrable action. The defect is
nonnegative, and it vanishes exactly on the route that climbs with `v₂ = P₂⁺/2` and runs
`v₁ = k(1 + x₂)`: a free polynomial piece up to `t*`, then a stop at height `ε²`. So that route is
the unique minimizer, with action `k²(1 + ε²)`. The first rate and the state square are not
needed for the lower bound. No wet landed RT₀ family displays this action on the unit square
(`family_not_displayed`, from `Display.one_coordinate`: the action at `v = e₂` ignores `x₂`, so
every landed mass would ignore `x₂`, while the action at `v = e₁` depends on `x₂`). So the
per-cell rule is applied by hand.
-/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability

open PotentialLower (Coord rate AC)

noncomputable section

/-- `v₁²/(1 + x₂) + v₂²`. -/
def action (x v : Coord) : ℝ := v.1 ^ 2 / (1 + x.2) + v.2 ^ 2

/-- The action of a path on `[0, 1]`. -/
def cost (r : ℝ → Coord) : ℝ := ∫ t in (0 : ℝ)..1, action (r t) (rate r t)

/-- The model class for the endpoint `B`: absolutely continuous on `[0, 1]` from the origin to
`B`, both rates nonnegative almost everywhere, inside the unit square, with integrable action. -/
structure Admissible (B : Coord) (r : ℝ → Coord) : Prop where
  ac : AC r 0 1
  start : r 0 = (0, 0)
  finish : r 1 = B
  forward : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ (rate r t).1 ∧ 0 ≤ (rate r t).2
  states : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  finite : IntegrableOn (fun t => action (r t) (rate r t)) (Ioc 0 1)

/-- `r` is admissible for `B` and costs no more than any admissible path for `B`. -/
def IsMinimizer (B : Coord) (r : ℝ → Coord) : Prop :=
  Admissible B r ∧ ∀ r', Admissible B r' → cost r ≤ cost r'

/-- `k = (1 + (2/3)ε³)/(1 + ε²)`. -/
def speed (ε : ℝ) : ℝ := (1 + 2 / 3 * ε ^ 3) / (1 + ε ^ 2)

/-- `t* = 2ε/k`. -/
def stopTime (ε : ℝ) : ℝ := 2 * ε / speed ε

/-- The second costate component `P₂(t) = 2kε - k²t`. -/
def costate (ε t : ℝ) : ℝ := 2 * speed ε * ε - speed ε ^ 2 * t

/-- The free piece `(kt + k²εt²/2 - k³t³/12, kεt - k²t²/4)`. -/
def freePiece (ε t : ℝ) : Coord :=
  (speed ε * t + speed ε ^ 2 * ε * t ^ 2 / 2 - speed ε ^ 3 * t ^ 3 / 12,
    speed ε * ε * t - speed ε ^ 2 * t ^ 2 / 4)

def freeVelocity (ε t : ℝ) : Coord :=
  (speed ε + speed ε ^ 2 * ε * t - speed ε ^ 3 * t ^ 2 / 4, speed ε * ε - speed ε ^ 2 * t / 2)

/-- The stop at height `ε²`, run at speed `k(1 + ε²)` into `(1, ε²)`. -/
def stopPiece (ε t : ℝ) : Coord := (1 - speed ε * (1 + ε ^ 2) * (1 - t), ε ^ 2)

/-- The free piece up to and including `t*`, the stop afterwards. -/
def route (ε : ℝ) : ℝ → Coord := ActiveControls.glue (stopTime ε) (freePiece ε) (stopPiece ε)

variable {ε : ℝ}

/-! ## Parameter facts -/

theorem speed_mul (ε : ℝ) : speed ε * (1 + ε ^ 2) = 1 + 2 / 3 * ε ^ 3 := by
  unfold speed
  field_simp

theorem speed_pos (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) : 0 < speed ε := by
  have := hε.1
  unfold speed
  positivity

theorem speed_le_one (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) : speed ε ≤ 1 := by
  obtain ⟨h0, h1⟩ := hε
  unfold speed
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg ε]

theorem speed_ge (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) : 16 / 17 ≤ speed ε := by
  obtain ⟨h0, h1⟩ := hε
  unfold speed
  rw [le_div_iff₀ (by positivity)]
  nlinarith [pow_nonneg h0 3, sq_nonneg ε]

theorem speed_sub_one (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) : -ε ^ 2 ≤ speed ε - 1 := by
  have hk := speed_mul ε
  have h0 := hε.1
  nlinarith [pow_nonneg h0 3, speed_pos hε, sq_nonneg ε, mul_nonneg (speed_pos hε).le (sq_nonneg ε)]

theorem speed_stopTime (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) : speed ε * stopTime ε = 2 * ε := by
  have := (speed_pos hε).ne'
  unfold stopTime
  field_simp

theorem stopTime_nonneg (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) : 0 ≤ stopTime ε :=
  div_nonneg (by linarith [hε.1]) (speed_pos hε).le

theorem stopTime_le (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) : stopTime ε ≤ 17 / 32 := by
  have hk := speed_ge hε
  have h := speed_stopTime hε
  nlinarith [hε.2, stopTime_nonneg hε]

theorem stopTime_lt_one (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) : stopTime ε < 1 :=
  (stopTime_le hε).trans_lt (by norm_num)

theorem costate_nonneg (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) {t : ℝ} (ht : t ≤ stopTime ε) :
    0 ≤ costate ε t := by
  have hk := speed_pos hε
  have h := speed_stopTime hε
  unfold costate
  nlinarith [mul_le_mul_of_nonneg_left ht hk.le]

theorem costate_nonpos (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) {t : ℝ} (ht : stopTime ε ≤ t) :
    costate ε t ≤ 0 := by
  have hk := speed_pos hε
  have h := speed_stopTime hε
  unfold costate
  nlinarith [mul_le_mul_of_nonneg_left ht hk.le]

/-! ## The route -/

theorem freePiece_hasDerivAt (ε t : ℝ) : HasDerivAt (freePiece ε) (freeVelocity ε t) t := by
  have h₁ : HasDerivAt (fun u => speed ε * u + speed ε ^ 2 * ε * u ^ 2 / 2 -
      speed ε ^ 3 * u ^ 3 / 12) (freeVelocity ε t).1 t := by
    have := (((hasDerivAt_id' t).const_mul (speed ε)).add
      (((hasDerivAt_pow 2 t).const_mul (speed ε ^ 2 * ε)).div_const 2)).sub
      (((hasDerivAt_pow 3 t).const_mul (speed ε ^ 3)).div_const 12)
    refine this.congr_deriv ?_
    simp only [freeVelocity]
    norm_num
    ring
  have h₂ : HasDerivAt (fun u => speed ε * ε * u - speed ε ^ 2 * u ^ 2 / 4)
      (freeVelocity ε t).2 t := by
    have := ((hasDerivAt_id' t).const_mul (speed ε * ε)).sub
      (((hasDerivAt_pow 2 t).const_mul (speed ε ^ 2)).div_const 4)
    refine this.congr_deriv ?_
    simp only [freeVelocity]
    norm_num
    ring
  exact h₁.prodMk h₂

theorem stopPiece_hasDerivAt (ε t : ℝ) :
    HasDerivAt (stopPiece ε) (speed ε * (1 + ε ^ 2), 0) t := by
  have h₁ : HasDerivAt (fun u => 1 - speed ε * (1 + ε ^ 2) * (1 - u)) (speed ε * (1 + ε ^ 2)) t :=
    by simpa using
      ((((hasDerivAt_id' t).const_sub 1).const_mul (speed ε * (1 + ε ^ 2))).const_sub 1)
  exact h₁.prodMk (hasDerivAt_const t (ε ^ 2))

theorem seam (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) :
    freePiece ε (stopTime ε) = stopPiece ε (stopTime ε) := by
  have hτ := speed_stopTime hε
  have hk := speed_mul ε
  set τ := stopTime ε
  set k := speed ε
  ext
  · change k * τ + k ^ 2 * ε * τ ^ 2 / 2 - k ^ 3 * τ ^ 3 / 12 = 1 - k * (1 + ε ^ 2) * (1 - τ)
    linear_combination (-(k * τ) ^ 2 / 12 + ε * (k * τ) / 3 - ε ^ 2 / 3) * hτ + hk
  · change k * ε * τ - k ^ 2 * τ ^ 2 / 4 = ε ^ 2
    linear_combination (-(k * τ - 2 * ε) / 4) * hτ

theorem route_left {t : ℝ} (ht : t ≤ stopTime ε) : route ε t = freePiece ε t :=
  ActiveControls.glue_left ht

theorem route_right (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) {t : ℝ} (ht : stopTime ε ≤ t) :
    route ε t = stopPiece ε t := by
  rcases ht.lt_or_eq with h | h
  · exact ActiveControls.glue_right h
  · rw [← h, route_left le_rfl, seam hε]

theorem route_hasDerivAt_left {t : ℝ} (ht : t < stopTime ε) :
    HasDerivAt (route ε) (freeVelocity ε t) t :=
  (freePiece_hasDerivAt ε t).congr_of_eventuallyEq
    ((gt_mem_nhds ht).mono fun _ hs => route_left hs.le)

theorem route_hasDerivAt_right {t : ℝ} (ht : stopTime ε < t) :
    HasDerivAt (route ε) (speed ε * (1 + ε ^ 2), 0) t :=
  (stopPiece_hasDerivAt ε t).congr_of_eventuallyEq
    ((lt_mem_nhds ht).mono fun _ hs => ActiveControls.glue_right hs)

theorem hasDerivAt_first {r : ℝ → Coord} {v : Coord} {t : ℝ} (h : HasDerivAt r v t) :
    HasDerivAt (fun u => (r u).1) v.1 t := by
  have := h.hasFDerivAt.fst.hasDerivAt
  simpa using this

theorem hasDerivAt_second {r : ℝ → Coord} {v : Coord} {t : ℝ} (h : HasDerivAt r v t) :
    HasDerivAt (fun u => (r u).2) v.2 t := by
  have := h.hasFDerivAt.snd.hasDerivAt
  simpa using this

theorem rate_of_hasDerivAt {r : ℝ → Coord} {v : Coord} {t : ℝ} (h : HasDerivAt r v t) :
    rate r t = v := by
  simp only [rate, (hasDerivAt_first h).deriv, (hasDerivAt_second h).deriv]

theorem route_rate_left {t : ℝ} (ht : t < stopTime ε) : rate (route ε) t = freeVelocity ε t :=
  rate_of_hasDerivAt (route_hasDerivAt_left ht)

theorem route_rate_right {t : ℝ} (ht : stopTime ε < t) :
    rate (route ε) t = (speed ε * (1 + ε ^ 2), 0) :=
  rate_of_hasDerivAt (route_hasDerivAt_right ht)

private theorem lipschitz_of_deriv {f : ℝ → Coord} {f' : ℝ → Coord} {p q : ℝ}
    (h : ∀ t, HasDerivAt f (f' t) t) (c : Continuous f') : ActiveControls.Lipschitz f p q := by
  obtain ⟨K, hK⟩ := CornerDominance.lipschitz_of_hasDerivAt (a := p) (b := q)
    (fun t _ => hasDerivAt_first (h t)) (continuous_fst.comp c).continuousOn
  obtain ⟨L, hL⟩ := CornerDominance.lipschitz_of_hasDerivAt (a := p) (b := q)
    (fun t _ => hasDerivAt_second (h t)) (continuous_snd.comp c).continuousOn
  exact ⟨max K L, hK.weaken (le_max_left _ _), hL.weaken (le_max_right _ _)⟩

theorem route_lipschitz (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) : ActiveControls.Lipschitz (route ε) 0 1 :=
  ActiveControls.Lipschitz.glue
    (lipschitz_of_deriv (freePiece_hasDerivAt ε) (by unfold freeVelocity; fun_prop))
    (lipschitz_of_deriv (stopPiece_hasDerivAt ε) continuous_const) (seam hε)

theorem route_ac (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) : AC (route ε) 0 1 :=
  (route_lipschitz hε).ac zero_le_one

theorem route_zero (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) : route ε 0 = (0, 0) := by
  rw [route_left (stopTime_nonneg hε)]
  simp [freePiece]

theorem route_one (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) : route ε 1 = (1, ε ^ 2) := by
  rw [route_right hε (stopTime_lt_one hε).le]
  simp [stopPiece]

/-- On `[0, 1]` the height stays in `[0, ε²]`, and the lag `x₁ - t` in `[-ε², 0]`. -/
theorem route_bounds (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ (route ε t).2 ∧ (route ε t).2 ≤ ε ^ 2 ∧
      -ε ^ 2 ≤ (route ε t).1 - t ∧ (route ε t).1 - t ≤ 0 := by
  have hk := speed_pos hε
  have hk1 := speed_le_one hε
  have hks := speed_sub_one hε
  have hτ := speed_stopTime hε
  have hm := speed_mul ε
  obtain ⟨e0, e1⟩ := hε
  rcases le_total t (stopTime ε) with h | h
  · rw [route_left h]
    set τ := stopTime ε
    set k := speed ε
    have hkt : k * t ≤ 2 * ε := by nlinarith [mul_le_mul_of_nonneg_left h hk.le]
    have kt0 : 0 ≤ k * t := mul_nonneg hk.le ht.1
    change 0 ≤ k * ε * t - k ^ 2 * t ^ 2 / 4 ∧ k * ε * t - k ^ 2 * t ^ 2 / 4 ≤ ε ^ 2 ∧
      -ε ^ 2 ≤ k * t + k ^ 2 * ε * t ^ 2 / 2 - k ^ 3 * t ^ 3 / 12 - t ∧
      k * t + k ^ 2 * ε * t ^ 2 / 2 - k ^ 3 * t ^ 3 / 12 - t ≤ 0
    -- `h(t) = (k - 1) + k²εt/2 - k³t²/12` increases on `[0, t*]` to `k(1 + 2ε²/3) - 1 ≤ 0`.
    have top : k * (1 + 2 / 3 * ε ^ 2) - 1 ≤ 0 := by
      have e : (k * (1 + 2 / 3 * ε ^ 2) - 1) * (1 + ε ^ 2) =
          -(1 / 3) * ε ^ 2 + 2 / 3 * ε ^ 3 + 4 / 9 * ε ^ 5 := by
        linear_combination (1 + 2 / 3 * ε ^ 2) * hm
      have : -(1 / 3) * ε ^ 2 + 2 / 3 * ε ^ 3 + 4 / 9 * ε ^ 5 ≤ 0 := by
        have q : 2 / 3 * ε + 4 / 9 * ε ^ 3 ≤ 1 / 3 := by nlinarith [pow_le_pow_left₀ e0 e1 3]
        nlinarith [mul_le_mul_of_nonneg_left q (sq_nonneg ε)]
      nlinarith [sq_nonneg ε]
    have rise : (k - 1) + k ^ 2 * ε * t / 2 - k ^ 3 * t ^ 2 / 12 ≤ k * (1 + 2 / 3 * ε ^ 2) - 1 := by
      have e : k * (1 + 2 / 3 * ε ^ 2) - 1 - ((k - 1) + k ^ 2 * ε * t / 2 - k ^ 3 * t ^ 2 / 12) =
          k * ((2 * ε - k * t) * (ε / 2 - (2 * ε + k * t) / 12)) := by ring
      rw [← sub_nonneg, e]
      exact mul_nonneg hk.le (mul_nonneg (by linarith) (by linarith))
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [mul_nonneg kt0 (by linarith : (0 : ℝ) ≤ 2 * ε - k * t)]
    · nlinarith [sq_nonneg (ε - k * t / 2)]
    · have lag : (k - 1) * t ≤ k * t + k ^ 2 * ε * t ^ 2 / 2 - k ^ 3 * t ^ 3 / 12 - t := by
        nlinarith [mul_nonneg (mul_nonneg kt0 kt0) (by linarith : (0 : ℝ) ≤ ε / 2 - k * t / 12)]
      nlinarith [mul_le_mul_of_nonneg_right ht.2 (by linarith : (0 : ℝ) ≤ 1 - k)]
    · have e : k * t + k ^ 2 * ε * t ^ 2 / 2 - k ^ 3 * t ^ 3 / 12 - t =
          t * ((k - 1) + k ^ 2 * ε * t / 2 - k ^ 3 * t ^ 2 / 12) := by ring
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos ht.1 (rise.trans top)
  · rw [route_right ⟨e0, e1⟩ h]
    change 0 ≤ ε ^ 2 ∧ ε ^ 2 ≤ ε ^ 2 ∧ -ε ^ 2 ≤ 1 - speed ε * (1 + ε ^ 2) * (1 - t) - t ∧
      1 - speed ε * (1 + ε ^ 2) * (1 - t) - t ≤ 0
    rw [hm]
    have c : 2 / 3 * ε ^ 3 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
    refine ⟨sq_nonneg ε, le_rfl, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left (by linarith [ht.1] : 1 - t ≤ 1)
        (by positivity : (0 : ℝ) ≤ 2 / 3 * ε ^ 3)]
    · nlinarith [mul_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t)
        (by positivity : (0 : ℝ) ≤ 2 / 3 * ε ^ 3)]

theorem route_rate_ae (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) :
    ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      (rate (route ε) t).1 = speed ε * (1 + (route ε t).2) ∧
        (rate (route ε) t).2 = max 0 (costate ε t) / 2 := by
  filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (stopTime ε))] with t hne
  rcases lt_or_gt_of_ne hne with h | h
  · rw [route_rate_left h, route_left h.le, max_eq_right (costate_nonneg hε h.le)]
    simp only [freeVelocity, freePiece, costate]
    constructor <;> ring
  · rw [route_rate_right h, route_right hε h.le, max_eq_left (costate_nonpos hε h.le)]
    simp [stopPiece]

/-! ## The calibration identity -/

theorem costate_continuous (ε : ℝ) : Continuous (costate ε) := by
  unfold costate
  fun_prop

theorem costate_hasDerivAt (ε t : ℝ) : HasDerivAt (costate ε) (-speed ε ^ 2) t := by
  unfold costate
  exact (((hasDerivAt_id' t).const_mul (speed ε ^ 2)).const_sub (2 * speed ε * ε)).congr_deriv
    (by ring)

theorem costate_ac (ε : ℝ) : AbsolutelyContinuousOnInterval (costate ε) 0 1 := by
  obtain ⟨K, hK⟩ := CornerDominance.lipschitz_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => costate_hasDerivAt ε t) continuousOn_const
  rw [← uIcc_of_le zero_le_one] at hK
  exact hK.absolutelyContinuousOnInterval

theorem clamp_continuous (ε : ℝ) : Continuous fun t => max 0 (costate ε t) ^ 2 / 4 :=
  ((continuous_const.max (costate_continuous ε)).pow 2).div_const 4

/-- `∫₀¹ (P₂⁺)²/4 = 2kε³/3`. -/
theorem integral_clamp (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) :
    ∫ t in (0 : ℝ)..1, max 0 (costate ε t) ^ 2 / 4 = 2 * speed ε * ε ^ 3 / 3 := by
  have hk := speed_pos hε
  have hτ := speed_stopTime hε
  have i := fun a b => (clamp_continuous ε).intervalIntegrable (μ := volume) a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 (stopTime ε)) (i (stopTime ε) 1)]
  have left : ∫ t in (0 : ℝ)..stopTime ε, max 0 (costate ε t) ^ 2 / 4 =
      ∫ t in (0 : ℝ)..stopTime ε, costate ε t ^ 2 / 4 := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (stopTime_nonneg hε)] at ht
    simp only [max_eq_right (costate_nonneg hε ht.2)]
  have right : ∫ t in stopTime ε..1, max 0 (costate ε t) ^ 2 / 4 =
      ∫ _ in stopTime ε..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (stopTime_lt_one hε).le] at ht
    simp only [max_eq_left (costate_nonpos hε ht.1)]
    norm_num
  have prim (t : ℝ) : HasDerivAt (fun u => -costate ε u ^ 3 / (12 * speed ε ^ 2))
      (costate ε t ^ 2 / 4) t := by
    have := (((costate_hasDerivAt ε t).pow 3).neg).div_const (12 * speed ε ^ 2)
    refine this.congr_deriv ?_
    field_simp
    ring
  rw [left, right, intervalIntegral.integral_zero, add_zero,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => prim t)
      ((continuous_pow 2 |>.comp (costate_continuous ε)).div_const 4 |>.intervalIntegrable _ _)]
  have e : costate ε (stopTime ε) = 0 := by
    unfold costate
    linear_combination (-speed ε) * hτ
  rw [e]
  simp only [costate, mul_zero, sub_zero]
  field_simp
  ring

/-- Defect of the calibration at time `t`. -/
def defect (ε t : ℝ) (x v : Coord) : ℝ :=
  (v.1 - speed ε * (1 + x.2)) ^ 2 / (1 + x.2) + (v.2 - max 0 (costate ε t) / 2) ^ 2 +
    max 0 (-costate ε t) * v.2

/-- The rate of the calibration potential `2k x₁ + P₂(t) x₂ - ∫ (k² + (P₂⁺)²/4)`. -/
def potentialRate (ε t : ℝ) (x v : Coord) : ℝ :=
  2 * speed ε * v.1 - speed ε ^ 2 * (1 + x.2) + costate ε t * v.2 -
    max 0 (costate ε t) ^ 2 / 4

theorem defect_nonneg {t : ℝ} {x v : Coord} (hx : 0 < 1 + x.2) (hv : 0 ≤ v.2) :
    0 ≤ defect ε t x v := by
  unfold defect
  have := le_max_left 0 (-costate ε t)
  positivity

theorem action_split (t : ℝ) {x v : Coord} (hx : 0 < 1 + x.2) :
    action x v = potentialRate ε t x v + defect ε t x v := by
  have parts : max 0 (costate ε t) - max 0 (-costate ε t) = costate ε t := by
    rcases le_total 0 (costate ε t) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
  have first : v.1 ^ 2 / (1 + x.2) = 2 * speed ε * v.1 - speed ε ^ 2 * (1 + x.2) +
      (v.1 - speed ε * (1 + x.2)) ^ 2 / (1 + x.2) := by
    field_simp
    ring
  unfold action potentialRate defect
  rw [first]
  linear_combination v.2 * parts

theorem second_nonneg {r : ℝ → Coord} (hr : AC r 0 1) (start : r 0 = (0, 0))
    (climb : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ (rate r t).2) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ (r t).2 := by
  have sub : uIcc 0 t ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl ht.2
  have ftc := (hr.second.mono sub).integral_deriv_eq_sub
  have z : (r 0).2 = 0 := by rw [start]
  rw [z, sub_zero] at ftc
  rw [← ftc, intervalIntegral.integral_of_le ht.1]
  exact setIntegral_nonneg_of_ae_restrict
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl ht.2) climb)

theorem potentialRate_integrable {r : ℝ → Coord} (hr : AC r 0 1) :
    IntervalIntegrable (fun t => potentialRate ε t (r t) (rate r t)) volume 0 1 := by
  have h₁ := hr.first.intervalIntegrable_deriv
  have h₂ := hr.second.intervalIntegrable_deriv
  have y := hr.second.continuousOn.intervalIntegrable (μ := volume)
  have p := (costate_continuous ε).continuousOn (s := uIcc 0 1)
  have e : (fun t => potentialRate ε t (r t) (rate r t)) = fun t =>
      2 * speed ε * deriv (fun u => (r u).1) t - (speed ε ^ 2 + speed ε ^ 2 * (r t).2) +
        costate ε t * deriv (fun u => (r u).2) t - max 0 (costate ε t) ^ 2 / 4 := by
    funext t
    simp only [potentialRate, rate]
    ring
  rw [e]
  exact (((h₁.const_mul _).sub ((intervalIntegrable_const).add (y.const_mul _))).add
    (h₂.continuousOn_mul p)).sub ((clamp_continuous ε).intervalIntegrable _ _)

/-- For `ε ∈ [0, 1/4]` the calibration potential integrates to `k²(1 + ε²)` along every
absolutely continuous path from `(0, 0)` to `(1, ε²)`. -/
theorem integral_potentialRate (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) {r : ℝ → Coord} (hr : AC r 0 1)
    (start : r 0 = (0, 0)) (finish : r 1 = (1, ε ^ 2)) :
    ∫ t in (0 : ℝ)..1, potentialRate ε t (r t) (rate r t) = speed ε ^ 2 * (1 + ε ^ 2) := by
  have h₁ := hr.first.intervalIntegrable_deriv
  have prod := (costate_ac ε).integral_deriv_mul_eq_sub hr.second
  have pi : IntervalIntegrable (fun t => deriv (costate ε) t * (r t).2 +
      costate ε t * deriv (fun u => (r u).2) t) volume 0 1 :=
    ((costate_ac ε).intervalIntegrable_deriv.mul_continuousOn hr.second.continuousOn).add
      (hr.second.intervalIntegrable_deriv.continuousOn_mul (costate_ac ε).continuousOn)
  have e : (fun t => potentialRate ε t (r t) (rate r t)) = fun t =>
      2 * speed ε * deriv (fun u => (r u).1) t +
        (deriv (costate ε) t * (r t).2 + costate ε t * deriv (fun u => (r u).2) t) -
        speed ε ^ 2 - max 0 (costate ε t) ^ 2 / 4 := by
    funext t
    rw [(costate_hasDerivAt ε t).deriv]
    simp only [potentialRate, rate]
    ring
  rw [e, intervalIntegral.integral_sub ((h₁.const_mul _).add pi |>.sub intervalIntegrable_const)
      ((clamp_continuous ε).intervalIntegrable _ _),
    intervalIntegral.integral_sub ((h₁.const_mul _).add pi) intervalIntegrable_const,
    intervalIntegral.integral_add (h₁.const_mul _) pi, intervalIntegral.integral_const_mul,
    hr.first.integral_deriv_eq_sub, prod, integral_clamp hε, intervalIntegral.integral_const,
    start, finish]
  simp only [costate, smul_eq_mul]
  linear_combination (-2 * speed ε) * speed_mul ε

/-- Exact calibration identity. For `ε ∈ [0, 1/4]` and an absolutely continuous path from
`(0, 0)` to `(1, ε²)` with second rate nonnegative almost everywhere on `(0, 1]` and integrable
action, the action is `k²(1 + ε²)` plus the integrated defect. -/
theorem defect_identity (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) {r : ℝ → Coord} (hr : AC r 0 1)
    (start : r 0 = (0, 0)) (finish : r 1 = (1, ε ^ 2))
    (climb : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ (rate r t).2)
    (finite : IntegrableOn (fun t => action (r t) (rate r t)) (Ioc 0 1)) :
    ∫ t in (0 : ℝ)..1, action (r t) (rate r t) =
      speed ε ^ 2 * (1 + ε ^ 2) + ∫ t in (0 : ℝ)..1, defect ε t (r t) (rate r t) := by
  have li := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 finite
  have pi := potentialRate_integrable (ε := ε) hr
  have d : ∫ t in (0 : ℝ)..1, defect ε t (r t) (rate r t) =
      ∫ t in (0 : ℝ)..1, (action (r t) (rate r t) - potentialRate ε t (r t) (rate r t)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hy := second_nonneg hr start climb ht
    simp only [action_split t (by linarith : (0 : ℝ) < 1 + (r t).2) (ε := ε)]
    ring
  rw [d, intervalIntegral.integral_sub li pi, integral_potentialRate hε hr start finish]
  ring

theorem defect_integrable {r : ℝ → Coord} (hr : AC r 0 1)
    (start : r 0 = (0, 0)) (climb : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ (rate r t).2)
    (finite : IntegrableOn (fun t => action (r t) (rate r t)) (Ioc 0 1)) :
    IntervalIntegrable (fun t => defect ε t (r t) (rate r t)) volume 0 1 := by
  have li := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 finite
  refine (li.sub (potentialRate_integrable (ε := ε) hr)).congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).2 (.of_forall fun t ht => ?_))
  rw [uIoc_of_le zero_le_one] at ht
  have hy := second_nonneg hr start climb (Ioc_subset_Icc_self ht)
  simp only [action_split t (by linarith : (0 : ℝ) < 1 + (r t).2) (ε := ε)]
  ring

/-- Lower bound over the wide class of `defect_identity` (no first-rate or state constraint):
such a path costs at least `k²(1 + ε²)`. -/
theorem family_lower (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) {r : ℝ → Coord} (hr : AC r 0 1)
    (start : r 0 = (0, 0)) (finish : r 1 = (1, ε ^ 2))
    (climb : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ (rate r t).2)
    (finite : IntegrableOn (fun t => action (r t) (rate r t)) (Ioc 0 1)) :
    speed ε ^ 2 * (1 + ε ^ 2) ≤ cost r := by
  rw [cost, defect_identity hε hr start finish climb finite]
  have : 0 ≤ ∫ t in (0 : ℝ)..1, defect ε t (r t) (rate r t) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_nonneg_of_ae_restrict ?_
    filter_upwards [climb, ae_restrict_mem measurableSet_Ioc] with t hc hm
    exact defect_nonneg (by linarith [second_nonneg hr start climb (Ioc_subset_Icc_self hm)]) hc
  linarith

/-- A path of the wide class of `defect_identity` costing at most `k²(1 + ε²)` has the
calibrated rates almost everywhere on `(0, 1]`. -/
theorem defect_zero (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) {r : ℝ → Coord} (hr : AC r 0 1)
    (start : r 0 = (0, 0)) (finish : r 1 = (1, ε ^ 2))
    (climb : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ (rate r t).2)
    (finite : IntegrableOn (fun t => action (r t) (rate r t)) (Ioc 0 1))
    (cheap : cost r ≤ speed ε ^ 2 * (1 + ε ^ 2)) :
    ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      (rate r t).1 = speed ε * (1 + (r t).2) ∧ (rate r t).2 = max 0 (costate ε t) / 2 := by
  have id := defect_identity hε hr start finish climb finite
  have nonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun t => defect ε t (r t) (rate r t) := by
    filter_upwards [climb, ae_restrict_mem measurableSet_Ioc] with t hc hm
    exact defect_nonneg (by linarith [second_nonneg hr start climb (Ioc_subset_Icc_self hm)]) hc
  have zero : ∫ t in (0 : ℝ)..1, defect ε t (r t) (rate r t) = 0 := by
    have : 0 ≤ ∫ t in (0 : ℝ)..1, defect ε t (r t) (rate r t) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_nonneg_of_ae_restrict nonneg
    rw [cost] at cheap
    linarith
  have ae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one nonneg
    (defect_integrable (ε := ε) hr start climb finite)).1 zero
  filter_upwards [ae, climb, ae_restrict_mem measurableSet_Ioc] with t hz hc hm
  have hy := second_nonneg hr start climb (Ioc_subset_Icc_self hm)
  have pos : (0 : ℝ) < 1 + (r t).2 := by linarith
  simp only [Pi.zero_apply, defect] at hz
  have a₁ : 0 ≤ ((rate r t).1 - speed ε * (1 + (r t).2)) ^ 2 / (1 + (r t).2) := by positivity
  have a₂ := sq_nonneg ((rate r t).2 - max 0 (costate ε t) / 2)
  have a₃ := mul_nonneg (le_max_left 0 (-costate ε t)) hc
  have z₁ : ((rate r t).1 - speed ε * (1 + (r t).2)) ^ 2 / (1 + (r t).2) = 0 := by linarith
  have z₂ : ((rate r t).2 - max 0 (costate ε t) / 2) ^ 2 = 0 := by linarith
  rw [div_eq_zero_iff, or_iff_left pos.ne', pow_eq_zero_iff two_ne_zero, sub_eq_zero] at z₁
  rw [pow_eq_zero_iff two_ne_zero, sub_eq_zero] at z₂
  exact ⟨z₁, z₂⟩

private theorem eq_of_ae_deriv {f g : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hg : AbsolutelyContinuousOnInterval g 0 1) (h0 : f 0 = g 0)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), DifferentiableAt ℝ g t → deriv f t = deriv g t)
    (hgd : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), DifferentiableAt ℝ g t) :
    ∀ t ∈ Icc (0 : ℝ) 1, f t = g t := by
  have ac := hf.sub hg
  have fd := (ae_restrict_iff' measurableSet_Ioc).2 (hf.ae_differentiableAt.mono fun t h ht =>
    h (by rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self ht))
  have z : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), deriv (fun u => f u - g u) t = 0 := by
    filter_upwards [hd, hgd, fd] with t h₁ h₂ h₃
    rw [deriv_fun_sub h₃ h₂, h₁ h₂, sub_self]
  intro t ht
  have := StopCalibration.affine_of_ae_deriv zero_le_one ac z t ht
  simp only [Pi.sub_apply, h0, sub_self, zero_mul, add_zero] at this
  linarith

/-- A path of the wide class of `defect_identity` costing at most `k²(1 + ε²)` is the route on
`[0, 1]`. -/
theorem family_unique (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) {r : ℝ → Coord} (hr : AC r 0 1)
    (start : r 0 = (0, 0)) (finish : r 1 = (1, ε ^ 2))
    (climb : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ (rate r t).2)
    (finite : IntegrableOn (fun t => action (r t) (rate r t)) (Ioc 0 1))
    (cheap : cost r ≤ speed ε ^ 2 * (1 + ε ^ 2)) :
    ∀ t ∈ Icc (0 : ℝ) 1, r t = route ε t := by
  have rates := defect_zero hε hr start finish climb finite cheap
  have own := route_rate_ae hε
  have hac := route_ac hε
  have gd : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), DifferentiableAt ℝ (route ε) t := by
    filter_upwards [ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (stopTime ε))] with t hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (route_hasDerivAt_left h).differentiableAt
    · exact (route_hasDerivAt_right h).differentiableAt
  have z0 : (r 0).2 = (route ε 0).2 := by rw [start, route_zero hε]
  have second := eq_of_ae_deriv hr.second hac.second z0
    (by
      filter_upwards [rates, own] with t h₁ h₂ _
      exact h₁.2.trans h₂.2.symm)
    (gd.mono fun t h => h.snd)
  have o0 : (r 0).1 = (route ε 0).1 := by rw [start, route_zero hε]
  have first := eq_of_ae_deriv hr.first hac.first o0
    (by
      filter_upwards [rates, own, ae_restrict_mem measurableSet_Ioc] with t h₁ h₂ hm _
      change (rate r t).1 = (rate (route ε) t).1
      rw [h₁.1, h₂.1, second t (Ioc_subset_Icc_self hm)])
    (gd.mono fun t h => h.fst)
  intro t ht
  exact Prod.ext (first t ht) (second t ht)

theorem route_admissible (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) : Admissible (1, ε ^ 2) (route ε) := by
  have hac := route_ac hε
  have own := route_rate_ae hε
  have fin : IntegrableOn (fun t => action (route ε t) (rate (route ε) t)) (Ioc 0 1) := by
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (potentialRate_integrable (ε := ε) hac)).congr_fun_ae ?_
    filter_upwards [own, ae_restrict_mem measurableSet_Ioc] with t h hm
    have hy := (route_bounds hε (Ioc_subset_Icc_self hm)).1
    rw [action_split t (by linarith : (0 : ℝ) < 1 + (route ε t).2) (ε := ε)]
    simp only [defect, h.1, h.2, sub_self]
    have : max 0 (-costate ε t) * (max 0 (costate ε t) / 2) = 0 := by
      rcases le_total 0 (costate ε t) with c | c
      · rw [max_eq_left (by linarith)]
        ring
      · rw [max_eq_left c]
        ring
    rw [this]
    ring
  refine ⟨hac, route_zero hε, route_one hε, ?_, fun t ht => ?_, fin⟩
  · filter_upwards [own, ae_restrict_mem measurableSet_Ioc] with t h hm
    have hy := (route_bounds hε (Ioc_subset_Icc_self hm)).1
    rw [h.1, h.2]
    exact ⟨mul_nonneg (speed_pos hε).le (by linarith),
      div_nonneg (le_max_left _ _) zero_le_two⟩
  · obtain ⟨y0, y1, x0, x1⟩ := route_bounds hε ht
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
    refine ⟨⟨?_, by linarith [ht.2]⟩, ⟨y0, y1.trans hε2⟩⟩
    rcases le_total t (stopTime ε) with h | h
    · rw [route_left h]
      have hk := speed_pos hε
      have hτ := speed_stopTime hε
      have kt0 : 0 ≤ speed ε * t := mul_nonneg hk.le ht.1
      have hkt : speed ε * t ≤ 1 / 2 := by
        nlinarith [mul_le_mul_of_nonneg_left h hk.le, hε.2]
      change 0 ≤ speed ε * t + speed ε ^ 2 * ε * t ^ 2 / 2 - speed ε ^ 3 * t ^ 3 / 12
      nlinarith [mul_nonneg (mul_nonneg kt0 kt0) hε.1, mul_nonneg (mul_nonneg kt0 kt0)
        (by linarith : (0 : ℝ) ≤ 12 - speed ε * t)]
    · rw [route_right hε h]
      change 0 ≤ 1 - speed ε * (1 + ε ^ 2) * (1 - t)
      have hτ' : (1 + 2 / 3 * ε ^ 3) * stopTime ε = 2 * ε * (1 + ε ^ 2) := by
        rw [← speed_mul]
        linear_combination (1 + ε ^ 2) * speed_stopTime hε
      have c0 : (0 : ℝ) ≤ 1 + 2 / 3 * ε ^ 3 := by have := hε.1; positivity
      rw [speed_mul]
      nlinarith [mul_le_mul_of_nonneg_left h c0, hε.1, hε.2, pow_le_pow_left₀ hε.1 hε.2 3]

/-- Every model competitor satisfies the wide-class hypotheses. -/
theorem Admissible.lower (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) {r : ℝ → Coord}
    (h : Admissible (1, ε ^ 2) r) : speed ε ^ 2 * (1 + ε ^ 2) ≤ cost r :=
  family_lower hε h.ac h.start h.finish (h.forward.mono fun _ h => h.2) h.finite

theorem route_cost (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) : cost (route ε) = speed ε ^ 2 * (1 + ε ^ 2) := by
  have h := route_admissible hε
  have id := defect_identity hε h.ac h.start h.finish (h.forward.mono fun _ h => h.2) h.finite
  rw [cost, id]
  have : ∫ t in (0 : ℝ)..1, defect ε t (route ε t) (rate (route ε) t) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [route_rate_ae hε, ae_restrict_mem measurableSet_Ioc] with t h' hm
    simp only [Pi.zero_apply, defect, h'.1, h'.2, sub_self]
    rcases le_total 0 (costate ε t) with c | c
    · rw [max_eq_left (by linarith : -costate ε t ≤ 0)]
      ring
    · rw [max_eq_left c]
      ring
  rw [this, add_zero]

/-- S4. For `0 ≤ ε ≤ 1/4` the route is the unique minimizer from `(0, 0)` to `(1, ε²)` for
`v₁²/(1 + x₂) + v₂²` on `[0, 1]` in the unit square with forward rates, with action
`k²(1 + ε²)`, `k = (1 + (2/3)ε³)/(1 + ε²)`. -/
theorem family_minimizer (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) :
    IsMinimizer (1, ε ^ 2) (route ε) ∧
      cost (route ε) = ((1 + 2 / 3 * ε ^ 3) / (1 + ε ^ 2)) ^ 2 * (1 + ε ^ 2) ∧
      ∀ r, IsMinimizer (1, ε ^ 2) r → ∀ t ∈ Icc (0 : ℝ) 1, r t = route ε t := by
  refine ⟨⟨route_admissible hε, fun r' h' => (route_cost hε).trans_le (h'.lower hε)⟩,
    route_cost hε, fun r hr => ?_⟩
  have h := hr.1
  exact family_unique hε h.ac h.start h.finish (h.forward.mono fun _ h => h.2) h.finite
    ((hr.2 _ (route_admissible hε)).trans (route_cost hε).le)

/-- For `ε ∈ [0, 1/4]` the route in closed form: the free piece up to `t*`, the stop from `t*`
on. -/
theorem route_apply (hε : ε ∈ Icc (0 : ℝ) (1 / 4)) {t : ℝ} :
    (t ≤ 2 * ε / speed ε → route ε t =
      (speed ε * t + speed ε ^ 2 * ε * t ^ 2 / 2 - speed ε ^ 3 * t ^ 3 / 12,
        speed ε * ε * t - speed ε ^ 2 * t ^ 2 / 4)) ∧
    (2 * ε / speed ε ≤ t → route ε t = (1 - speed ε * (1 + ε ^ 2) * (1 - t), ε ^ 2)) :=
  ⟨fun h => route_left h, fun h => route_right hε h⟩

/-- At `ε = 1/8`: `k = 769/780`, `t* = 195/769`, action `591361/599040`. -/
theorem eighth_values :
    speed (1 / 8) = 769 / 780 ∧ stopTime (1 / 8) = 195 / 769 ∧
      cost (route (1 / 8)) = 591361 / 599040 := by
  have hk : speed (1 / 8) = 769 / 780 := by norm_num [speed]
  refine ⟨hk, by rw [stopTime, hk]; norm_num, ?_⟩
  rw [route_cost ⟨by norm_num, by norm_num⟩, hk]
  norm_num

/-- The same three values in exact rational arithmetic, checked by the kernel. -/
theorem eighth_values_rat :
    (1 + 2 / 3 * (1 / 8 : ℚ) ^ 3) / (1 + (1 / 8) ^ 2) = 769 / 780 ∧
      2 * (1 / 8 : ℚ) / (769 / 780) = 195 / 769 ∧
      (769 / 780 : ℚ) ^ 2 * (1 + (1 / 8) ^ 2) = 591361 / 599040 := by
  decide +kernel

/-- No wet landed RT₀ family displays the two-term action on the unit square. -/
theorem family_not_displayed {ι : Type*} [Fintype ι] (cells : ι → PotentialLower.Cell)
    (wet : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ i, 0 < (cells i).mass x) :
    ¬ ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ v : Coord,
      PotentialLower.action cells x v = action x v := by
  intro h
  have ev (x : Coord) (h₁ : x.1 ∈ Icc (0 : ℝ) 1) (h₂ : x.2 ∈ Icc (0 : ℝ) 1) (v : Coord) :=
    h x ⟨h₁, h₂⟩ v
  have flat : PotentialLower.action cells (1 / 2, 1) (0, 1) +
      PotentialLower.action cells (1 / 2, 0) (0, 1) -
      2 * PotentialLower.action cells (1 / 2, 1 / 2) (0, 1) = 0 := by
    rw [ev _ (by norm_num) (by norm_num), ev _ (by norm_num) (by norm_num),
      ev _ (by norm_num) (by norm_num)]
    norm_num [action]
  have s₂ (i : ι) := (StopCalibration.Display.one_coordinate cells wet flat i).1
  have e : PotentialLower.action cells (0, 0) (1, 0) =
      PotentialLower.action cells (0, 1) (1, 0) := by
    simp only [PotentialLower.action]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [CornerDominance.mass_expand (cells i) (0, 1), s₂ i]
    simp
  rw [ev _ (by norm_num) (by norm_num), ev _ (by norm_num) (by norm_num)] at e
  norm_num [action] at e

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability
