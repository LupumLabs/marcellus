import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

/-! # Quantitative separation at a curved moment contact -/

namespace Max.BackwardEulerMomentPowerContact

open Set Metric

set_option autoImplicit false
noncomputable section

/-- The coefficient of the drifting row, before multiplication by `s^(p-1)`. -/
def separatorCoefficient (p : ℕ) (growth drift slope : ℝ) : ℝ :=
  growth * (drift / (2 * slope)) ^ (p - 1) / (2 * slope)

/-- Near the exposed set the drifting row gives the gap. Away from it the
power growth absorbs the cost of tilting the covector. -/
theorem power_separator {p : ℕ} (order : 0 < p)
    {growth drift slope s y F W : ℝ}
    (growth_pos : 0 < growth) (drift_pos : 0 < drift) (slope_pos : 0 < slope) (step : 0 < s)
    (displacement : 0 ≤ y) (exposed : growth * y ^ p ≤ F) (oriented : drift * s - slope * y ≤ W) :
    let c := separatorCoefficient p growth drift slope
    c * drift / 2 * s ^ p ≤ F + c * s ^ (p - 1) * W := by
  let a : ℝ := drift / (2 * slope)
  let c : ℝ := separatorCoefficient p growth drift slope
  change c * drift / 2 * s ^ p ≤ F + c * s ^ (p - 1) * W
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := by dsimp [c, separatorCoefficient]; positivity
  have splitPower (v : ℝ) : v ^ p = v ^ (p - 1) * v := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have drift_eq : slope * a = drift / 2 := by
    dsimp [a]
    field_simp [slope_pos.ne']
  have cSlope : c * slope = growth * a ^ (p - 1) / 2 := by
    change growth * a ^ (p - 1) / (2 * slope) * slope = _
    field_simp [slope_pos.ne']
  have tilt_nonneg : 0 ≤ c * s ^ (p - 1) := by positivity
  by_cases near : y ≤ a * s
  · have F_nonneg : 0 ≤ F := (mul_nonneg growth_pos.le (pow_nonneg displacement _)).trans exposed
    have half_drift : drift * s / 2 ≤ W := by
      calc
        drift * s / 2 = drift * s - slope * (a * s) := by rw [← mul_assoc, drift_eq]; ring
        _ ≤ drift * s - slope * y := sub_le_sub_left (mul_le_mul_of_nonneg_left near slope_pos.le) _
        _ ≤ W := oriented
    calc
      c * drift / 2 * s ^ p = c * s ^ (p - 1) * (drift * s / 2) := by rw [splitPower s]; ring
      _ ≤ c * s ^ (p - 1) * W := mul_le_mul_of_nonneg_left half_drift tilt_nonneg
      _ ≤ F + c * s ^ (p - 1) * W := le_add_of_nonneg_left F_nonneg
  · have powers := pow_le_pow_left₀ (mul_nonneg ha.le step.le) (lt_of_not_ge near).le (p - 1)
    have absorb : c * s ^ (p - 1) * (slope * y) ≤ F := by
      calc
        c * s ^ (p - 1) * (slope * y) = c * slope * s ^ (p - 1) * y := by ring
        _ ≤ growth * a ^ (p - 1) * s ^ (p - 1) * y := by
          rw [cSlope]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (div_le_self (by positivity) (by norm_num))
              (pow_nonneg step.le _)) displacement
        _ = growth * (a * s) ^ (p - 1) * y := by rw [mul_pow, mul_assoc growth]
        _ ≤ growth * y ^ (p - 1) * y :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left powers growth_pos.le) displacement
        _ = growth * y ^ p := by rw [splitPower y, mul_assoc]
        _ ≤ F := exposed
    calc
      c * drift / 2 * s ^ p ≤ c * drift * s ^ p :=
        mul_le_mul_of_nonneg_right (div_le_self (by positivity) (by norm_num)) (pow_nonneg step.le _)
      _ = c * s ^ (p - 1) * (slope * y) + c * s ^ (p - 1) * (drift * s - slope * y) := by
        rw [splitPower s]
        ring
      _ ≤ F + c * s ^ (p - 1) * W :=
        add_le_add absorb (mul_le_mul_of_nonneg_left oriented tilt_nonneg)

/-- For even order the separator is polynomial in the original signed step. -/
theorem signed_power_separator {p : ℕ} (order : 0 < p) (parity : Even p)
    {growth drift slope t y F W : ℝ}
    (growth_pos : 0 < growth) (drift_pos : 0 < drift) (slope_pos : 0 < slope) (step : t ≠ 0)
    (displacement : 0 ≤ y) (exposed : growth * y ^ p ≤ F)
    (drifting : drift * t ^ 2 - slope * |t| * y ≤ t * W) :
    let c := separatorCoefficient p growth drift slope
    c * drift / 2 * t ^ p ≤ F + c * t ^ (p - 1) * W := by
  rcases lt_or_gt_of_ne step with negative | positive
  · have oriented : drift * (-t) - slope * y ≤ -W := by
      apply le_of_mul_le_mul_left _ (neg_pos.mpr negative)
      rw [abs_of_neg negative] at drifting
      nlinarith only [drifting]
    have predecessor : Odd (p - 1) := by
      obtain ⟨k, hk⟩ := parity
      exact ⟨k - 1, by omega⟩
    have gap := power_separator order growth_pos drift_pos slope_pos (neg_pos.mpr negative)
      displacement exposed oriented
    simpa only [parity.neg_pow, predecessor.neg_pow, mul_neg, neg_mul, neg_neg] using gap
  · have oriented : drift * t - slope * y ≤ W := by
      apply le_of_mul_le_mul_left _ positive
      rw [abs_of_pos positive] at drifting
      nlinarith only [drifting]
    exact power_separator order growth_pos drift_pos slope_pos positive displacement exposed oriented

section Hull

variable {Ω E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The same rotating covector separates every convex combination of schedules. -/
theorem hull_power_separator (chart : Ω → E) (F W : E →L[ℝ] ℝ) (error : Ω → ℝ)
    {p : ℕ} (order : 0 < p) {growth drift slope s : ℝ}
    (growth_pos : 0 < growth) (drift_pos : 0 < drift) (slope_pos : 0 < slope) (step : 0 < s)
    (displacement : ∀ z, 0 ≤ error z) (exposed : ∀ z, growth * error z ^ p ≤ F (chart z))
    (oriented : ∀ z, drift * s - slope * error z ≤ W (chart z)) :
    let c := separatorCoefficient p growth drift slope
    ∀ z ∈ convexHull ℝ (range chart), c * drift / 2 * s ^ p ≤ F z + c * s ^ (p - 1) * W z := by
  let c := separatorCoefficient p growth drift slope
  let normal := F + (c * s ^ (p - 1)) • W
  exact convexHull_min (by
    rintro _ ⟨z, rfl⟩
    exact power_separator order growth_pos drift_pos slope_pos step
      (displacement z) (exposed z) (oriented z))
    (convex_halfSpace_ge normal.toLinearMap.isLinear _)

/-- Unit-bounded readouts turn the certified gap into a metric lower bound. -/
theorem distance_lower_of_power_contact [Nonempty Ω]
    (chart : Ω → E) (F W : E →L[ℝ] ℝ) (error : Ω → ℝ)
    {p : ℕ} (order : 0 < p) {growth drift slope s : ℝ}
    (growth_pos : 0 < growth) (drift_pos : 0 < drift) (slope_pos : 0 < slope) (step : 0 < s)
    (step_le_one : s ≤ 1) (normF : ‖F‖ ≤ 1) (normW : ‖W‖ ≤ 1)
    (displacement : ∀ z, 0 ≤ error z) (exposed : ∀ z, growth * error z ^ p ≤ F (chart z))
    (oriented : ∀ z, drift * s - slope * error z ≤ W (chart z)) :
    let c := separatorCoefficient p growth drift slope
    c * drift / (2 * (1 + c)) * s ^ p ≤ infDist 0 (convexHull ℝ (range chart)) := by
  let c := separatorCoefficient p growth drift slope
  have c_nonneg : 0 ≤ c := by dsimp [c, separatorCoefficient]; positivity
  have denominator : 0 < 1 + c := by positivity
  have hull_nonempty := (range_nonempty chart).mono (subset_convexHull ℝ (range chart))
  apply (le_infDist hull_nonempty).mpr
  intro y hy
  rw [dist_zero_left]
  have readout_bound (R : E →L[ℝ] ℝ) (normR : ‖R‖ ≤ 1) : R y ≤ ‖y‖ := by
    calc
      R y ≤ ‖R y‖ := by simpa only [Real.norm_eq_abs] using le_abs_self (R y)
      _ ≤ ‖R‖ * ‖y‖ := R.le_opNorm y
      _ ≤ ‖y‖ := by simpa using mul_le_mul_of_nonneg_right normR (norm_nonneg y)
  have tilt_bound : c * s ^ (p - 1) ≤ c :=
    mul_le_of_le_one_right c_nonneg (pow_le_one₀ step.le step_le_one)
  have gap := hull_power_separator chart F W error order growth_pos drift_pos slope_pos
    step displacement exposed oriented y hy
  change c * drift / 2 * s ^ p ≤ F y + c * s ^ (p - 1) * W y at gap
  change c * drift / (2 * (1 + c)) * s ^ p ≤ ‖y‖
  calc
    c * drift / (2 * (1 + c)) * s ^ p = (c * drift / 2 * s ^ p) / (1 + c) := by
      field_simp [denominator.ne']
    _ ≤ ‖y‖ := (div_le_iff₀ denominator).mpr (calc
      c * drift / 2 * s ^ p ≤ F y + c * s ^ (p - 1) * W y := gap
      _ ≤ ‖y‖ + c * s ^ (p - 1) * ‖y‖ := add_le_add (readout_bound F normF)
        (mul_le_mul_of_nonneg_left (readout_bound W normW) (by positivity))
      _ ≤ ‖y‖ + c * ‖y‖ :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_right tilt_bound (norm_nonneg y))
      _ = ‖y‖ * (1 + c) := by ring)

end Hull

section Controls

/-- Auxiliary two-row chart with a fixed compact schedule interval. -/
def squareContact (t : ℝ) (x : Icc (-1 : ℝ) 1) : ℝ × ℝ := (x.val ^ 2, t - x.val)

theorem squareContact_rotating_separator (t : ℝ) (x : Icc (-1 : ℝ) 1) :
    3 / 4 * t ^ 2 ≤ (squareContact t x).1 + t * (squareContact t x).2 := by
  dsimp [squareContact]
  nlinarith only [sq_nonneg (x.val - t / 2)]

theorem squareContact_residual {t : ℝ} (bounded : t ∈ Icc (-1 : ℝ) 1) :
    (t ^ 2, 0) ∈ convexHull ℝ (range (squareContact t)) := by
  apply subset_convexHull ℝ _
  exact ⟨⟨t, bounded⟩, by simp [squareContact]⟩

/-- In the product norm the auxiliary chart has quadratic exterior distance
on both sides. The lower bound uses the rotating covector. -/
theorem squareContact_distance {t : ℝ} (bounded : t ∈ Icc (-1 : ℝ) 1) :
    3 / 8 * t ^ 2 ≤ infDist 0 (convexHull ℝ (range (squareContact t))) ∧
      infDist 0 (convexHull ℝ (range (squareContact t))) ≤ t ^ 2 := by
  have residual := squareContact_residual bounded
  refine ⟨(le_infDist ⟨_, residual⟩).mpr ?_, ?_⟩
  · intro y member
    let normal := LinearMap.fst ℝ ℝ ℝ + t • LinearMap.snd ℝ ℝ ℝ
    have gap : 3 / 4 * t ^ 2 ≤ y.1 + t * y.2 :=
      convexHull_min (by rintro _ ⟨x, rfl⟩; exact squareContact_rotating_separator t x)
        (convex_halfSpace_ge normal.isLinear _) member
    have first : y.1 ≤ ‖y‖ := (le_abs_self _).trans <| by
      rw [Prod.norm_def, Real.norm_eq_abs]
      exact le_max_left _ _
    have second : t * y.2 ≤ ‖y‖ := by
      calc
        t * y.2 ≤ |t| * |y.2| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ |y.2| := mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr bounded)
        _ ≤ ‖y‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
    rw [dist_zero_left]
    linarith only [gap, first, second]
  · have upper := infDist_le_dist_of_mem (x := (0 : ℝ × ℝ)) residual
    simpa [dist_zero_left, Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t),
      max_eq_left (sq_nonneg t)] using upper

/-- Strict exclusion can require a moving covector even on a compact fixed
schedule domain with polynomial rows. -/
theorem squareContact_no_fixed_separator (a b : ℝ) :
    ¬ ∃ δ > 0, ∀ t ∈ Ioc (0 : ℝ) δ, ∀ x,
      0 < a * (squareContact t x).1 + b * (squareContact t x).2 := by
  rintro ⟨δ, δ_pos, separator⟩
  by_cases zero : b = 0
  · have impossible := separator δ ⟨δ_pos, le_rfl⟩ ⟨0, by norm_num⟩
    norm_num [squareContact, zero] at impossible
  let d : ℝ := 1 + |a| + |b|
  have d_pos : 0 < d := by dsimp [d]; positivity
  let x : ℝ := b / (2 * d)
  have x_ne : x ≠ 0 := div_ne_zero zero (by positivity)
  have x_bounded : x ∈ Icc (-1 : ℝ) 1 := by
    apply abs_le.mp
    dsimp [x]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * d)]
    apply (div_le_iff₀ (by positivity : 0 < 2 * d)).mpr
    dsimp [d]
    linarith only [abs_nonneg a, abs_nonneg b]
  have coord : b = 2 * d * x := by
    dsimp [x]
    field_simp [d_pos.ne']
  have factor : 0 < 2 * d - a := by
    dsimp [d]
    linarith only [le_abs_self a, abs_nonneg a, abs_nonneg b]
  have gain : 0 < b * x - a * x ^ 2 := by
    rw [coord]
    have positive := mul_pos factor (sq_pos_iff.mpr x_ne)
    nlinarith only [positive]
  let t := min (δ / 2) ((b * x - a * x ^ 2) / (2 * (1 + |b|)))
  have near : t ∈ Ioc (0 : ℝ) δ :=
    ⟨lt_min (by positivity) (by positivity), (min_le_left _ _).trans (by linarith)⟩
  have small : b * t ≤ (b * x - a * x ^ 2) / 2 := by
    calc
      b * t ≤ (1 + |b|) * t := mul_le_mul_of_nonneg_right (by linarith [le_abs_self b]) near.1.le
      _ ≤ (1 + |b|) * ((b * x - a * x ^ 2) / (2 * (1 + |b|))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = (b * x - a * x ^ 2) / 2 := by
        field_simp [show 1 + |b| ≠ 0 by positivity]
  have contradiction := separator t near ⟨x, x_bounded⟩
  change 0 < a * x ^ 2 + b * (t - x) at contradiction
  nlinarith only [gain, small, contradiction]

end Controls

/-- info: 'Max.BackwardEulerMomentPowerContact.signed_power_separator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_power_separator

/-- info: 'Max.BackwardEulerMomentPowerContact.distance_lower_of_power_contact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms distance_lower_of_power_contact

/-- info: 'Max.BackwardEulerMomentPowerContact.squareContact_distance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms squareContact_distance

/-- info: 'Max.BackwardEulerMomentPowerContact.squareContact_no_fixed_separator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms squareContact_no_fixed_separator

end

end Max.BackwardEulerMomentPowerContact
