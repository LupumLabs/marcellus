import Navier.Analysis.ShearCrossover
import Navier.Analysis.ShearWindow

/-!
#. The upper advantage boundary

Write h = √ε and σ = 2dx. The calibrated weight is
1 + 2d h² - 2dx h³. A global loss identity retains the complex phase and
controls the first-plane fraction even far from the pure second branch.
-/

namespace Navier.Shear.Nonlinear.Crossover

open Real Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

def phaseLoss (A D : ℂ) : ℝ := ‖A‖ ^ 2 * ‖D‖ - (conj A ^ 2 * D).im

theorem phaseLoss_nonneg (A D : ℂ) : 0 ≤ phaseLoss A D := by
  have bound := Complex.im_le_norm (conj A ^ 2 * D)
  rw [norm_mul, norm_pow, Complex.norm_conj] at bound
  exact sub_nonneg.mpr bound

variable {A D : ℂ} {d k C X h x a v : ℝ} {E : Set ℝ}

/-- The correction to the quadratic profile is one-sided on the whole sphere. -/
theorem endpoint_deficit (unit : ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1) (d a : ℝ) :
    score d (2 * d * (1 - a)) A D =
      2 * d * (1 - a) + d * a ^ 2 -
        d * ((‖A‖ ^ 2 - a) ^ 2 + ‖A‖ ^ 2 * (1 - ‖D‖) ^ 2 + 2 * phaseLoss A D) := by
  unfold score phaseLoss
  linear_combination (2 * d * (1 - a) + d * ‖A‖ ^ 2) * unit

def endpointWeight (d h x : ℝ) : ℝ := 1 + 2 * d * (1 - x * h) * h ^ 2

def endpointModel (d k h x : ℝ) (A D : ℂ) : ℝ :=
  h ^ 4 + h ^ 6 * score d (2 * d * (1 - x * h)) A D + h ^ 8 * k

def endpointCenter (d k h x : ℝ) : ℝ :=
  h ^ 4 * max 1 (endpointWeight d h x) + h ^ 8 * (k + d * x ^ 2)

def endpointError (d C X : ℝ) : ℝ := d * X ^ 3 + C * (X + 1) + C ^ 2 / (2 * d)

/-- Each competitor needs an upper comparison. A single lower trial suffices.
No maximizer or prior bound on its first-plane fraction is required. -/
structure Endpoint (d k C X h x : ℝ) (E : Set ℝ) : Prop where
  drive : 0 < d
  error : 0 ≤ C
  small : h ∈ Ioc (0 : ℝ) 1
  layer : x ∈ Icc (0 : ℝ) X
  chart : x * h ≤ 1
  upper : ∀ v ∈ E, ∃ A D : ℂ, ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1 ∧
    v ≤ endpointModel d k h x A D + C * h ^ 8 * (‖A‖ ^ 2 + h ^ 2)
  trial : ∃ v ∈ E, endpointModel d k h x (↑(√(x * h))) (↑(√(1 - x * h)) * Complex.I) -
    C * h ^ 8 * (x * h + h ^ 2) ≤ v

namespace Endpoint

variable (p : Endpoint d k C X h x E)

include p

theorem weight : 1 ≤ endpointWeight d h x := by
  have hd := p.drive
  have gap := sub_nonneg.mpr p.chart
  exact le_add_of_nonneg_right (by positivity)

private theorem model_eq (unit : ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1) :
    endpointModel d k h x A D = endpointCenter d k h x - d * h ^ 6 *
      ((‖A‖ ^ 2 - x * h) ^ 2 + ‖A‖ ^ 2 * (1 - ‖D‖) ^ 2 + 2 * phaseLoss A D) := by
  rw [endpointModel, endpointCenter, max_eq_right p.weight, endpointWeight,
    endpoint_deficit unit]
  ring

private theorem error_bound :
    d * h ^ 6 * (x * h) ^ 3 + C * h ^ 8 * (x * h + h ^ 2) +
      C ^ 2 / (2 * d) * h ^ 10 ≤ endpointError d C X * h ^ 9 := by
  have hd := p.drive
  have hc := p.error
  obtain ⟨hp, hs⟩ := p.small
  obtain ⟨hx, hX⟩ := p.layer
  have m := pow_le_pow_left₀ hx hX 3
  have cube := mul_le_mul_of_nonneg_left m (show 0 ≤ d * h ^ 9 by positivity)
  have lin := mul_le_mul_of_nonneg_left (add_le_add hX hs) (show 0 ≤ C * h ^ 9 by positivity)
  have tail := mul_le_mul_of_nonneg_left hs (show 0 ≤ C ^ 2 / (2 * d) * h ^ 9 by positivity)
  unfold endpointError
  linarith only [cube, lin, tail]

theorem upper_loss (unit : ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1)
    (bound : v ≤ endpointModel d k h x A D + C * h ^ 8 * (‖A‖ ^ 2 + h ^ 2)) :
    v + d * h ^ 6 * ((‖A‖ ^ 2 - x * h) ^ 2 / 2 + 2 * phaseLoss A D) ≤
      endpointCenter d k h x + endpointError d C X * h ^ 9 := by
  have hd := p.drive
  have hx := p.layer.1
  have hp := p.small.1
  have loss : 0 ≤ d * h ^ 6 * (‖A‖ ^ 2 * (1 - ‖D‖) ^ 2) := by positivity
  have cube : 0 ≤ d * h ^ 6 * (x * h) ^ 3 := by positivity
  have absorb : C * h ^ 8 * (‖A‖ ^ 2 - x * h) ≤
      d * h ^ 6 * (‖A‖ ^ 2 - x * h) ^ 2 / 2 + C ^ 2 / (2 * d) * h ^ 10 := by
    field_simp
    linarith only [sq_nonneg (d * (‖A‖ ^ 2 - x * h) - C * h ^ 2)]
  rw [p.model_eq unit] at bound
  linarith only [bound, absorb, loss, cube, p.error_bound]

omit p in
private theorem trial_facts (ha : a ∈ Icc (0 : ℝ) 1) :
    let A : ℂ := ↑(√a)
    let D : ℂ := ↑(√(1 - a)) * Complex.I
    ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1 ∧ ‖A‖ ^ 2 = a ∧
      (1 - ‖D‖) ^ 2 ≤ a ^ 2 ∧ phaseLoss A D = 0 := by
  have gap := sub_nonneg.mpr ha.2
  have hA : ‖(↑(√a) : ℂ)‖ ^ 2 = a := by
    rw [Complex.norm_of_nonneg (sqrt_nonneg _), Real.sq_sqrt ha.1]
  have hD : ‖(↑(√(1 - a)) : ℂ) * Complex.I‖ = √(1 - a) := by
    rw [norm_mul, Complex.norm_I, Complex.norm_of_nonneg (sqrt_nonneg _), mul_one]
  dsimp only
  refine ⟨by rw [hA, hD, Real.sq_sqrt gap]; ring, hA, ?_, ?_⟩
  · have hi : √(1 - a) ≤ 1 := (Real.sqrt_le_left zero_le_one).mpr (by linarith [ha.1])
    have lo : 1 - a ≤ √(1 - a) := by
      nlinarith only [Real.sq_sqrt gap, mul_le_mul_of_nonneg_left hi (sqrt_nonneg (1 - a))]
    rw [hD]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hi) (by linarith only [lo]) _
  · rw [phaseLoss, hA, hD, Complex.conj_ofReal, ← Complex.ofReal_pow, Real.sq_sqrt ha.1,
      ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, mul_one, zero_mul, add_zero, sub_self]

theorem lower_trial :
    ∃ v ∈ E, endpointCenter d k h x - endpointError d C X * h ^ 9 ≤ v := by
  have hd := p.drive
  have hp := p.small.1
  have ha := mul_nonneg p.layer.1 hp.le
  obtain ⟨unit, frac, dr, phase⟩ := trial_facts ⟨ha, p.chart⟩
  obtain ⟨v, hv, lower⟩ := p.trial
  rw [p.model_eq unit, phase, frac, sub_self] at lower
  have loss := mul_le_mul_of_nonneg_left dr (show 0 ≤ d * h ^ 6 * (x * h) by positivity)
  have tail : 0 ≤ C ^ 2 / (2 * d) * h ^ 10 := by positivity
  exact ⟨v, hv, by linarith only [lower, loss, p.error_bound, tail]⟩

private theorem cap : ∀ v ∈ E, v ≤ endpointCenter d k h x + endpointError d C X * h ^ 9 := by
  intro v hv
  obtain ⟨A, D, unit, bound⟩ := p.upper v hv
  have hd := p.drive
  have phase := phaseLoss_nonneg A D
  exact (le_add_of_nonneg_right (by positivity)).trans (p.upper_loss unit bound)

/-- Uniform O(ε^(9/2)) error, including x = 0, without an attainment hypothesis. -/
theorem sup_bound :
    |sSup E - h ^ 4 * max 1 (endpointWeight d h x) - h ^ 8 * (k + d * x ^ 2)| ≤
      endpointError d C X * h ^ 9 := by
  obtain ⟨v, hv, lower⟩ := p.lower_trial
  have lo := lower.trans (le_csSup (show BddAbove E from ⟨_, p.cap⟩) hv)
  have hi := csSup_le (show E.Nonempty from ⟨v, hv⟩) p.cap
  unfold endpointCenter at lo hi
  rw [abs_le]
  constructor <;> linarith only [lo, hi]

/-- Simultaneous phase and split stability for every near-maximal comparison. -/
theorem near_loss {δ : ℝ} (unit : ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1)
    (bound : v ≤ endpointModel d k h x A D + C * h ^ 8 * (‖A‖ ^ 2 + h ^ 2))
    (near : sSup E - δ * h ^ 9 ≤ v) :
    d * ((‖A‖ ^ 2 - x * h) ^ 2 / 2 + 2 * phaseLoss A D) ≤
      (2 * endpointError d C X + δ) * h ^ 3 := by
  have lo := (abs_le.mp p.sup_bound).1
  have hi := p.upper_loss unit bound
  unfold endpointCenter at hi
  apply (mul_le_mul_iff_right₀ (pow_pos p.small.1 6)).mp
  linarith only [lo, hi, near]

/-- Mixed near winners can be certified even when the best energy is below linear. -/
theorem mixed_below {δ : ℝ} (half : 2 * x * h ≤ 1)
    (split : (2 * endpointError d C X + δ) * h < d * x ^ 2 / 2)
    (negative : k + d * x ^ 2 + endpointError d C X * h < 0) :
    sSup E < h ^ 4 * max 1 (endpointWeight d h x) ∧
      ∀ v ∈ E, sSup E - δ * h ^ 9 ≤ v →
        ∃ A D : ℂ, ‖A‖ ^ 2 + ‖D‖ ^ 2 = 1 ∧ ‖A‖ ^ 2 ∈ Ioo (0 : ℝ) 1 ∧
          v ≤ endpointModel d k h x A D + C * h ^ 8 * (‖A‖ ^ 2 + h ^ 2) := by
  have hd := p.drive
  have hp := p.small.1
  constructor
  · linarith only [(abs_le.mp p.sup_bound).2, mul_lt_mul_of_pos_left negative (pow_pos hp 8)]
  intro v hv near
  obtain ⟨A, D, unit, bound⟩ := p.upper v hv
  refine ⟨A, D, unit, ?_, bound⟩
  have small : (‖A‖ ^ 2 - x * h) ^ 2 < (x * h) ^ 2 := by
    apply (mul_lt_mul_iff_right₀ hd).mp
    linarith only [p.near_loss unit bound near, mul_lt_mul_of_pos_left split (pow_pos hp 2),
      mul_nonneg hd.le (phaseLoss_nonneg A D)]
  have u := abs_lt.mp (lt_of_lt_of_le (sq_lt_sq.mp small)
    (le_of_eq (abs_of_nonneg (mul_nonneg p.layer.1 hp.le))))
  exact ⟨by linarith only [u.1], by linarith only [u.2, half]⟩

/-- If k = -d b², any zero lies within an explicit O(ε²) weight interval.
The displacement coefficient 2 d b is 2 √(-d k). -/
theorem crossing {b : ℝ} (hb : 0 < b) (hk : k = -d * b ^ 2)
    (hit : sSup E = h ^ 4 * max 1 (endpointWeight d h x)) :
    |endpointWeight d h x - (1 + 2 * d * h ^ 2 - 2 * d * b * h ^ 3)| ≤
      2 * endpointError d C X / b * h ^ 4 := by
  have hd := p.drive
  have hp := p.small.1
  have hx := p.layer.1
  have sup := p.sup_bound
  rw [hit, sub_self, zero_sub, abs_neg, abs_mul, abs_of_pos (pow_pos hp 8), hk] at sup
  have est : d * b * |x - b| ≤ endpointError d C X * h := by
    calc
      _ ≤ d * (x + b) * |x - b| := by gcongr; linarith
      _ = |-d * b ^ 2 + d * x ^ 2| := by
        rw [← abs_of_pos (show 0 < d * (x + b) by positivity), ← abs_mul]
        congr 1
        ring
      _ ≤ _ := by
        apply (mul_le_mul_iff_right₀ (pow_pos hp 8)).mp
        linarith only [sup]
  rw [show endpointWeight d h x - (1 + 2 * d * h ^ 2 - 2 * d * b * h ^ 3) =
      -(2 * d * h ^ 3 * (x - b)) by unfold endpointWeight; ring,
    abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * d * h ^ 3)]
  apply (mul_le_mul_iff_right₀ hb).mp
  conv_rhs => rw [← mul_assoc b, mul_div_cancel₀ _ hb.ne']
  linarith only [mul_le_mul_of_nonneg_left est (pow_pos hp 3).le]

end Endpoint

variable {P : Set (ℝ × ℝ)}

/-- The comparison at x = 0 supplies its own second-channel gap.
Only the endpoint layer needs two-sided comparisons. -/
theorem advantage_boundary {b : ℝ} (hb : 0 < b) (hk : k = -d * b ^ 2)
    (hX : 0 < X) (energy : ∀ z ∈ P, 0 ≤ z.1 ∧ 0 ≤ z.2)
    (model : ∀ x ∈ Icc (0 : ℝ) X, Endpoint d k C X h x (weighted P (endpointWeight d h x)))
    (left : k + endpointError d C X * h < 0)
    (right : endpointError d C X * h < k + d * X ^ 2) :
    ∃ w : ℝ, 1 < w ∧
      |w - (1 + 2 * d * h ^ 2 - 2 * d * b * h ^ 3)| ≤ 2 * endpointError d C X / b * h ^ 4 ∧
      ∀ u ≥ (1 : ℝ),
        (sSup (weighted P u) = h ^ 4 * max 1 u ↔ u = w) ∧
        (h ^ 4 * max 1 u < sSup (weighted P u) ↔ u < w) ∧
        (sSup (weighted P u) < h ^ 4 * max 1 u ↔ w < u) := by
  have p₀ := model 0 (left_mem_Icc.mpr hX.le)
  have pX := model X (right_mem_Icc.mpr hX.le)
  have hp := p₀.small.1
  have sign₀ : secondExcess P h (endpointWeight d h 0) < 0 := by
    have up := (abs_le.mp p₀.sup_bound).2
    rw [max_eq_right p₀.weight] at up
    unfold secondExcess
    linarith only [up, mul_lt_mul_of_pos_left left (pow_pos hp 8)]
  obtain ⟨_, ⟨z, hz, rfl⟩, _⟩ := p₀.lower_trial
  have gap := DetectorGap.of_loss ⟨z, hz⟩ energy (zero_lt_one.trans_le p₀.weight)
    ⟨_, p₀.cap⟩ (sub_neg.mp sign₀)
  have signX : 0 < secondExcess P h (endpointWeight d h X) := by
    have lo := (abs_le.mp pX.sup_bound).1
    rw [max_eq_right pX.weight] at lo
    unfold secondExcess
    linarith only [lo, mul_lt_mul_of_pos_left right (pow_pos hp 8)]
  have cont : Continuous (fun x => secondExcess P h (endpointWeight d h x)) :=
    gap.continuous.comp (show Continuous (endpointWeight d h) by unfold endpointWeight; fun_prop)
  obtain ⟨x, hx, zero⟩ := intermediate_value_Ioo hX.le cont.continuousOn
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨sign₀, signX⟩)
  have p := model x (Ioo_subset_Icc_self hx)
  have hit : sSup (weighted P (endpointWeight d h x)) = h ^ 4 * max 1 (endpointWeight d h x) := by
    rw [max_eq_right p.weight]
    exact sub_eq_zero.mp zero
  refine ⟨endpointWeight d h x, ?_, p.crossing hb hk hit, ?_⟩
  · have hd := p.drive
    have pos := sub_pos.mpr ((mul_lt_mul_of_pos_right hx.2 hp).trans_le pX.chart)
    exact lt_add_of_pos_right _ (by positivity)
  intro u hu
  rw [max_eq_right hu, ← sub_eq_zero, ← sub_pos, ← sub_neg (a := sSup (weighted P u)) (b := h ^ 4 * u)]
  change (secondExcess P h u = 0 ↔ _) ∧ (0 < secondExcess P h u ↔ _) ∧
    (secondExcess P h u < 0 ↔ _)
  rw [← zero]
  exact ⟨gap.strict.injective.eq_iff, gap.strict.lt_iff_gt, gap.strict.lt_iff_gt⟩

private theorem quadratic_bump {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1 / 2)) :
    ∃ R : ℝ → ℝ, Continuous R ∧ (∀ t ∈ Icc (0 : ℝ) 1, R t ∈ Icc 0 (s ^ 4 * t)) ∧
      let F := fun t => 2 * s ^ 2 * t - t ^ 2 + R t
      let a := s ^ 2 + s ^ 3
      a ∈ Ioo (0 : ℝ) 1 ∧ ∀ t ≠ a, F t < F a := by
  obtain ⟨pos, small⟩ := hs
  let a := s ^ 2 + s ^ 3
  let R := fun t : ℝ => max 0 (s ^ 4 * t - |t - a|)
  refine ⟨R, by unfold R; fun_prop, ?_, ?_⟩
  · intro t ht
    exact ⟨le_max_left _ _, max_le (mul_nonneg (by positivity) ht.1)
      (sub_le_self _ (abs_nonneg _))⟩
  have h2 := pow_le_pow_left₀ pos.le small 2
  have h3 := pow_le_pow_left₀ pos.le small 3
  have h4 := pow_le_pow_left₀ pos.le small 4
  have ha : 0 < a := by unfold a; positivity
  have slope : |s ^ 4 - 2 * s ^ 3| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [h3, h4, pow_pos pos 3, pow_pos pos 4]
  have peak : R a = s ^ 4 * a := by
    unfold R
    rw [sub_self, abs_zero, sub_zero, max_eq_right (by positivity)]
  refine ⟨⟨ha, by linarith only [h2, h3]⟩, ?_⟩
  intro t ne
  change 2 * s ^ 2 * t - t ^ 2 + R t < 2 * s ^ 2 * a - a ^ 2 + R a
  rw [peak]
  have loss := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
  have lip : (s ^ 4 - 2 * s ^ 3) * (t - a) ≤ |t - a| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) slope
  unfold R
  rcases le_total 0 (s ^ 4 * t - |t - a|) with h | h
  · rw [max_eq_right h]
    unfold a at *
    linarith only [loss, lip]
  · rw [max_eq_left h]
    unfold a
    linarith only [sq_nonneg (t - s ^ 2), pow_pos pos 7]

/-- Take ε = s⁴ and d = x = 1. After division by ε³ a continuous
error bounded by 5εt moves the unique radial optimum from the predicted
s² to s² + s³. The value bound alone cannot give O(ε) split accuracy. -/
theorem split_stress {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1 / 2)) :
    ∃ R : ℝ → ℝ, Continuous R ∧ (∀ t ∈ Icc (0 : ℝ) 1, R t ∈ Icc 0 (5 * s ^ 4 * t)) ∧
      let F := fun t => radial 1 (2 * (1 - s ^ 2)) (√(1 - t)) + R t
      let a := s ^ 2 + s ^ 3
      a ∈ Ioo (0 : ℝ) 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, t ≠ a → F t < F a := by
  obtain ⟨B, cont, bound, ha, strict⟩ := quadratic_bump hs
  let a := s ^ 2 + s ^ 3
  let tail := fun t : ℝ => t * (1 - √(1 - t)) ^ 2
  let R := fun t => B t + min (tail t) (4 * s ^ 4 * t)
  have small : a ≤ 2 * s ^ 2 := by
    unfold a
    linarith only [mul_le_mul_of_nonneg_right hs.2 (sq_nonneg s), sq_nonneg s]
  have fit : tail a ≤ 4 * s ^ 4 * a := by
    have root := sq_sqrt (sub_nonneg.mpr ha.2.le)
    have lo : 0 ≤ 1 - √(1 - a) :=
      sub_nonneg.mpr ((Real.sqrt_le_left zero_le_one).mpr (by linarith [ha.1]))
    have hi : 1 - √(1 - a) ≤ 2 * s ^ 2 := by
      linarith only [small, root, mul_nonneg lo (sqrt_nonneg (1 - a))]
    unfold tail
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lo hi 2) ha.1.le]
  have identity (t : ℝ) (ht : t ≤ 1) :
      radial 1 (2 * (1 - s ^ 2)) (√(1 - t)) =
        2 * (1 - s ^ 2) + (2 * s ^ 2 * t - t ^ 2) - tail t := by
    unfold radial tail
    rw [sub_sq (1 : ℝ) (√(1 - t)), sq_sqrt (sub_nonneg.mpr ht)]
    ring
  refine ⟨R, by unfold R tail; fun_prop, ?_, ha, ?_⟩
  · intro t ht
    have nn := ht.1
    refine ⟨add_nonneg (bound t ht).1 (le_min (mul_nonneg nn (sq_nonneg _)) (by positivity)), ?_⟩
    unfold R
    linarith only [(bound t ht).2, min_le_right (tail t) (4 * s ^ 4 * t)]
  · intro t ht ne
    dsimp only [R]
    rw [identity t ht.2, identity a ha.2.le, min_eq_left fit]
    linarith only [strict t ne, min_le_left (tail t) (4 * s ^ 4 * t)]

private theorem radial_tail {t : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 2)) (ht : t ∈ Icc (0 : ℝ) 1) :
    a * (1 - √(1 - a)) ^ 2 - t * (1 - √(1 - t)) ^ 2 ≤ 3 * a ^ 2 * |t - a| := by
  have h₀ := ha.1
  have h₁ := ht.1
  have ha' : 0 ≤ 1 - a := by linarith [ha.2]
  have ht' := sub_nonneg.mpr ht.2
  have ra := Real.sq_sqrt ha'
  have rt := Real.sq_sqrt ht'
  have lo : 1 / 2 ≤ √(1 - a) := Real.le_sqrt_of_sq_le (by linarith [ha.2])
  have hi : √(1 - a) ≤ 1 := (Real.sqrt_le_left zero_le_one).mpr (by linarith)
  have ht₁ : √(1 - t) ≤ 1 := (Real.sqrt_le_left zero_le_one).mpr (by linarith)
  rcases le_total a t with le | le
  · have r := Real.sqrt_le_sqrt (sub_le_sub_left le 1)
    apply le_trans _ (show 0 ≤ 3 * a ^ 2 * |t - a| by positivity)
    exact sub_nonpos.mpr (mul_le_mul le (pow_le_pow_left₀ (sub_nonneg.mpr hi)
      (sub_le_sub_left r 1) 2) (sq_nonneg _) h₁)
  have r := Real.sqrt_le_sqrt (sub_le_sub_left le 1)
  have diff : √(1 - t) - √(1 - a) ≤ a - t := by
    linarith only [rt, ra, mul_le_mul_of_nonneg_right
      (show 1 ≤ √(1 - t) + √(1 - a) by linarith only [r, lo]) (sub_nonneg.mpr r)]
  have lin : 1 - √(1 - a) ≤ a := by
    linarith only [ra, mul_le_mul_of_nonneg_right hi (sqrt_nonneg (1 - a))]
  have u := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr hi) lin 2) (sub_nonneg.mpr le)
  have v := mul_le_mul le (mul_le_mul (show 2 - √(1 - a) - √(1 - t) ≤ 2 * a by linarith)
    diff (sub_nonneg.mpr r) (by positivity)) (mul_nonneg (by linarith) (sub_nonneg.mpr r)) h₀
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr le)]
  linarith only [u, v]

/-- A one-sided residual slope from the trial to the winner restores the
O(ε) split estimate for the exact radial score. Put a = x h and L = C h². -/
theorem split_refinement {t L : ℝ} {R : ℝ → ℝ} (hd : 0 < d)
    (ha : a ∈ Icc (0 : ℝ) (1 / 2)) (ht : t ∈ Icc (0 : ℝ) 1) (hL : 0 ≤ L)
    (slope : R t - R a ≤ L * |t - a|)
    (win : radial d (2 * d * (1 - a)) (√(1 - a)) + R a ≤
      radial d (2 * d * (1 - a)) (√(1 - t)) + R t) :
    d * |t - a| ≤ 3 * d * a ^ 2 + L := by
  have tail := mul_le_mul_of_nonneg_left (radial_tail ha ht) hd.le
  have ra := Real.sq_sqrt (show 0 ≤ 1 - a by linarith [ha.2])
  have rt := Real.sq_sqrt (sub_nonneg.mpr ht.2)
  unfold radial at win
  rw [ra, rt] at win
  rw [sub_sq, sub_sq, ra, rt] at tail
  rcases eq_or_ne t a with eq | ne
  · rw [eq, sub_self, abs_zero, mul_zero]
    positivity
  apply (mul_le_mul_iff_left₀ (abs_pos.mpr (sub_ne_zero.mpr ne))).mp
  rw [mul_assoc d, ← sq, sq_abs]
  linarith only [win, slope, tail]

end
end Navier.Shear.Nonlinear.Crossover

/-- info: 'Navier.Shear.Nonlinear.Crossover.endpoint_deficit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.endpoint_deficit

/-- info: 'Navier.Shear.Nonlinear.Crossover.Endpoint.sup_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.Endpoint.sup_bound

/-- info: 'Navier.Shear.Nonlinear.Crossover.Endpoint.near_loss' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.Endpoint.near_loss

/-- info: 'Navier.Shear.Nonlinear.Crossover.Endpoint.mixed_below' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.Endpoint.mixed_below

/-- info: 'Navier.Shear.Nonlinear.Crossover.Endpoint.crossing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.Endpoint.crossing

/-- info: 'Navier.Shear.Nonlinear.Crossover.advantage_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.advantage_boundary

/-- info: 'Navier.Shear.Nonlinear.Crossover.split_stress' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.split_stress

/-- info: 'Navier.Shear.Nonlinear.Crossover.split_refinement' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Crossover.split_refinement
