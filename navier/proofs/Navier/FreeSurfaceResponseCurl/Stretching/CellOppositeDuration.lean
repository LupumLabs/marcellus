import Navier.FreeSurfaceResponseCurl.Stretching.CellSigns

/-! Bounds for the fraction of a cell in which two signed quantities have
strictly opposite signs. Both polynomials use the same dyadic subdivision. -/

namespace Navier.FreeSurfaceResponseCurl.Stretching.CellOppositeDuration

open CellSigns MeasureTheory Set
open scoped Interval

set_option autoImplicit false
set_option warningAsError true

private def vectorValue (a : Vector ℚ 7) (i : Fin 7) : ℚ :=
  a[i.val]'i.isLt

private theorem vectorValue_ofFn (a : Fin 7 → ℚ) : vectorValue (Vector.ofFn a) = a :=
  funext fun i => Vector.getElem_ofFn i.isLt

-- Vectors materialize each child once before classification and subdivision.
private def coverageVectors : ℕ → Vector ℚ 7 → Vector ℚ 7 → ℚ × ℚ
  | fuel, a, b =>
    match classify (vectorValue a) (vectorValue b) with
    | some true => (1, 1)
    | some false => (0, 0)
    | none =>
      match fuel with
      | 0 => (0, 1)
      | fuel + 1 =>
        let left := coverageVectors fuel
          (Vector.ofFn (first (vectorValue a))) (Vector.ofFn (first (vectorValue b)))
        let right := coverageVectors fuel
          (Vector.ofFn (second (vectorValue a))) (Vector.ofFn (second (vectorValue b)))
        ((left.1 + right.1) / 2, (left.2 + right.2) / 2)

/-- The bounds on a unit interval in its own coordinates. Unknown leaves
contribute their full width to the upper bound and zero to the lower bound. -/
def coverage (fuel : ℕ) (a b : Fin 7 → ℚ) : ℚ × ℚ :=
  coverageVectors fuel (Vector.ofFn a) (Vector.ofFn b)

/-- Eight dyadic subdivisions bound the fraction for two time polynomials
given by their seven monomial coefficients. -/
def oppositeBounds (a b : Fin 7 → ℚ) : ℚ × ℚ :=
  if a = b then (0, 0)
  else coverage 8 (controls a) (controls b)

noncomputable section

def oppositeSet (f g : ℝ → ℝ) : Set ℝ := {theta | f theta * g theta < 0}

private def oppositeIndicator (f g : ℝ → ℝ) : ℝ → ℝ :=
  (oppositeSet f g).indicator (fun _ => 1)

private def oppositeDuration (f g : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ theta in a..b, oppositeIndicator f g theta

/-- The fraction of the normalized cell with strictly opposite signs. -/
def oppositeFraction (f g : ℝ → ℝ) : ℝ :=
  oppositeDuration f g 0 1

theorem oppositeSet_measurable {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    MeasurableSet (oppositeSet f g) :=
  ((hf.mul hg).isOpen_preimage _ isOpen_Iio).measurableSet

private theorem duration_eq_volume {f g : ℝ → ℝ} {a b : ℝ}
    (hevent : MeasurableSet (oppositeSet f g)) (hab : a ≤ b) :
    oppositeDuration f g a b = volume.real (Icc a b ∩ oppositeSet f g) := by
  rw [oppositeDuration, intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc,
    oppositeIndicator, setIntegral_indicator hevent, setIntegral_const, smul_eq_mul, mul_one]

theorem oppositeFraction_eq_volume {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    oppositeFraction f g = volume.real (Icc (0 : ℝ) 1 ∩ oppositeSet f g) :=
  duration_eq_volume (oppositeSet_measurable hf hg) zero_le_one

theorem oppositeFraction_congr {f g f' g' : ℝ → ℝ}
    (h : ∀ theta ∈ Ioo (0 : ℝ) 1, f theta * g theta < 0 ↔ f' theta * g' theta < 0) :
    oppositeFraction f g = oppositeFraction f' g' := by
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro theta htheta
  simp [oppositeIndicator, oppositeSet, indicator, h theta htheta]

theorem oppositeFraction_self (f : ℝ → ℝ) : oppositeFraction f f = 0 := by
  have empty : oppositeSet f f = ∅ := by
    ext theta
    simp [oppositeSet, not_lt.mpr (mul_self_nonneg (f theta))]
  simp [oppositeFraction, oppositeDuration, oppositeIndicator, empty]

theorem oppositeFraction_const_mul (f g : ℝ → ℝ) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    oppositeFraction (fun theta => c * f theta) (fun theta => d * g theta) =
      oppositeFraction f g := by
  apply oppositeFraction_congr
  intro theta _
  rw [show c * f theta * (d * g theta) = (c * d) * (f theta * g theta) by ring]
  constructor
  · intro negative
    by_contra! nonneg
    exact (not_lt_of_ge (mul_nonneg (mul_pos hc hd).le nonneg)) negative
  · exact mul_neg_of_pos_of_neg (mul_pos hc hd)

private theorem oppositeFraction_bounded {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    oppositeFraction f g ∈ Icc (0 : ℝ) 1 := by
  rw [oppositeFraction_eq_volume hf hg]
  refine ⟨measureReal_nonneg, ?_⟩
  calc
    _ ≤ volume.real (Icc (0 : ℝ) 1) :=
      measureReal_mono inter_subset_left isCompact_Icc.measure_lt_top.ne
    _ = 1 := by simp [Real.volume_real_Icc]

private theorem indicator_intervalIntegrable {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (a b : ℝ) : IntervalIntegrable (oppositeIndicator f g) volume a b := by
  rw [intervalIntegrable_iff]
  exact (intervalIntegrable_iff.mp (intervalIntegrable_const (c := (1 : ℝ)))).indicator
    (oppositeSet_measurable hf hg)

private theorem oppositeDuration_eq_affine (f g : ℝ → ℝ) (start duration : ℝ) :
    oppositeDuration f g start (start + duration) =
      duration * oppositeFraction (fun theta => f (start + duration * theta))
        (fun theta => g (start + duration * theta)) := by
  have indicator_comp (theta : ℝ) :
      oppositeIndicator (fun x => f (start + duration * x)) (fun x => g (start + duration * x)) theta =
        oppositeIndicator f g (start + duration * theta) := by
    simp [oppositeIndicator, oppositeSet, indicator]
  simp only [oppositeFraction, oppositeDuration, indicator_comp]
  symm
  simpa only [smul_eq_mul, mul_zero, add_zero, mul_one] using
    intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
      (oppositeIndicator f g) duration start

/-- Unit-cell fraction equals the physical measure of opposite-sign seconds
divided by the cell duration. -/
theorem oppositeFraction_eq_physical {f g : ℝ → ℝ} (hevent : MeasurableSet (oppositeSet f g))
    (start : ℝ) {duration : ℝ} (h : 0 < duration) :
    oppositeFraction (fun theta => f (start + duration * theta))
      (fun theta => g (start + duration * theta)) =
      duration⁻¹ * volume.real (Icc start (start + duration) ∩ oppositeSet f g) := by
  rw [← duration_eq_volume hevent (le_add_of_nonneg_right h.le), oppositeDuration_eq_affine,
    ← mul_assoc, inv_mul_cancel₀ h.ne', one_mul]

private theorem subdivision_fraction (a b : Fin 7 → ℚ) :
    oppositeFraction (bernsteinValue a) (bernsteinValue b) =
      (oppositeFraction (bernsteinValue (first a)) (bernsteinValue (first b)) +
        oppositeFraction (bernsteinValue (second a)) (bernsteinValue (second b))) / 2 := by
  let f := bernsteinValue a
  let g := bernsteinValue b
  have hf : Continuous f := bernsteinValue_continuous a
  have hg : Continuous g := bernsteinValue_continuous b
  have add : oppositeDuration f g 0 (1 / 2) + oppositeDuration f g (1 / 2) 1 =
      oppositeFraction f g :=
    intervalIntegral.integral_add_adjacent_intervals
      (indicator_intervalIntegrable hf hg _ _) (indicator_intervalIntegrable hf hg _ _)
  have lower (v : Fin 7 → ℚ) : bernsteinValue (first v) =
      fun theta => bernsteinValue v (0 + (1 / 2 : ℝ) * theta) := by
    funext theta
    rw [first_value]
    congr 1
    ring
  have upper (v : Fin 7 → ℚ) : bernsteinValue (second v) =
      fun theta => bernsteinValue v (1 / 2 + (1 / 2 : ℝ) * theta) := by
    funext theta
    rw [second_value]
    congr 1
    ring
  have low : oppositeDuration f g 0 (1 / 2) =
      (1 / 2) * oppositeFraction (bernsteinValue (first a)) (bernsteinValue (first b)) := by
    rw [lower, lower]
    simpa only [zero_add] using oppositeDuration_eq_affine f g 0 (1 / 2)
  have high : oppositeDuration f g (1 / 2) 1 =
      (1 / 2) * oppositeFraction (bernsteinValue (second a)) (bernsteinValue (second b)) := by
    rw [upper, upper]
    simpa only [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] using
      oppositeDuration_eq_affine f g (1 / 2) (1 / 2)
  rw [← add, low, high]
  ring

private theorem classified_fraction {a b : Fin 7 → ℚ} {result : Bool}
    (h : classify a b = some result) :
    oppositeFraction (bernsteinValue a) (bernsteinValue b) = if result then 1 else 0 := by
  let c : ℝ := if result then 1 else 0
  change oppositeFraction (bernsteinValue a) (bernsteinValue b) = c
  calc
    _ = ∫ _ in (0 : ℝ)..1, c := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro theta htheta
      simp [oppositeIndicator, oppositeSet, indicator, c, classify_sound a b htheta h]
    _ = c := by simp

theorem coverage_sound (fuel : ℕ) (a b : Fin 7 → ℚ) :
    oppositeFraction (bernsteinValue a) (bernsteinValue b) ∈
      Icc ((coverage fuel a b).1 : ℝ) ((coverage fuel a b).2 : ℝ) := by
  induction fuel using Nat.strong_induction_on generalizing a b with
  | h fuel ih =>
    cases hclass : classify a b with
    | some result =>
      have hfrac := classified_fraction hclass
      cases fuel <;> cases result <;> simp [coverage, coverageVectors, vectorValue_ofFn, hclass, hfrac]
    | none =>
      cases fuel with
      | zero =>
        simpa [coverage, coverageVectors, vectorValue_ofFn, hclass] using
          oppositeFraction_bounded (bernsteinValue_continuous a) (bernsteinValue_continuous b)
      | succ fuel =>
        have left := ih fuel (Nat.lt_succ_self _) (first a) (first b)
        have right := ih fuel (Nat.lt_succ_self _) (second a) (second b)
        rw [subdivision_fraction]
        simp only [coverage, coverageVectors, vectorValue_ofFn, hclass, mem_Icc,
          Rat.cast_div, Rat.cast_add, Rat.cast_ofNat] at left right ⊢
        exact ⟨div_le_div_of_nonneg_right (add_le_add left.1 right.1) (by norm_num),
          div_le_div_of_nonneg_right (add_le_add left.2 right.2) (by norm_num)⟩

theorem oppositeBounds_sound (p q : Polynomial ℚ) (hp : p.natDegree ≤ 6) (hq : q.natDegree ≤ 6) :
    let bounds := oppositeBounds (fun k => p.coeff k.val) (fun k => q.coeff k.val)
    oppositeFraction (CellPolynomial.timeValue p) (CellPolynomial.timeValue q) ∈
      Icc (bounds.1 : ℝ) (bounds.2 : ℝ) := by
  have powered (p : Polynomial ℚ) (hp : p.natDegree ≤ 6) :
      CellPolynomial.timeValue p = powerValue (fun k => p.coeff k.val) :=
    funext (timeValue_eq_powerValue p hp)
  rw [powered p hp, powered q hq]
  generalize (fun k : Fin 7 => p.coeff k.val) = a
  generalize (fun k : Fin 7 => q.coeff k.val) = b
  dsimp only
  unfold oppositeBounds
  split
  · rename_i same
    subst b
    simp [oppositeFraction_self]
  · have controlled (a : Fin 7 → ℚ) : bernsteinValue (controls a) = powerValue a :=
      funext (controls_value a)
    simpa only [controlled] using coverage_sound 8 (controls a) (controls b)

end
end Navier.FreeSurfaceResponseCurl.Stretching.CellOppositeDuration
