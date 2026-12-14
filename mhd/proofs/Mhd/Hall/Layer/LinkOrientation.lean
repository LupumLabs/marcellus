import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Orientation hidden from scalar link compliance

The parameter is the signed amplitude of a shifted Legendre polynomial in
the resistance coordinate. Both loads have explicit Dirichlet solutions,
so the mixed entry can be evaluated with either convention for the tests.
-/

namespace Mhd.HallLayer.LinkOrientation

open Finset MeasureTheory

noncomputable section

def cubic (y : ℝ) : ℝ := 20 * y ^ 3 - 30 * y ^ 2 + 12 * y - 1

def profile (a y : ℝ) : ℝ := 1 + a * cubic y

theorem reflected (a y : ℝ) : profile a (1 - y) = profile (-a) y := by
  unfold profile cubic
  ring

theorem profile_bounds (a : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    1 - |a| ≤ profile a y ∧ profile a y ≤ 1 + |a| := by
  have lower (x : ℝ) (hx : 0 ≤ x) : 0 ≤ 1 + cubic x := by
    rw [show 1 + cubic x = x * (20 * (x - 3 / 4) ^ 2 + 3 / 4) by unfold cubic; ring]
    positivity
  have hc : |cubic y| ≤ 1 := by
    rw [abs_le]
    have h := lower (1 - y) (sub_nonneg.mpr hy.2)
    rw [show cubic (1 - y) = -cubic y by unfold cubic; ring] at h
    constructor <;> linarith [lower y hy.1]
  have h : |a * cubic y| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hc
  unfold profile
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  constructor <;> linarith

/-- The constant test has load `profile a`. -/
def bubble (a y : ℝ) : ℝ :=
  (y - y ^ 2) / 2 + a * (y ^ 2 / 2 - 2 * y ^ 3 + 5 * y ^ 4 / 2 - y ^ 5)

/-- The signed linear test has load `profile a y * (y - 1/2)`. -/
def linearBubble (a y : ℝ) : ℝ :=
  y ^ 2 / 4 - y ^ 3 / 6 - y / 12 +
    a * (2 * y ^ 5 - 2 * y ^ 6 / 3 - 9 * y ^ 4 / 4 + 7 * y ^ 3 / 6 - y ^ 2 / 4)

def Dirichlet (f u : ℝ → ℝ) : Prop :=
  u 0 = 0 ∧ u 1 = 0 ∧ Differentiable ℝ u ∧ Differentiable ℝ (deriv u) ∧
    ∀ y, -deriv (deriv u) y = f y

theorem bubble_dirichlet (a : ℝ) : Dirichlet (profile a) (bubble a) := by
  have h : deriv (bubble a) = fun y ↦
      1 / 2 - y + a * (y - 6 * y ^ 2 + 10 * y ^ 3 - 5 * y ^ 4) := by
    funext y
    unfold bubble
    simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_const_mul_field,
      deriv_div_const, deriv_id'', deriv_pow_field]
    norm_num
    ring
  unfold Dirichlet
  rw [h]
  refine ⟨by norm_num [bubble], by norm_num [bubble], by unfold bubble; fun_prop,
    by fun_prop, fun y ↦ ?_⟩
  unfold profile cubic
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_const_mul_field,
    deriv_id'', deriv_pow_field]
  norm_num
  ring

theorem linearBubble_dirichlet (a : ℝ) :
    Dirichlet (fun y ↦ profile a y * (y - 1 / 2)) (linearBubble a) := by
  have h : deriv (linearBubble a) = fun y ↦
      y / 2 - y ^ 2 / 2 - 1 / 12 +
        a * (10 * y ^ 4 - 4 * y ^ 5 - 9 * y ^ 3 + 7 * y ^ 2 / 2 - y / 2) := by
    funext y
    unfold linearBubble
    simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_const_mul_field,
      deriv_div_const, deriv_id'', deriv_pow_field]
    norm_num
    ring
  unfold Dirichlet
  rw [h]
  refine ⟨by norm_num [linearBubble], by norm_num [linearBubble], by unfold linearBubble; fun_prop,
    by fun_prop, fun y ↦ ?_⟩
  unfold profile cubic
  simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_const_mul_field,
    deriv_div_const, deriv_const, deriv_id'', deriv_pow_field]
  norm_num
  ring

/-- The three independent entries of the harmonic mass matrix. -/
def moments (a : ℝ) : ℝ × ℝ × ℝ :=
  ((∫ y in (0 : ℝ)..1, profile a y),
   (∫ y in (0 : ℝ)..1, profile a y * (y - 1 / 2)),
   (∫ y in (0 : ℝ)..1, profile a y * (y - 1 / 2) ^ 2))

def compliance (a : ℝ) : ℝ := ∫ y in (0 : ℝ)..1, profile a y * bubble a y

def oriented (a : ℝ) : ℝ := ∫ y in (0 : ℝ)..1, profile a y * linearBubble a y

private theorem integral_linear (a : ℝ) :
    (∫ y in (0 : ℝ)..1, a * y) = a / 2 := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

theorem moments_eq (a : ℝ) : moments a = (1, 0, 1 / 12) := by
  unfold moments profile cubic
  ring_nf
  simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_pow, integral_id, integral_linear, smul_eq_mul]
  norm_num
  constructor
  · ring
  constructor <;> ring

theorem compliance_eq (a : ℝ) : compliance a = 1 / 12 + a ^ 2 / 630 := by
  unfold compliance profile cubic bubble
  ring_nf
  simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_pow, integral_id, integral_linear]
  norm_num
  ring

theorem oriented_eq (a : ℝ) : oriented a = -a / 210 := by
  unfold oriented profile cubic linearBubble
  ring_nf
  simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_pow, integral_id, integral_linear]
  norm_num
  ring

theorem oriented_from_bubble (a : ℝ) :
    (∫ y in (0 : ℝ)..1, profile a y * (y - 1 / 2) * bubble a y) = oriented a := by
  rw [oriented_eq]
  unfold profile cubic bubble
  ring_nf
  simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_pow, integral_id, integral_linear]
  norm_num
  ring

/-- Reflected positive profiles agree in all static entries and scalar compliance. -/
theorem collision {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    (∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < profile a y ∧ 0 < profile (-a) y) ∧
      moments a = moments (-a) ∧ compliance a = compliance (-a) ∧
      oriented a = -oriented (-a) ∧ oriented a ≠ 0 := by
  refine ⟨fun y hy ↦ ?_, by rw [moments_eq, moments_eq], ?_, ?_, ?_⟩
  · have hp := (profile_bounds a hy).1
    have hm := (profile_bounds (-a) hy).1
    rw [abs_of_pos ha] at hp
    rw [abs_neg, abs_of_pos ha] at hm
    constructor <;> linarith
  · rw [compliance_eq, compliance_eq, neg_sq]
  · rw [oriented_eq, oriented_eq]
    ring
  · rw [oriented_eq]
    exact div_ne_zero (neg_ne_zero.mpr ha.ne') (by norm_num)

/-- Every interior harmonic modulus admits a common nonzero amplitude
whose two signs satisfy the specified material bounds. -/
theorem admissible_amplitude {c κ C : ℝ} (hc : 0 < c) (hκ : c < κ) (hC : κ < C) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ b : ℝ, |b| ≤ a →
      ∀ y ∈ Set.Icc (0 : ℝ) 1, c ≤ κ * profile b y ∧ κ * profile b y ≤ C := by
  have hk := hc.trans hκ
  refine ⟨min ((κ - c) / κ) ((C - κ) / κ), ?_, ?_, ?_⟩
  · exact lt_min (div_pos (sub_pos.mpr hκ) hk) (div_pos (sub_pos.mpr hC) hk)
  · exact lt_of_le_of_lt (min_le_left _ _) ((div_lt_iff₀ hk).mpr (by linarith))
  · intro b hb y hy
    obtain ⟨h₁, h₂⟩ := le_min_iff.mp hb
    have hl := (le_div_iff₀ hk).mp h₁
    have hr := (le_div_iff₀ hk).mp h₂
    obtain ⟨hl', hr'⟩ := profile_bounds b hy
    constructor
    · linarith [mul_le_mul_of_nonneg_left hl' hk.le]
    · linarith [mul_le_mul_of_nonneg_left hr' hk.le]

/-- The mixed part of the assembled real quadratic form for `W`.
The coefficient array consists of signed amplitudes. -/
def mixedForm (N : ℕ) (A v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range N, 2 * oriented (A i) * ((v i + v (i + 1)) / 2) * (v (i + 1) - v i)

theorem mixedForm_eq (N : ℕ) (A v : ℕ → ℝ) :
    mixedForm N A v = ∑ i ∈ range N, -A i / 210 * (v (i + 1) ^ 2 - v i ^ 2) := by
  apply sum_congr rfl
  intro i _
  rw [oriented_eq]
  ring

theorem mixedForm_constant {N : ℕ} (a : ℝ) {v : ℕ → ℝ} (hv : v N = v 0) :
    mixedForm N (fun _ ↦ a) v = 0 := by
  rw [mixedForm_eq, ← mul_sum, sum_range_sub (fun i ↦ v i ^ 2), hv, sub_self, mul_zero]

/-- Choose the sign by the direction of change of the squared endpoint value. -/
def modulated (a : ℝ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  if v i ^ 2 ≤ v (i + 1) ^ 2 then -a else a

theorem mixedForm_modulated (N : ℕ) (a : ℝ) (v : ℕ → ℝ) :
    mixedForm N (modulated a v) v =
      a / 210 * ∑ i ∈ range N, |v (i + 1) ^ 2 - v i ^ 2| := by
  rw [mixedForm_eq, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold modulated
  split
  · next h => rw [abs_of_nonneg (sub_nonneg.mpr h), neg_neg]
  · next h =>
      rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
      ring

/-- A periodic sign pattern with the same observed entries on each link
can give a strictly positive mixed form where the constant pattern gives zero. -/
theorem periodic_noncancellation {N : ℕ} {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    {v : ℕ → ℝ} (hv : v N = v 0) (hchange : ∃ i < N, v (i + 1) ^ 2 ≠ v i ^ 2) :
    (∀ i, moments (modulated a v i) = moments a ∧
      compliance (modulated a v i) = compliance a ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < profile (modulated a v i) y) ∧
    mixedForm N (fun _ ↦ a) v = 0 ∧ 0 < mixedForm N (modulated a v) v := by
  refine ⟨fun i ↦ ?_, mixedForm_constant a hv, ?_⟩
  · obtain ⟨hp, hm, hw, _⟩ := collision ha ha'
    unfold modulated
    split
    · exact ⟨hm.symm, hw.symm, fun y hy ↦ (hp y hy).2⟩
    · exact ⟨rfl, rfl, fun y hy ↦ (hp y hy).1⟩
  · rw [mixedForm_modulated]
    obtain ⟨i, hi, hne⟩ := hchange
    exact mul_pos (by positivity) (sum_pos' (fun j _ ↦ abs_nonneg _)
      ⟨i, mem_range.mpr hi, abs_pos.mpr (sub_ne_zero.mpr hne)⟩)

open Real

def carrier (θ : ℝ) (i : ℕ) : ℝ := cos (i * θ)

theorem carrier_change (θ : ℝ) (i : ℕ) :
    carrier θ (i + 1) ^ 2 - carrier θ i ^ 2 = -sin ((2 * i + 1) * θ) * sin θ := by
  unfold carrier
  push_cast
  have h := cos_sub_cos (2 * ((i + 1) * θ)) (2 * (i * θ))
  rw [show (2 * ((i + 1) * θ) + 2 * (i * θ)) / 2 = (2 * i + 1) * θ by ring,
    show (2 * ((i + 1) * θ) - 2 * (i * θ)) / 2 = θ by ring,
    cos_two_mul, cos_two_mul] at h
  linarith

private theorem sine_square_sum {N m : ℕ} {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < π / 2)
    (hperiod : N * θ = m * (2 * π)) :
    (∑ i ∈ range N, sin ((2 * i + 1) * θ) ^ 2) = N / 2 := by
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < 2 * θ by positivity)
    (show 2 * θ < π by linarith)
  have step (i : ℕ) :
      sin (4 * ((i + 1 : ℕ) : ℝ) * θ) - sin (4 * i * θ) =
        2 * sin (2 * θ) * (1 - 2 * sin ((2 * i + 1) * θ) ^ 2) := by
    push_cast
    rw [sin_sub_sin,
      show (4 * (i + 1) * θ - 4 * i * θ) / 2 = 2 * θ by ring,
      show (4 * (i + 1) * θ + 4 * i * θ) / 2 = 2 * ((2 * i + 1) * θ) by ring,
      cos_two_mul_eq_one_sub]
  have h := sum_range_sub (fun i : ℕ ↦ sin (4 * i * θ)) N
  have hz : sin (4 * N * θ) = 0 := by
    rw [mul_assoc, hperiod, show (4 : ℝ) * (m * (2 * π)) = ((8 * m : ℕ) : ℝ) * π by
      push_cast; ring, sin_nat_mul_pi]
  simp_rw [step] at h
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, hz] at h
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_zero, mul_zero, zero_mul,
    sin_zero, sub_zero] at h
  linarith [(mul_eq_zero.mp h).resolve_left (by positivity)]

theorem carrier_variation {N m : ℕ} {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < π / 2)
    (hperiod : N * θ = m * (2 * π)) :
    N / 2 * sin θ ≤ ∑ i ∈ range N, |carrier θ (i + 1) ^ 2 - carrier θ i ^ 2| := by
  have hs := sin_pos_of_pos_of_lt_pi hθ (by linarith)
  simp_rw [carrier_change, abs_mul, abs_neg, abs_of_pos hs]
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ hs.le
  rw [← sine_square_sum hθ hθ' hperiod]
  apply sum_le_sum
  intro i _
  rw [← sq_abs, sq]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

/-- At a nonaliased periodic carrier, the sign changes occur at twice
the carrier frequency. This estimate concerns only the real mixed form. -/
theorem mixedForm_carrier {N m : ℕ} {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hθ' : θ < π / 2)
    (hperiod : N * θ = m * (2 * π)) :
    mixedForm N (fun _ ↦ a) (carrier θ) = 0 ∧
      a * N * sin θ / 420 ≤ mixedForm N (modulated a (carrier θ)) (carrier θ) := by
  constructor
  · apply mixedForm_constant
    simp [carrier, hperiod, cos_nat_mul_two_pi]
  · rw [mixedForm_modulated, show a * N * sin θ / 420 = a / 210 * (N / 2 * sin θ) by ring]
    exact mul_le_mul_of_nonneg_left (carrier_variation hθ hθ' hperiod) (by positivity)

end

end Mhd.HallLayer.LinkOrientation
