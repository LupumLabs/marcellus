import Navier.Endpoint.ReleaseInverse.Geometry

/-! Recovery of the age and location of a single adjacent release from the terminal first harmonic
of the exact finite periodic semigroup. The known background is subtracted before observation. -/

namespace Navier.ReleaseInverse

open Navier.Semantics Navier.Semantics.HybridModel Navier.Semantics.CyclicSpectrum
open Navier.Semantics.FieldSampling
open scoped NNReal

noncomputable section
set_option autoImplicit false

def decay (n : ℕ) (c : Coefficients) : ℝ :=
  ((c.right : ℝ) + c.left) * (1 - Real.cos (angle n))

def margin (n : ℕ) (c : Coefficients) : ℝ :=
  2 * ((min c.right c.left : ℝ≥0) : ℝ) * (1 - Real.cos (angle n))

def ageConstant (n : ℕ) (c : Coefficients) (stock horizon : ℝ) : ℝ :=
  Real.exp (decay n c * horizon) / (stock * inradius n * margin n c)

/-- One directed rate remains after subtracting an equal rate from both neighbors. -/
def remainder (c : Coefficients) : Coefficients :=
  ⟨c.right - min c.right c.left, c.left - min c.right c.left, c.velocity⟩

def multiplier (n : ℕ) [NeZero n] (c : Coefficients) (age : ℝ) : ℂ :=
  Complex.exp ((age : ℂ) * symbol c (first n))

variable {n : ℕ} [NeZero n]

/-- The first moment of the actual evolved deposit component, in the original stock units. -/
def observation (c : Coefficients) (stock age : ℝ) (i : Fin n) (u : ℝ) : ℂ :=
  coefficient (first n) (evolve c age (stock • adjacent i u))

theorem observation_eq (c : Coefficients) (stock age : ℝ) (i : Fin n) (u : ℝ) :
    observation c stock age i u = (stock : ℂ) * multiplier n c age * chord i u := by
  rw [observation, coefficient_evolve, map_smul, coefficient_adjacent_field]
  simp only [Complex.real_smul, multiplier]
  ring

theorem observation_subtract_background (c : Coefficients) (stock age : ℝ) (i : Fin n) (u : ℝ)
    (background : Field n) :
    coefficient (first n) (background + evolve c age (stock • adjacent i u)) -
      coefficient (first n) background = observation c stock age i u := by
  rw [map_add, add_sub_cancel_left, observation]

theorem multiplier_add (c : Coefficients) (a b : ℝ) :
    multiplier n c (a + b) = multiplier n c a * multiplier n c b := by
  simp only [multiplier, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem multiplier_ne_zero (c : Coefficients) (age : ℝ) : multiplier n c age ≠ 0 :=
  Complex.exp_ne_zero _

theorem first_symbol_re (hn : 3 ≤ n) (c : Coefficients) :
    (symbol c (first n)).re = -decay n c := by
  rw [symbol_re, first_one_re hn, decay]
  ring

theorem norm_multiplier (hn : 3 ≤ n) (c : Coefficients) (age : ℝ) :
    ‖multiplier n c age‖ = Real.exp (-(decay n c * age)) := by
  rw [multiplier, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, first_symbol_re hn]
  congr 1
  ring

omit [NeZero n] in
theorem margin_pos (hn : 3 ≤ n) (c : Coefficients) (hr : 0 < c.right) (hl : 0 < c.left) :
    0 < margin n c := by
  have hm : (0 : ℝ) < (min c.right c.left : ℝ≥0) := by exact_mod_cast lt_min hr hl
  exact mul_pos (mul_pos (by norm_num) hm) (sub_pos.mpr (cos_angle_lt_one hn))

omit [NeZero n] in
theorem margin_le_decay (c : Coefficients) : margin n c ≤ decay n c := by
  have hr : ((min c.right c.left : ℝ≥0) : ℝ) ≤ c.right := by exact_mod_cast min_le_left c.right c.left
  have hl : ((min c.right c.left : ℝ≥0) : ℝ) ≤ c.left := by exact_mod_cast min_le_right c.right c.left
  exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (Real.cos_le_one (angle n)))

omit [NeZero n] in
theorem ageConstant_nonneg (hn : 3 ≤ n) (c : Coefficients) (hr : 0 < c.right) (hl : 0 < c.left)
    {stock : ℝ} (hs : 0 < stock) (horizon : ℝ) : 0 ≤ ageConstant n c stock horizon := by
  exact div_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg hs.le (inradius_pos hn).le)
    (margin_pos hn c hr hl).le)

theorem first_symbol_split (hn : 3 ≤ n) (c : Coefficients) :
    symbol c (first n) = -(margin n c : ℂ) + symbol (remainder c) (first n) := by
  have right : ((remainder c).right : ℝ) = c.right - ((min c.right c.left : ℝ≥0) : ℝ) :=
    NNReal.coe_sub (min_le_left _ _)
  have left : ((remainder c).left : ℝ) = c.left - ((min c.right c.left : ℝ≥0) : ℝ) :=
    NNReal.coe_sub (min_le_right _ _)
  apply Complex.ext
  · rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re, symbol_re, symbol_re, right, left,
      first_one_re hn, margin]
    ring
  · rw [Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_add,
      symbol_im, symbol_im, right, left]
    ring

theorem multiplier_split (hn : 3 ≤ n) (c : Coefficients) (age : ℝ) :
    multiplier n c age =
      (Real.exp (-(margin n c * age)) : ℂ) * multiplier n (remainder c) age := by
  have he : (age : ℂ) * symbol c (first n) =
      ((-(margin n c * age) : ℝ) : ℂ) + age * symbol (remainder c) (first n) := by
    rw [first_symbol_split hn]
    push_cast
    ring
  rw [multiplier, he, Complex.exp_add, ← Complex.ofReal_exp]
  rfl

/-- A fresh edge saturates its own supporting line. A deposit evolved by the remaining directed
flow is a probability distribution, so its first moment stays below every supporting line. -/
theorem attenuated_support_le (hn : 3 ≤ n) (c : Coefficients) {age : ℝ} (ht : 0 ≤ age)
    (i j : Fin n) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    support i (multiplier n c age * chord j v) ≤ Real.exp (-(margin n c * age)) * height n := by
  have hsum : ∑ k, evolve (remainder c) age (adjacent j v) k = 1 :=
    (flow_mass n (remainder c) ⟨age, ht⟩ (adjacent j v)).trans (adjacent_mass j v)
  have hp := support_le_of_probability hn i
    (evolve_nonnegative (remainder c) ht _ (adjacent_nonnegative j hv.1 hv.2)) hsum
  rw [coefficient_evolve, coefficient_adjacent_field] at hp
  rw [multiplier_split hn, mul_assoc]
  change support i (Real.exp (-(margin n c * age)) • _) ≤ _
  rw [map_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le

theorem chord_separation (hn : 3 ≤ n) (c : Coefficients) {age : ℝ} (ht : 0 ≤ age)
    (i j : Fin n) (u : ℝ) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    inradius n * (1 - Real.exp (-(margin n c * age))) ≤
      ‖chord i u - multiplier n c age * chord j v‖ := by
  have hlower : height n * (1 - Real.exp (-(margin n c * age))) ≤
      support i (chord i u - multiplier n c age * chord j v) := by
    rw [map_sub, support_chord hn]
    linarith [attenuated_support_le hn c ht i j hv]
  have hp : 0 < 2 * inradius n := mul_pos (by norm_num) (inradius_pos hn)
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    _ = height n * (1 - Real.exp (-(margin n c * age))) := by rw [height_eq]; ring
    _ ≤ support i (chord i u - multiplier n c age * chord j v) := hlower
    _ ≤ |support i (chord i u - multiplier n c age * chord j v)| := le_abs_self _
    _ ≤ _ := support_abs_le hn i _

/-- Comparison of the common symmetric decay at two ages with the full attenuation at the
horizon. This step avoids a second exponential factor in the final inverse constant. -/
private theorem exp_separation {κ η a b T : ℝ} (hη : 0 ≤ η) (hκη : η ≤ κ)
    (hab : a ≤ b) (hbT : b ≤ T) :
    Real.exp (-(κ * T)) * (η * (b - a)) ≤
      Real.exp (-(κ * a)) * (1 - Real.exp (-(η * (b - a)))) := by
  let x := η * (b - a)
  have hx : 0 ≤ x := mul_nonneg hη (sub_nonneg.mpr hab)
  have h1 : Real.exp (-(κ * T)) ≤ Real.exp (-(κ * a)) * Real.exp (-x) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    dsimp only [x]
    nlinarith [mul_nonneg (sub_nonneg.mpr hκη) (sub_nonneg.mpr hab),
      mul_nonneg (hη.trans hκη) (sub_nonneg.mpr hbT)]
  have h2 : x * Real.exp (-x) ≤ 1 - Real.exp (-x) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    linarith
  calc
    _ ≤ (Real.exp (-(κ * a)) * Real.exp (-x)) * x := mul_le_mul_of_nonneg_right h1 hx
    _ = Real.exp (-(κ * a)) * (x * Real.exp (-x)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le

theorem observation_gap_norm (hn : 3 ≤ n) (c : Coefficients) {stock : ℝ} (hs : 0 ≤ stock)
    (a b : ℝ) (i j : Fin n) (u v : ℝ) :
    ‖observation c stock a i u - observation c stock b j v‖ =
      (stock * Real.exp (-(decay n c * a))) *
        ‖chord i u - multiplier n c (b - a) * chord j v‖ := by
  have hb : multiplier n c b = multiplier n c a * multiplier n c (b - a) := by
    rw [← multiplier_add]
    congr 1
    ring
  have hdiff : observation c stock a i u - observation c stock b j v =
      ((stock : ℂ) * multiplier n c a) * (chord i u - multiplier n c (b - a) * chord j v) := by
    rw [observation_eq, observation_eq, hb]
    ring
  rw [hdiff, norm_mul, norm_mul, norm_multiplier hn, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hs]

private theorem age_stability_ordered (hn : 3 ≤ n) (c : Coefficients) {s T a b u v : ℝ}
    (hs : 0 < s) (hη : 0 < margin n c) (hab : a ≤ b) (hbT : b ≤ T)
    (i j : Fin n) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    b - a ≤ ageConstant n c s T * ‖observation c s a i u - observation c s b j v‖ := by
  let κ := decay n c
  let η := margin n c
  let r := inradius n
  have hr : 0 < r := inradius_pos hn
  have htime := exp_separation hη.le (margin_le_decay (n := n) c) hab hbT
  have hedge := chord_separation hn c (sub_nonneg.mpr hab) i j u hv
  have hmag : s * r * (Real.exp (-(κ * T)) * (η * (b - a))) ≤
      ‖observation c s a i u - observation c s b j v‖ := by
    calc
      _ ≤ s * r * (Real.exp (-(κ * a)) * (1 - Real.exp (-(η * (b - a))))) :=
        mul_le_mul_of_nonneg_left htime (mul_nonneg hs.le hr.le)
      _ = (s * Real.exp (-(κ * a))) * (r * (1 - Real.exp (-(η * (b - a))))) := by ring
      _ ≤ (s * Real.exp (-(κ * a))) * ‖chord i u - multiplier n c (b - a) * chord j v‖ :=
        mul_le_mul_of_nonneg_left hedge (mul_nonneg hs.le (Real.exp_pos _).le)
      _ = _ := (observation_gap_norm hn c hs.le a b i j u v).symm
  change b - a ≤ (Real.exp (κ * T) / (s * r * η)) * _
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos (mul_pos hs hr) hη)]
  calc
    _ = (Real.exp (κ * T) * Real.exp (-(κ * T))) * ((b - a) * (s * r * η)) := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (κ * T) * (s * r * (Real.exp (-(κ * T)) * (η * (b - a)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmag (Real.exp_pos _).le

/-- Quantitative inversion of the terminal first harmonic on a bounded physical time interval.
Both rates and the known deposited mass are strictly positive. -/
theorem age_stability (hn : 3 ≤ n) (c : Coefficients) (hr : 0 < c.right) (hl : 0 < c.left)
    {s T a b u v : ℝ} (hs : 0 < s) (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T)
    (i j : Fin n) (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    |a - b| ≤ ageConstant n c s T * ‖observation c s a i u - observation c s b j v‖ := by
  have hη := margin_pos hn c hr hl
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact age_stability_ordered hn c hs hη hab hb.2 i j hv
  · rw [abs_of_nonneg (sub_nonneg.mpr hba), norm_sub_rev]
    exact age_stability_ordered hn c hs hη hba ha.2 j i hu

/-- Two exact observations of the same known positive mass identify age, cyclic cell, and
half-open subcell fraction. -/
theorem observation_injective (hn : 3 ≤ n) (c : Coefficients) (hr : 0 < c.right) (hl : 0 < c.left)
    {s a b u v : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b) {i j : Fin n}
    (hu : u ∈ Set.Ico (0 : ℝ) 1) (hv : v ∈ Set.Ico (0 : ℝ) 1)
    (heq : observation c s a i u = observation c s b j v) : a = b ∧ i = j ∧ u = v := by
  have h := age_stability hn c hr hl hs ⟨ha, le_max_left a b⟩ ⟨hb, le_max_right a b⟩
    i j ⟨hu.1, hu.2.le⟩ ⟨hv.1, hv.2.le⟩
  rw [heq, sub_self, norm_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at h
  subst b
  rw [observation_eq, observation_eq] at heq
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  exact ⟨rfl, chord_injective hn hu hv (mul_left_cancel₀ (mul_ne_zero hs' (multiplier_ne_zero c a)) heq)⟩

end
end Navier.ReleaseInverse

/-- info: 'Navier.ReleaseInverse.age_stability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ReleaseInverse.age_stability

/-- info: 'Navier.ReleaseInverse.observation_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ReleaseInverse.observation_injective
