import Max.BackwardEuler.BackwardEulerWindowMoments
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Exact transformed-cutoff replay for two Euler moments -/

namespace Max.LossRelative

open Set
open scoped BigOperators

set_option autoImplicit false
noncomputable section

/-- The scalar Euler multiplier at a commensurate rate. -/
def eulerPowerMoment (γ : ℝ) (k : ℕ) : ℝ :=
  (1 + γ * (k : ℝ))⁻¹

/-- The upper secant of the transformed moment curve evaluated at the first mean. -/
def transformedChord (γ : ℝ) (k n : ℕ) (c : ℝ) : ℝ :=
  let U := eulerPowerMoment γ k
  ((1 - U) * c ^ ((n : ℝ) / k) + (U - c)) / (1 - c)

/-- The cutoff expression compared to the real power of the cutoff in the secant test. -/
def transformedCutoffR (γ : ℝ) (k n : ℕ) (c : ℝ) : ℝ :=
  let U := eulerPowerMoment γ k
  let V := eulerPowerMoment γ n
  ((1 - V) * c + V - U) / (1 - U)

/-- The test uses rational operations and natural powers on rational input. The
sign branch permits raising both bases to the first exponent. -/
def TransformedCutoffTest (γ : ℝ) (k n : ℕ) (c : ℝ) : Prop :=
  transformedCutoffR γ k n c ≤ 0 ∨
    (0 < transformedCutoffR γ k n c ∧ transformedCutoffR γ k n c ^ k ≤ c ^ n)

/-- A normalized finite law on the original bases. The cutoff `c` is given
in the transformed coordinate `x^k`. -/
structure TransformedCutoffLaw {J : Type*} [Fintype J] (γ : ℝ) (k n : ℕ) (c : ℝ)
    (node weight : J → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ weight j
  mass : ∑ j, weight j = 1
  support : ∀ j, node j ∈ Ioc 0 1 ∧ c ≤ node j ^ k
  moment_k : ∑ j, weight j * node j ^ k = eulerPowerMoment γ k
  moment_n : ∑ j, weight j * node j ^ n = eulerPowerMoment γ n

/-- The three original bases obtained from the cutoff, the first mean, and one. -/
def transformedCutoffNodes (γ : ℝ) (k : ℕ) (c : ℝ) : Fin 3 → ℝ :=
  ![c ^ ((k : ℝ)⁻¹), eulerPowerMoment γ k ^ ((k : ℝ)⁻¹), 1]

/-- Interpolation between the point mass at the first mean and the
two-point secant law. -/
def transformedCutoffWeights (γ : ℝ) (k n : ℕ) (c : ℝ) : Fin 3 → ℝ :=
  let U := eulerPowerMoment γ k
  let V := eulerPowerMoment γ n
  let minimum := U ^ ((n : ℝ) / k)
  let t := (V - minimum) / (transformedChord γ k n c - minimum)
  ![t * ((1 - U) / (1 - c)), 1 - t, t * ((U - c) / (1 - c))]

private theorem eulerPowerMoment_pos {γ : ℝ} (hγ : 0 < γ) (m : ℕ) :
    0 < eulerPowerMoment γ m := by
  unfold eulerPowerMoment
  positivity

private theorem eulerPowerMoment_lt_one {γ : ℝ} {k : ℕ} (hγ : 0 < γ) (hk : 0 < k) :
    eulerPowerMoment γ k < 1 := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (mul_pos hγ hk'))

private theorem one_lt_power_ratio {k n : ℕ} (hk : 0 < k) (hkn : k < n) :
    1 < (n : ℝ) / k :=
  (one_lt_div₀ (Nat.cast_pos.mpr hk)).2 (by exact_mod_cast hkn)

/-- Strict Bernoulli gives a gap between the power at the first mean and
the Euler target for the second moment. -/
theorem eulerPowerMoment_rpow_lt {γ : ℝ} {k n : ℕ}
    (hγ : 0 < γ) (hk : 0 < k) (hkn : k < n) :
    eulerPowerMoment γ k ^ ((n : ℝ) / k) < eulerPowerMoment γ n := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hz := mul_pos hγ hk'
  have bernoulli := one_add_mul_self_lt_rpow_one_add
    ((by norm_num : (-1 : ℝ) ≤ 0).trans hz.le) hz.ne' (one_lt_power_ratio hk hkn)
  have scale : ((n : ℝ) / k) * (γ * (k : ℝ)) = γ * (n : ℝ) := by
    calc
      _ = ((n : ℝ) / k) * k * γ := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hk'.ne', mul_comm]
  rw [scale] at bernoulli
  simp only [eulerPowerMoment, Real.inv_rpow (by positivity : 0 ≤ 1 + γ * (k : ℝ))]
  exact (inv_lt_inv₀ (by positivity) (by positivity)).2 bernoulli

private theorem chord_iff_rpow {γ c : ℝ} {k n : ℕ} (hγ : 0 < γ) (hk : 0 < k)
    (hcu : c < eulerPowerMoment γ k) :
    eulerPowerMoment γ n ≤ transformedChord γ k n c ↔
      transformedCutoffR γ k n c ≤ c ^ ((n : ℝ) / k) := by
  have one_sub_U : 0 < 1 - eulerPowerMoment γ k := sub_pos.mpr (eulerPowerMoment_lt_one hγ hk)
  have one_sub_c : 0 < 1 - c := sub_pos.mpr (hcu.trans (eulerPowerMoment_lt_one hγ hk))
  simp only [transformedChord, transformedCutoffR, le_div_iff₀ one_sub_c, div_le_iff₀ one_sub_U]
  constructor <;> intro h <;> nlinarith only [h]

/-- The upper secant inequality is equivalent to the sign and integer-power
test at the supplied transformed cutoff. -/
theorem chord_iff_transformedCutoffTest {γ c : ℝ} {k n : ℕ}
    (hγ : 0 < γ) (hk : 0 < k) (_hkn : k < n) (hc : 0 < c)
    (hcu : c < eulerPowerMoment γ k) :
    eulerPowerMoment γ n ≤ transformedChord γ k n c ↔ TransformedCutoffTest γ k n c := by
  rw [chord_iff_rpow hγ hk hcu]
  unfold TransformedCutoffTest
  have hp : 0 < c ^ ((n : ℝ) / k) := Real.rpow_pos_of_pos hc _
  by_cases hR : transformedCutoffR γ k n c ≤ 0
  · exact iff_of_true (hR.trans hp.le) (Or.inl hR)
  · have hRpos := lt_of_not_ge hR
    have hk' : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk : 0 < (k : ℝ)).ne'
    have power : (c ^ ((n : ℝ) / k)) ^ k = c ^ n := by
      rw [← Real.rpow_mul_natCast hc.le, div_mul_cancel₀ _ hk', Real.rpow_natCast]
    simp only [hR, false_or, hRpos, true_and, ← power]
    exact (pow_le_pow_iff_left₀ hRpos.le hp.le hk.ne').symm

private theorem interval_weights {c y : ℝ} (hc : c < 1) :
    let a := (1 - y) / (1 - c)
    let b := (y - c) / (1 - c)
    a + b = 1 ∧ a * c + b = y := by
  dsimp only
  have den : 1 - c ≠ 0 := (sub_pos.mpr hc).ne'
  constructor
  · rw [← add_div, show 1 - y + (y - c) = 1 - c by ring, div_self den]
  · rw [div_mul_eq_mul_div, ← add_div, div_eq_iff den]
    ring

private theorem rpow_le_secant {p c y : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ c) (hc1 : c < 1)
    (hcy : c ≤ y) (hy : y ≤ 1) :
    y ^ p ≤ ((1 - y) * c ^ p + (y - c)) / (1 - c) := by
  let a := (1 - y) / (1 - c)
  let b := (y - c) / (1 - c)
  have hden := (sub_pos.mpr hc1).le
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hy) hden
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hcy) hden
  obtain ⟨mass, mean⟩ := interval_weights (y := y) hc1
  change a * c + b = y at mean
  have convex := (convexOn_rpow hp).2 (show c ∈ Ici 0 from hc)
    (show (1 : ℝ) ∈ Ici 0 from (zero_le_one : (0 : ℝ) ≤ 1)) ha hb mass
  calc
    y ^ p ≤ a * c ^ p + b := by
      simpa only [smul_eq_mul, mul_one, Real.one_rpow, mean] using convex
    _ = _ := by simp only [a, b, div_mul_eq_mul_div, ← add_div]

private theorem pow_ratio {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (x ^ k) ^ ((n : ℝ) / k) = x ^ n := by
  have hk' : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk : 0 < (k : ℝ)).ne'
  rw [← Real.rpow_natCast_mul hx, mul_comm (k : ℝ), div_mul_cancel₀ _ hk', Real.rpow_natCast]

private theorem root_pow {x : ℝ} (hx : 0 ≤ x) (k n : ℕ) :
    (x ^ ((k : ℝ)⁻¹)) ^ n = x ^ ((n : ℝ) / k) := by
  rw [← Real.rpow_mul_natCast hx, div_eq_mul_inv, mul_comm]

variable {J : Type*} [Fintype J] {γ c : ℝ} {k n : ℕ} {node weight : J → ℝ}

/-- The support cannot start above the first mean. -/
theorem TransformedCutoffLaw.cutoff_le_mean (law : TransformedCutoffLaw γ k n c node weight) :
    c ≤ eulerPowerMoment γ k := by
  calc
    c = ∑ j, weight j * c := by rw [← Finset.sum_mul, law.mass, one_mul]
    _ ≤ ∑ j, weight j * node j ^ k := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (law.support j).2 (law.nonneg j)
    _ = _ := law.moment_k

private theorem moment_n_le_chord (law : TransformedCutoffLaw γ k n c node weight)
    (hk : 0 < k) (hkn : k < n) (hc : 0 ≤ c) (hc1 : c < 1) :
    eulerPowerMoment γ n ≤ transformedChord γ k n c := by
  have hden : 0 < 1 - c := sub_pos.mpr hc1
  have hp := (one_lt_power_ratio hk hkn).le
  let z := c ^ ((n : ℝ) / k)
  have pointwise (j : J) :
      node j ^ n * (1 - c) ≤ (1 - node j ^ k) * z + (node j ^ k - c) := by
    obtain ⟨hx, hy⟩ := law.support j
    have hy1 : node j ^ k ≤ 1 := pow_le_one₀ hx.1.le hx.2
    have step := rpow_le_secant hp hc hc1 hy hy1
    rw [pow_ratio hx.1.le hk n] at step
    exact (le_div_iff₀ hden).mp step
  rw [transformedChord, le_div_iff₀ hden]
  calc
    eulerPowerMoment γ n * (1 - c) = ∑ j, weight j * (node j ^ n * (1 - c)) := by
      simp only [← mul_assoc, ← Finset.sum_mul, law.moment_n]
    _ ≤ ∑ j, weight j * ((1 - node j ^ k) * z + (node j ^ k - c)) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pointwise j) (law.nonneg j)
    _ = _ := by
      simp only [mul_add, ← mul_assoc, mul_sub, mul_one, Finset.sum_add_distrib,
        ← Finset.sum_mul, Finset.sum_sub_distrib, law.mass, law.moment_k, one_mul, z]

/-- Equality at the first mean leaves the second moment below its target. -/
theorem TransformedCutoffLaw.cutoff_lt_mean (law : TransformedCutoffLaw γ k n c node weight)
    (hγ : 0 < γ) (hk : 0 < k) (hkn : k < n) : c < eulerPowerMoment γ k := by
  refine lt_of_le_of_ne law.cutoff_le_mean ?_
  intro eq
  have hU1 := eulerPowerMoment_lt_one hγ hk
  have c_nonneg : 0 ≤ c := eq ▸ (eulerPowerMoment_pos hγ k).le
  have estimate := moment_n_le_chord law hk hkn c_nonneg (law.cutoff_le_mean.trans_lt hU1)
  simp only [eq, transformedChord, sub_self, add_zero,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr hU1.ne.symm)] at estimate
  exact (not_le_of_gt (eulerPowerMoment_rpow_lt hγ hk hkn)) estimate

/-- Every admissible finite law passes the transformed cutoff test. -/
theorem TransformedCutoffLaw.test (law : TransformedCutoffLaw γ k n c node weight)
    (hγ : 0 < γ) (hk : 0 < k) (hkn : k < n) (hc : 0 < c)
    (hcu : c < eulerPowerMoment γ k) : TransformedCutoffTest γ k n c :=
  (chord_iff_transformedCutoffTest hγ hk hkn hc hcu).mp
    (moment_n_le_chord law hk hkn hc.le (hcu.trans (eulerPowerMoment_lt_one hγ hk)))

/-- A passing test gives the three specified bases and normalized weights. -/
theorem transformedCutoffLaw_of_test (hγ : 0 < γ) (hk : 0 < k) (hkn : k < n)
    (hc : 0 < c) (hcu : c < eulerPowerMoment γ k) (test : TransformedCutoffTest γ k n c) :
    TransformedCutoffLaw γ k n c (transformedCutoffNodes γ k c) (transformedCutoffWeights γ k n c) := by
  let U := eulerPowerMoment γ k
  let V := eulerPowerMoment γ n
  let C := transformedChord γ k n c
  let p : ℝ := (n : ℝ) / k
  let a := (1 - U) / (1 - c)
  let b := (U - c) / (1 - c)
  let t := (V - U ^ p) / (C - U ^ p)
  have U_pos : 0 < U := eulerPowerMoment_pos hγ k
  have U_lt_one : U < 1 := eulerPowerMoment_lt_one hγ hk
  have c_lt_one := hcu.trans U_lt_one
  have a_pos : 0 < a := div_pos (sub_pos.mpr U_lt_one) (sub_pos.mpr c_lt_one)
  have b_pos : 0 < b := div_pos (sub_pos.mpr hcu) (sub_pos.mpr c_lt_one)
  obtain ⟨mass, mean⟩ := interval_weights (y := U) c_lt_one
  have chord : a * c ^ p + b = C := by
    simp only [a, b, C, p, U, transformedChord, div_mul_eq_mul_div, ← add_div]
  have gap : U ^ p < V := eulerPowerMoment_rpow_lt hγ hk hkn
  have passed : V ≤ C := (chord_iff_transformedCutoffTest hγ hk hkn hc hcu).mpr test
  have denominator : 0 < C - U ^ p := sub_pos.mpr (gap.trans_le passed)
  have t_pos : 0 < t := div_pos (sub_pos.mpr gap) denominator
  have t_le_one : t ≤ 1 := (div_le_one denominator).mpr (sub_le_sub_right passed _)
  have interpolation : (1 - t) * U ^ p + t * C = V := by
    have scaled : t * (C - U ^ p) = V - U ^ p := div_mul_cancel₀ _ denominator.ne'
    linear_combination scaled
  have root_mem {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) : s ^ ((k : ℝ)⁻¹) ∈ Ioc 0 1 := by
    refine ⟨Real.rpow_pos_of_pos hs _, ?_⟩
    have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hs.le hs1 (inv_nonneg.mpr hkpos.le)
  have c_root_k := Real.rpow_inv_natCast_pow hc.le hk.ne'
  have U_root_k := Real.rpow_inv_natCast_pow U_pos.le hk.ne'
  have c_root_n := root_pow hc.le k n
  have U_root_n := root_pow U_pos.le k n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact mul_nonneg t_pos.le a_pos.le
    · exact sub_nonneg.mpr t_le_one
    · exact mul_nonneg t_pos.le b_pos.le
  · rw [Fin.sum_univ_three]
    change t * a + (1 - t) + t * b = 1
    linear_combination t * mass
  · intro j
    fin_cases j
    · exact ⟨root_mem hc c_lt_one.le, c_root_k.ge⟩
    · exact ⟨root_mem U_pos U_lt_one.le, hcu.le.trans U_root_k.ge⟩
    · refine ⟨⟨zero_lt_one, le_rfl⟩, ?_⟩
      change c ≤ (1 : ℝ) ^ k
      simpa only [one_pow] using c_lt_one.le
  · rw [Fin.sum_univ_three]
    change t * a * (c ^ ((k : ℝ)⁻¹)) ^ k + (1 - t) * (U ^ ((k : ℝ)⁻¹)) ^ k +
      t * b * (1 : ℝ) ^ k = U
    rw [c_root_k, U_root_k, one_pow, mul_one]
    linear_combination t * mean
  · rw [Fin.sum_univ_three]
    change t * a * (c ^ ((k : ℝ)⁻¹)) ^ n + (1 - t) * (U ^ ((k : ℝ)⁻¹)) ^ n +
      t * b * (1 : ℝ) ^ n = V
    rw [c_root_n, U_root_n, one_pow, mul_one]
    linear_combination t * chord + interpolation

/-- The middle atom has zero mass exactly when the second moment is
attained by the upper secant. -/
theorem transformedCutoffWeights_middle_eq_zero_iff (hγ : 0 < γ) (hk : 0 < k) (hkn : k < n)
    (hc : 0 < c) (hcu : c < eulerPowerMoment γ k) (test : TransformedCutoffTest γ k n c) :
    transformedCutoffWeights γ k n c 1 = 0 ↔ eulerPowerMoment γ n = transformedChord γ k n c := by
  let minimum := eulerPowerMoment γ k ^ ((n : ℝ) / k)
  have chord := (chord_iff_transformedCutoffTest hγ hk hkn hc hcu).mpr test
  have den : transformedChord γ k n c - minimum ≠ 0 :=
    (sub_pos.mpr ((eulerPowerMoment_rpow_lt hγ hk hkn).trans_le chord)).ne'
  change 1 - (eulerPowerMoment γ n - minimum) / (transformedChord γ k n c - minimum) = 0 ↔ _
  constructor
  · intro h
    have scaled := (div_eq_iff den).mp (sub_eq_zero.mp h).symm
    linarith only [scaled]
  · intro h
    rw [h, div_self den, sub_self]

/-- On the open interval below the first mean the integer-power test
decides existence of a finite normalized law. -/
theorem exists_transformedCutoffLaw_iff (hγ : 0 < γ) (hk : 0 < k) (hkn : k < n)
    (hc : 0 < c) (hcu : c < eulerPowerMoment γ k) :
    (∃ (J : Type) (_ : Fintype J) (node weight : J → ℝ), TransformedCutoffLaw γ k n c node weight) ↔
      TransformedCutoffTest γ k n c := by
  constructor
  · rintro ⟨J, inst, node, weight, law⟩
    exact law.test hγ hk hkn hc hcu
  · intro test
    exact ⟨Fin 3, inferInstance, _, _, transformedCutoffLaw_of_test hγ hk hkn hc hcu test⟩

/-- info: 'Max.LossRelative.chord_iff_transformedCutoffTest' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chord_iff_transformedCutoffTest

/-- info: 'Max.LossRelative.TransformedCutoffLaw.cutoff_lt_mean' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TransformedCutoffLaw.cutoff_lt_mean

/-- info: 'Max.LossRelative.TransformedCutoffLaw.test' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TransformedCutoffLaw.test

/-- info: 'Max.LossRelative.transformedCutoffLaw_of_test' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transformedCutoffLaw_of_test

/-- info: 'Max.LossRelative.exists_transformedCutoffLaw_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_transformedCutoffLaw_iff

end

end Max.LossRelative
