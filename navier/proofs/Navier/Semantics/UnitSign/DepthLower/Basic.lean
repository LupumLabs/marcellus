import Navier.Semantics.UnitSign.Language
import Navier.Semantics.UnitSign.Depth
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Coefficient tools for the depth lower bounds: linearity of `restricted`, restriction as the
Bernstein vector of the shifted polynomial, a quadratic at any formal degree, the endpoint
floor and the Bernstein weight comparison that drives the elevated bound. -/

namespace Navier.Semantics.UnitSign

open Finset Polynomial BernsteinEnclosure

set_option autoImplicit false

noncomputable section

namespace DepthLower

theorem restricted_add (N : ℕ) (p q : ℝ[X]) (low width : ℝ) (k : Fin (N + 1)) :
    restricted N (p + q) low width k =
      restricted N p low width k + restricted N q low width k := by
  simp only [restricted, controls, restrictAxis, powers, coeff_add, add_mul, sum_add_distrib]

theorem restricted_C_mul (N : ℕ) (c : ℝ) (p : ℝ[X]) (low width : ℝ) (k : Fin (N + 1)) :
    restricted N (C c * p) low width k = c * restricted N p low width k := by
  simp only [restricted, controls, restrictAxis, powers, coeff_C_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul, sum_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- A positive multiple passes exactly when the polynomial does. -/
theorem passes_C_mul_iff {N : ℕ} {c : ℝ} (hc : 0 < c) (p : ℝ[X]) (low width : ℝ) :
    Passes N (C c * p) low width ↔ Passes N p low width := by
  simp only [Passes, restricted_C_mul]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨fun k => nonneg_of_mul_nonneg_right (h0 k) hc, pos_of_mul_pos_right h1 hc.le,
      pos_of_mul_pos_right h2 hc.le⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨fun k => mul_nonneg hc.le (h0 k), mul_pos hc h1, mul_pos hc h2⟩

/-- Restriction is the Bernstein vector of the shifted polynomial `p (low + width X)`. -/
theorem restricted_eq_comp {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) (low width : ℝ) :
    restricted N p low width = bernstein N (p.comp (C low + C width * X)) := by
  set r : ℝ[X] := ∑ j : Fin (N + 1), C (restrictAxis (powers N p) low width j) * X ^ (j : ℕ)
  have hr : r = p.comp (C low + C width * X) := by
    apply Polynomial.funext
    intro x
    simp only [r, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_comp, eval_add]
    rw [restrictAxis_value, ← eval_powers hN]
  have key (j : Fin (N + 1)) :
      restrictAxis (powers N p) low width j = (p.comp (C low + C width * X)).coeff j := by
    rw [← hr]
    simp only [r, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [if_neg]
      exact fun h => hij (Fin.ext h.symm)
    · simp
  funext k
  unfold restricted bernstein
  congr 1
  funext j
  rw [key]
  rfl

/-- Nonnegative power coefficients and a nonnegative interval give nonnegative coefficients. -/
theorem restricted_nonneg_of_coeff {N : ℕ} {p : ℝ[X]} (hp : ∀ i, 0 ≤ p.coeff i)
    {low width : ℝ} (hl : 0 ≤ low) (hw : 0 ≤ width) (k : Fin (N + 1)) :
    0 ≤ restricted N p low width k := by
  unfold restricted controls restrictAxis powers
  refine sum_nonneg fun i _ => mul_nonneg (sum_nonneg fun j _ => ?_) (by positivity)
  have := hp j
  positivity

/-- With nonnegative data every coefficient is at least the value at the left end. -/
theorem restricted_ge_first {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N)
    (hp : ∀ i, 0 ≤ p.coeff i) {low width : ℝ} (hl : 0 ≤ low) (hw : 0 ≤ width)
    (k : Fin (N + 1)) : p.eval low ≤ restricted N p low width k := by
  have hterm (i : Fin (N + 1)) : 0 ≤ restrictAxis (powers N p) low width i *
      ((k.val.choose i.val : ℝ) / N.choose i.val) := by
    unfold restrictAxis powers
    refine mul_nonneg (sum_nonneg fun j _ => ?_) (by positivity)
    have := hp j
    positivity
  unfold restricted controls
  rw [Fin.sum_univ_succ]
  have hrest : 0 ≤ ∑ i : Fin N, restrictAxis (powers N p) low width i.succ *
      ((k.val.choose i.succ.val : ℝ) / N.choose i.succ.val) :=
    sum_nonneg fun i _ => hterm i.succ
  have h0 : restrictAxis (powers N p) low width 0 *
      ((k.val.choose (0 : Fin (N + 1)).val : ℝ) / N.choose (0 : Fin (N + 1)).val) =
        p.eval low := by
    rw [restrictAxis_zero hN]
    simp
  linarith

theorem coeff_X_pow_nonneg (m i : ℕ) : 0 ≤ (X ^ m : ℝ[X]).coeff i := by
  rw [coeff_X_pow]
  split_ifs <;> norm_num

/-- The square of an affine map at formal degree `N ≥ 2`: with `α = A low - 1` and
`β = A width`, coefficient `k` is `α^2 + 2 α β k / N + β^2 k (k - 1) / (N (N - 1))`. -/
theorem restricted_square {N : ℕ} (hN : 2 ≤ N) (A low width : ℝ) (k : Fin (N + 1)) :
    restricted N ((C A * X - 1) ^ 2) low width k =
      (A * low - 1) ^ 2 + 2 * (A * low - 1) * (A * width) * k / N +
        (A * width) ^ 2 * (k * (k - 1)) / (N * (N - 1)) := by
  have hdeg : ((C A * X - 1) ^ 2 : ℝ[X]).natDegree ≤ N := by
    have : ((C A * X - 1) ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree
    omega
  have hcomp : ((C A * X - 1) ^ 2 : ℝ[X]).comp (C low + C width * X) =
      C ((A * width) ^ 2) * X ^ 2 + C (2 * (A * low - 1) * (A * width)) * X +
        C ((A * low - 1) ^ 2) := by
    simp only [pow_two, mul_comp, sub_comp, C_comp, X_comp, one_comp, map_mul, map_sub,
      map_one, map_ofNat]
    ring
  have hq : (C ((A * width) ^ 2) * X ^ 2 + C (2 * (A * low - 1) * (A * width)) * X +
      C ((A * low - 1) ^ 2) : ℝ[X]).natDegree ≤ 2 := by compute_degree
  rw [restricted_eq_comp hdeg, hcomp, bernstein_quadratic hN hq, quadratic_coeff_zero,
    quadratic_coeff_one, quadratic_coeff_two]

/-- Degree elevation of a square with no sign change: `α (α + β) ≥ 0` gives nonnegative
coefficients at every formal degree `N ≥ 2`. -/
theorem square_coeff_nonneg {N : ℕ} (hN : 2 ≤ N) {α β : ℝ} (h : 0 ≤ α * (α + β))
    (k : Fin (N + 1)) :
    0 ≤ α ^ 2 + 2 * α * β * k / N + β ^ 2 * (k * (k - 1)) / (N * (N - 1)) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hk : (k : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hden : (0 : ℝ) < N * (N - 1) := by nlinarith
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have e : α ^ 2 + 2 * α * β * k / N + β ^ 2 * (k * (k - 1)) / (N * (N - 1)) =
      (α ^ 2 * ((N - k) * (N - k - 1)) + 2 * (α * (α + β)) * (k * (N - k)) +
        (α + β) ^ 2 * (k * (k - 1))) / (N * (N - 1)) := by
    field_simp
    ring
  rw [e]
  apply div_nonneg _ hden.le
  have h1 : 0 ≤ ((N : ℝ) - k) * (N - k - 1) := by
    rcases Nat.lt_or_ge (k : ℕ) N with hlt | hge
    · have : (k : ℝ) + 1 ≤ N := by exact_mod_cast hlt
      nlinarith
    · have : (k : ℝ) = N := by exact_mod_cast le_antisymm (Nat.le_of_lt_succ k.isLt) hge
      rw [this]
      norm_num
  have h2 : 0 ≤ (k : ℝ) * (k - 1) := by
    rcases Nat.eq_zero_or_pos (k : ℕ) with h0 | hpos
    · simp [h0]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hpos
      nlinarith
  have h3 : 0 ≤ (k : ℝ) * (N - k) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have := sq_nonneg α
  have := sq_nonneg (α + β)
  have := mul_nonneg (sq_nonneg α) h1
  have := mul_nonneg (sq_nonneg (α + β)) h2
  have := mul_nonneg h h3
  linarith

/-- The same coefficients lose at most `β^2 / (4 (N - 1))` below zero. -/
theorem square_coeff_floor {N : ℕ} (hN : 2 ≤ N) (α β : ℝ) (k : Fin (N + 1)) :
    -(β ^ 2 / (4 * (N - 1))) ≤
      α ^ 2 + 2 * α * β * k / N + β ^ 2 * (k * (k - 1)) / (N * (N - 1)) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (0 : ℝ) < N - 1 := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have e : α ^ 2 + 2 * α * β * k / N + β ^ 2 * (k * (k - 1)) / (N * (N - 1)) +
      β ^ 2 / (4 * (N - 1)) =
        (4 * (N - 1) * (N * α + β * k) ^ 2 + β ^ 2 * (N - 2 * k) ^ 2) /
          (4 * N ^ 2 * (N - 1)) := by
    field_simp
    ring
  have : 0 ≤ (4 * (N - 1) * (N * α + β * k) ^ 2 + β ^ 2 * (N - 2 * k) ^ 2) /
      (4 * N ^ 2 * (N - 1)) := by positivity
  linarith

/-- Endpoint floor: nonnegative coefficients bound the value at relative position
`t ∈ [0, 1]` below by the two endpoint contributions. -/
theorem endpoint_floor {N : ℕ} (hN0 : 0 < N) {p : ℝ[X]} (hN : p.natDegree ≤ N)
    {low width : ℝ} (h : ∀ k, 0 ≤ restricted N p low width k) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    p.eval low * (1 - t) ^ N + p.eval (low + width) * t ^ N ≤ p.eval (low + width * t) := by
  rw [restricted_value hN, ← restricted_first hN low width, ← restricted_last hN low width]
  have hterm (k : Fin (N + 1)) : 0 ≤ restricted N p low width k * weight N k t :=
    mul_nonneg (h k) (weight_nonneg N k ht)
  have hne : (0 : Fin (N + 1)) ≠ Fin.last N := by
    intro he
    have := congrArg Fin.val he
    simp only [Fin.val_zero, Fin.val_last] at this
    omega
  calc
    _ = ∑ k ∈ {0, Fin.last N}, restricted N p low width k * weight N k t := by
      rw [Finset.sum_pair hne, Fin.val_zero, Fin.val_last, weight_zero, weight_last]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => hterm k

/-- The endpoint floor in the leaf-test form. `N = 0` is excluded: the two endpoint terms are
then the same basis term counted twice. -/
theorem passes_floor {N : ℕ} (hN0 : 0 < N) {p : ℝ[X]} (hN : p.natDegree ≤ N) {low width : ℝ}
    (h : Passes N p low width) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    p.eval low * (1 - t) ^ N + p.eval (low + width) * t ^ N ≤ p.eval (low + width * t) :=
  endpoint_floor hN0 hN h.1 ht

/-- Bernstein weights move by at most `c ^ R` when both `s / t` and `(1 - s) / (1 - t)` are
at most `c`. -/
theorem weight_le_of_ratio {R k : ℕ} (hk : k ≤ R) {s t c : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h1 : s ≤ c * t) (h2 : 1 - s ≤ c * (1 - t)) :
    weight R k s ≤ c ^ R * weight R k t := by
  rw [weight_formula, weight_formula]
  have hp1 : s ^ k ≤ (c * t) ^ k := pow_le_pow_left₀ hs0 h1 k
  have hp2 : (1 - s) ^ (R - k) ≤ (c * (1 - t)) ^ (R - k) :=
    pow_le_pow_left₀ (sub_nonneg.mpr hs1) h2 _
  have hc : (0 : ℝ) ≤ R.choose k := Nat.cast_nonneg _
  have e : c ^ R * (R.choose k * t ^ k * (1 - t) ^ (R - k)) =
      R.choose k * (c * t) ^ k * (c * (1 - t)) ^ (R - k) := by
    have hR : c ^ R = c ^ k * c ^ (R - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
    rw [mul_pow, mul_pow, hR]
    ring
  rw [e]
  have hct : 0 ≤ (c * t) ^ k := pow_nonneg (hs0.trans h1) k
  have hs' : 0 ≤ (1 - s) ^ (R - k) := pow_nonneg (sub_nonneg.mpr hs1) _
  calc
    (R.choose k : ℝ) * s ^ k * (1 - s) ^ (R - k) ≤
        R.choose k * (c * t) ^ k * (1 - s) ^ (R - k) := by gcongr
    _ ≤ _ := by gcongr

/-- Moving the argument within `[0, 1]` by ratios at most `c` multiplies a polynomial with
nonnegative coefficients by at most `c ^ N`. -/
theorem value_le_of_ratio {N : ℕ} {p : ℝ[X]} (hN : p.natDegree ≤ N) {low width : ℝ}
    (h : ∀ k, 0 ≤ restricted N p low width k) {s t c : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h1 : s ≤ c * t) (h2 : 1 - s ≤ c * (1 - t)) :
    p.eval (low + width * s) ≤ c ^ N * p.eval (low + width * t) := by
  rw [restricted_value hN, restricted_value hN, mul_sum]
  refine sum_le_sum fun k _ => ?_
  have := weight_le_of_ratio (R := N) (Nat.le_of_lt_succ k.isLt) hs0 hs1 h1 h2
  calc
    restricted N p low width k * weight N k s ≤
        restricted N p low width k * (c ^ N * weight N k t) :=
      mul_le_mul_of_nonneg_left this (h k)
    _ = _ := by ring

/-- `(1 + 1/R)^R < 3`, through `1 + x ≤ exp x` and `exp 1 < 3`. -/
theorem one_add_inv_pow_lt_three (R : ℕ) : (1 + 1 / (R : ℝ)) ^ R < 3 := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · norm_num
  have hR' : (R : ℝ) ≠ 0 := by positivity
  have h := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1 / (R : ℝ))) R
  rw [← Real.exp_nat_mul, mul_one_div_cancel hR', add_comm] at h
  have := Real.exp_one_lt_d9
  linarith

/-- `2 (1/2)^N ≤ t^N + (1 - t)^N` on `[0, 1]`, by convexity of `x ↦ x^N`. -/
theorem half_pow_le (N : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    2 * (1 / 2) ^ N ≤ (1 - t) ^ N + t ^ N := by
  have h := (convexOn_pow N).2 (Set.mem_Ici.mpr ht.1) (Set.mem_Ici.mpr (sub_nonneg.mpr ht.2))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have e : 1 / 2 * t + 1 / 2 * (1 - t) = 1 / 2 := by ring
  rw [e] at h
  linarith

end DepthLower

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.DepthLower.endpoint_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.DepthLower.endpoint_floor

/-- info: 'Navier.Semantics.UnitSign.DepthLower.restricted_eq_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.DepthLower.restricted_eq_comp

/-- info: 'Navier.Semantics.UnitSign.DepthLower.value_le_of_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.DepthLower.value_le_of_ratio
