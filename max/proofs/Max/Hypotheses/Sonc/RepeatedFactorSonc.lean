import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repeated-Factor Univariate SONC/SAGE: Degree-5 Certificate vs Degree-4 Log-Convex Impossibility

Mechanizes the sharp degree-5 vs degree-4 separation on `[0, 1]` for the KNT21
quartic `f(x) = (x - 1/2)^4 + 1/1000` (where minimal scalar Handelman degree is
`21` in `HandelmanSharpness.lean`), completely over any linearly ordered field:

1. `weighted_quadratic_nonneg_unit_interval`: soundness of `verify_repeated_sonc_univar`
   over every linearly ordered field `K`.
2. `sonc_circuit_weighted_quadratic_collapse`: exact algebraic identity
   `(k - j) + j t^k - k t^j = (t - 1)^2 * ∑_{l < k - 1} γ_l t^l` with strictly
   positive integer coefficients `γ_l` for the normalized sharp AM-GM equality
   case (plus `sonc_circuit_with_slack_decomp` adding nonnegative slack `δ ≥ 0`).
3. `knt_quartic_repeated_sonc_deg5`: exact degree-5 certificate
   `6096000 ((x - 1/2)^4 + 1/1000) = (1 - x)^3 ((1524 x - 619)^2 + 3935) + x^3 ((1524 x - 905)^2 + 3935)`.
4. `log_convex_functional_nonneg_on_weighted_quad` and
   `knt_quartic_no_deg4_repeated_sonc`: dual log-convex moment separator
   `y = ![9, 5, 3, 5, 9]` (minors `2, 16, 2`) pairing to `-348 < 0` on
   `2000 * F_{4, 1/1000}`, proving degree `5` is exact minimum (`N_rep = 5`).
-/

namespace Max.Hypotheses.Sonc.RepeatedFactorSonc

open scoped BigOperators

set_option autoImplicit false

/-! ## Section 1: Weighted-Quadratic Soundness and Circuit Collapse Identity (B8) -/

/-- **Weighted-Quadratic Soundness on `[0, 1]` (`verify_repeated_sonc_univar`):**
Over any linearly ordered field `K`, if `0 ≤ x ≤ 1`, `0 ≤ q0`, `0 ≤ q2`, and
`q1^2 ≤ 4 * q0 * q2`, then `0 ≤ x^a * (1 - x)^b * (q0 + q1 * x + q2 * x^2)`. -/
theorem weighted_quadratic_nonneg_unit_interval
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x q0 q1 q2 : K} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hq0 : 0 ≤ q0) (hq2 : 0 ≤ q2) (hdisc : q1 ^ 2 ≤ 4 * q0 * q2) (a b : ℕ) :
    0 ≤ x ^ a * (1 - x) ^ b * (q0 + q1 * x + q2 * x ^ 2) := by
  have hq : 0 ≤ q0 + q1 * x + q2 * x ^ 2 := by
    by_cases hq2_zero : q2 = 0
    · subst hq2_zero
      have hq1_zero : q1 = 0 := by nlinarith [sq_nonneg q1]
      subst hq1_zero
      linarith
    · have hq2_pos : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm hq2_zero)
      have hcomp : 4 * q2 * (q0 + q1 * x + q2 * x ^ 2) =
          (2 * q2 * x + q1) ^ 2 + (4 * q0 * q2 - q1 ^ 2) := by ring
      have hnn : 0 ≤ 4 * q2 * (q0 + q1 * x + q2 * x ^ 2) := by
        rw [hcomp]
        linarith [sq_nonneg (2 * q2 * x + q1)]
      exact nonneg_of_mul_nonneg_right hnn (by linarith)
  have hw : 0 ≤ x ^ a * (1 - x) ^ b := mul_nonneg (pow_nonneg hx0 a) (pow_nonneg (by linarith) b)
  exact mul_nonneg hw hq

/-- Positive integer coefficients `γ_l` in the exact circuit-to-weighted-quadratic
collapse `(k - j) + j t^k - k t^j = (t - 1)^2 * ∑_{l < k - 1} γ_l t^l`. -/
def circuitQuadCoeff (j k l : ℕ) : ℕ :=
  if l < j then (k - j) * (l + 1) else j * (k - 1 - l)

/-- Every coefficient `circuitQuadCoeff j k l` is strictly positive for `0 < j < k`
and `l < k - 1`. -/
lemma circuitQuadCoeff_pos {j k l : ℕ} (hj : 0 < j) (hjk : j < k) (hl : l < k - 1) :
    0 < circuitQuadCoeff j k l := by
  unfold circuitQuadCoeff
  split_ifs with h
  · exact Nat.mul_pos (by omega) (by omega)
  · exact Nat.mul_pos hj (by omega)

/-- **Exact Normalized Circuit-to-Weighted-Quadratic Collapse Identity:**
Over ANY commutative ring `R`, for all integers `0 < j < k`, the normalized
sharp AM-GM equality circuit satisfies:
`(k - j) + j * t^k - k * t^j = (t - 1)^2 * ∑_{l < k - 1} (circuitQuadCoeff j k l : R) * t^l`.
General univariate SONC/AGE circuits with positive slack (such as `t^2 - t + 1`,
which does not vanish at `t = 1`) decompose after scaling as this normalized
weighted-square sum plus a nonnegative slack monomial term (see
`sonc_circuit_with_slack_decomp`). -/
theorem sonc_circuit_weighted_quadratic_collapse {R : Type*} [CommRing R]
    {j k : ℕ} (hj : 0 < j) (hjk : j < k) (t : R) :
    ((k - j : ℕ) : R) + (j : R) * t ^ k - (k : R) * t ^ j =
      (t - 1) ^ 2 * ∑ l ∈ Finset.range (k - 1), (circuitQuadCoeff j k l : R) * t ^ l := by
  -- Step 1: multiply `∑_{l < k - 1} γ_l t^l` by `(t - 1)` to telescope to `P(t)`.
  let P : ℕ → R := fun r => if r < j then -((k - j : ℕ) : R) else (j : R)
  have hstep1 :
      (t - 1) * ∑ l ∈ Finset.range (k - 1), (circuitQuadCoeff j k l : R) * t ^ l =
        ∑ r ∈ Finset.range k, P r * t ^ r := by
    have hsplit :
        (t - 1) * ∑ l ∈ Finset.range (k - 1), (circuitQuadCoeff j k l : R) * t ^ l =
          (∑ l ∈ Finset.range (k - 1), (circuitQuadCoeff j k l : R) * t ^ (l + 1)) -
          (∑ l ∈ Finset.range (k - 1), (circuitQuadCoeff j k l : R) * t ^ l) := by
      rw [sub_mul, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hsplit]
    -- Rewrite both sums over `Finset.range k` using shifted boundary values `γ_{-1} = 0`, `γ_{k-1} = 0`.
    let g : ℕ → R := fun l => if l < k - 1 then (circuitQuadCoeff j k l : R) else 0
    have hs_hi :
        ∑ l ∈ Finset.range (k - 1), (circuitQuadCoeff j k l : R) * t ^ (l + 1) =
          ∑ r ∈ Finset.range k, (if r = 0 then 0 else g (r - 1)) * t ^ r := by
      have hk : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hk, Finset.sum_range_succ']
      simp only [↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlt : l < k - 1 := Finset.mem_range.mp hl
      simp [g, hlt]
    have hs_lo :
        ∑ l ∈ Finset.range (k - 1), (circuitQuadCoeff j k l : R) * t ^ l =
          ∑ r ∈ Finset.range k, g r * t ^ r := by
      have hk : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hk, Finset.sum_range_succ]
      have hlast : g (k - 1) = 0 := by simp [g]
      rw [hlast, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlt : l < k - 1 := Finset.mem_range.mp hl
      simp [g, hlt]
    rw [hs_hi, hs_lo, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrk : r < k := Finset.mem_range.mp hr
    rw [← sub_mul]
    congr 1
    by_cases hr0 : r = 0
    · subst hr0
      have h0lt : 0 < k - 1 := by omega
      simp [g, P, hj, h0lt, circuitQuadCoeff]
    · have hrm1_lt : r - 1 < k - 1 := by omega
      simp only [hr0, ↓reduceIte, g, hrm1_lt]
      by_cases hr_last : r < k - 1
      · simp only [hr_last, ↓reduceIte, P, circuitQuadCoeff]
        by_cases hrj : r < j
        · have hrm1j : r - 1 < j := by omega
          simp only [hrj, hrm1j, ↓reduceIte]
          have h1 : r - 1 + 1 = r := by omega
          rw [h1]
          push_cast
          ring
        · by_cases hrm1j : r - 1 < j
          · have hreq : r = j := by omega
            subst r
            simp only [hrj, hrm1j, ↓reduceIte]
            have h1 : j - 1 + 1 = j := by omega
            rw [h1]
            have hsub1 : ((k - j : ℕ) : R) = (k : R) - (j : R) := Nat.cast_sub (le_of_lt hjk)
            have hsub2 : ((k - 1 - j : ℕ) : R) = (k : R) - 1 - (j : R) := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
            push_cast
            rw [hsub1, hsub2]
            ring
          · simp only [hrj, hrm1j, ↓reduceIte]
            have hsub1 : ((k - 1 - (r - 1) : ℕ) : R) = ((k - 1 - r : ℕ) : R) + 1 := by
              have : k - 1 - (r - 1) = (k - 1 - r) + 1 := by omega
              rw [this, Nat.cast_add, Nat.cast_one]
            push_cast
            rw [hsub1]
            ring
      · have hreq : r = k - 1 := by omega
        subst hreq
        have hnotlt : ¬ (k - 1 < j) := by omega
        simp only [lt_irrefl, ↓reduceIte, sub_zero, P, hnotlt, circuitQuadCoeff]
        by_cases hrm1j : k - 1 - 1 < j
        · have hjeq : j = k - 1 := by omega
          subst hjeq
          have hkj : k - (k - 1) = 1 := by omega
          have h1 : k - 1 - 1 + 1 = k - 1 := by omega
          simp [hrm1j, hkj, h1]
        · have h1 : k - 1 - (k - 1 - 1) = 1 := by omega
          simp [hrm1j, h1]
  -- Step 2: multiply `∑_{r < k} P r * t^r` by `(t - 1)` using geometric sums.
  have hstep2 :
      (t - 1) * ∑ r ∈ Finset.range k, P r * t ^ r =
        ((k - j : ℕ) : R) + (j : R) * t ^ k - (k : R) * t ^ j := by
    have hsplit_P :
        ∑ r ∈ Finset.range k, P r * t ^ r =
          (j : R) * (∑ r ∈ Finset.range k, t ^ r) -
          (k : R) * (∑ r ∈ Finset.range j, t ^ r) := by
      have hkj_cast : ((k - j : ℕ) : R) = (k : R) - (j : R) := Nat.cast_sub (le_of_lt hjk)
      have hpart :
          ∑ r ∈ Finset.range k, P r * t ^ r =
            (∑ r ∈ Finset.range j, P r * t ^ r) +
            (∑ r ∈ Finset.Ico j k, P r * t ^ r) := by
        rw [← Finset.sum_range_add_sum_Ico _ (le_of_lt hjk)]
      have hpart_t :
          ∑ r ∈ Finset.range k, t ^ r =
            (∑ r ∈ Finset.range j, t ^ r) + (∑ r ∈ Finset.Ico j k, t ^ r) := by
        rw [← Finset.sum_range_add_sum_Ico _ (le_of_lt hjk)]
      have hlo :
          ∑ r ∈ Finset.range j, P r * t ^ r = -((k - j : ℕ) : R) * ∑ r ∈ Finset.range j, t ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        simp [P, Finset.mem_range.mp hr]
      have hhi :
          ∑ r ∈ Finset.Ico j k, P r * t ^ r = (j : R) * ∑ r ∈ Finset.Ico j k, t ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hge : ¬ (r < j) := not_lt_of_ge (Finset.mem_Ico.mp hr).1
        simp [P, hge]
      rw [hpart, hpart_t, hlo, hhi, hkj_cast]
      ring
    have hgeom : ∀ n : ℕ, (t - 1) * ∑ r ∈ Finset.range n, t ^ r = t ^ n - 1 := fun n => by
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, mul_add, ihn]
        ring
    rw [hsplit_P, mul_sub]
    have h1 : (t - 1) * ((j : R) * ∑ r ∈ Finset.range k, t ^ r) = (j : R) * (t ^ k - 1) := by
      calc (t - 1) * ((j : R) * ∑ r ∈ Finset.range k, t ^ r)
          = (j : R) * ((t - 1) * ∑ r ∈ Finset.range k, t ^ r) := by ring
        _ = (j : R) * (t ^ k - 1) := by rw [hgeom k]
    have h2 : (t - 1) * ((k : R) * ∑ r ∈ Finset.range j, t ^ r) = (k : R) * (t ^ j - 1) := by
      calc (t - 1) * ((k : R) * ∑ r ∈ Finset.range j, t ^ r)
          = (k : R) * ((t - 1) * ∑ r ∈ Finset.range j, t ^ r) := by ring
        _ = (k : R) * (t ^ j - 1) := by rw [hgeom j]
    rw [h1, h2, Nat.cast_sub (le_of_lt hjk)]
    ring
  calc ((k - j : ℕ) : R) + (j : R) * t ^ k - (k : R) * t ^ j
      = (t - 1) * ∑ r ∈ Finset.range k, P r * t ^ r := hstep2.symm
    _ = (t - 1) * ((t - 1) * ∑ l ∈ Finset.range (k - 1), (circuitQuadCoeff j k l : R) * t ^ l) := by
          rw [hstep1]
    _ = (t - 1) ^ 2 * ∑ l ∈ Finset.range (k - 1), (circuitQuadCoeff j k l : R) * t ^ l := by ring

/-- **General Scaled Univariate SONC Circuit with Nonnegative Slack:**
For `c_0, c_k, B ≥ 0` and `t ≥ 0` satisfying `B = k * d` with `c_0 ≥ (k - j) * d`
and `c_k ≥ j * d` (general nonnegative slack beyond the sharp equality case, e.g.,
`t^2 - t + 1`), `c_0 + c_k * t^k - B * t^j` decomposes into `d` times the
weighted-square sum `(t - 1)^2 * ∑ γ_l t^l` plus nonnegative monomial slack
`(c_0 - (k - j) * d) + (c_k - j * d) * t^k`. -/
theorem sonc_circuit_with_slack_decomp
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {j k : ℕ} (hj : 0 < j) (hjk : j < k)
    {c0 ck d t : K} (hd : 0 ≤ d) (hc0 : ((k - j : ℕ) : K) * d ≤ c0)
    (hck : (j : K) * d ≤ ck) (ht : 0 ≤ t) :
    c0 + ck * t ^ k - (k : K) * d * t ^ j =
      d * ((t - 1) ^ 2 * ∑ l ∈ Finset.range (k - 1), (circuitQuadCoeff j k l : K) * t ^ l) +
      (c0 - ((k - j : ℕ) : K) * d) + (ck - (j : K) * d) * t ^ k ∧
    0 ≤ c0 + ck * t ^ k - (k : K) * d * t ^ j := by
  have hid := sonc_circuit_weighted_quadratic_collapse (R := K) hj hjk t
  have heq : c0 + ck * t ^ k - (k : K) * d * t ^ j =
      d * ((t - 1) ^ 2 * ∑ l ∈ Finset.range (k - 1), (circuitQuadCoeff j k l : K) * t ^ l) +
      (c0 - ((k - j : ℕ) : K) * d) + (ck - (j : K) * d) * t ^ k := by
    rw [← hid]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hsum_nn : 0 ≤ ∑ l ∈ Finset.range (k - 1), (circuitQuadCoeff j k l : K) * t ^ l :=
    Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht l)
  have hterm1 : 0 ≤ d * ((t - 1) ^ 2 * ∑ l ∈ Finset.range (k - 1), (circuitQuadCoeff j k l : K) * t ^ l) :=
    mul_nonneg hd (mul_nonneg (sq_nonneg _) hsum_nn)
  have hterm2 : 0 ≤ c0 - ((k - j : ℕ) : K) * d := sub_nonneg.mpr hc0
  have hterm3 : 0 ≤ (ck - (j : K) * d) * t ^ k := mul_nonneg (sub_nonneg.mpr hck) (pow_nonneg ht k)
  linarith

/-! ## Section 2: Degree-5 Repeated-Factor SONC/SAGE Certificate for KNT21 Quartic (B11a) -/

/-- **Exact Degree-5 Repeated-Factor SONC/SAGE Identity:**
Certifies `(x - 1/2)^4 + 1/1000 > 0` on `[0, 1]` at degree `5` (compared to minimal
scalar Handelman degree `21` in `HandelmanSharpness.lean`) over EVERY field of
characteristic zero. -/
theorem knt_quartic_repeated_sonc_deg5 {K : Type*} [Field K] [CharZero K] (x : K) :
    6096000 * ((x - 1 / 2) ^ 4 + 1 / 1000) =
      (1 - x) ^ 3 * ((1524 * x - 619) ^ 2 + 3935) +
      x ^ 3 * ((1524 * x - 905) ^ 2 + 3935) := by
  ring

/-- Immediate strict positivity on `[0, 1]` over any linearly ordered field from
the degree-5 repeated-factor SONC/SAGE identity `(B11a)`. -/
theorem knt_quartic_pos_from_deg5_sonc
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x : K} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < (x - 1 / 2) ^ 4 + 1 / 1000 := by
  have hid := knt_quartic_repeated_sonc_deg5 x
  have h1 : 0 ≤ (1 - x) ^ 3 * ((1524 * x - 619) ^ 2 + 3935) :=
    mul_nonneg (pow_nonneg (by linarith) 3) (by positivity)
  have h2 : 0 ≤ x ^ 3 * ((1524 * x - 905) ^ 2 + 3935) :=
    mul_nonneg (pow_nonneg hx0 3) (by positivity)
  have hsum_pos :
      0 < (1 - x) ^ 3 * ((1524 * x - 619) ^ 2 + 3935) +
          x ^ 3 * ((1524 * x - 905) ^ 2 + 3935) := by
    by_cases hx_half : x ≤ 1 / 2
    · have h1m : (1 / 2 : K) ≤ 1 - x := by linarith
      have h1_pos : 0 < (1 - x) ^ 3 * ((1524 * x - 619) ^ 2 + 3935) :=
        mul_pos (pow_pos (by linarith) 3) (by positivity)
      linarith
    · have hx_pos : (1 / 2 : K) < x := lt_of_not_ge hx_half
      have h2_pos : 0 < x ^ 3 * ((1524 * x - 905) ^ 2 + 3935) :=
        mul_pos (pow_pos (by linarith) 3) (by positivity)
      linarith
  linarith

/-! ## Section 3: Exact Degree-4 Log-Convex Impossibility via `y = (9, 5, 3, 5, 9)` (H2b) -/

/-- Pairing of a homogeneous degree-`N` coefficient vector `c : Fin (N + 1) → K`
(representing `∑_k c_k X^k Y^(N - k)` with `X = x, Y = 1 - x`) against a moment
vector `y : Fin (N + 1) → K`. -/
def homogPairing {K : Type*} [CommRing K] {N : ℕ} (c y : Fin (N + 1) → K) : K :=
  ∑ k : Fin (N + 1), c k * y k

/-- **Log-Convex Dual Functional Nonnegativity on Weighted Quadratics:**
If `y : Fin (N + 1) → K` satisfies `0 ≤ y k` and `y k ^ 2 ≤ y (k - 1) * y (k + 1)`
for every interior index `1 ≤ k < N`, then the pairing of any weighted quadratic
summand `X^a Y^(N - 2 - a) (A X^2 + 2 B X Y + C Y^2)` (`A ≥ 0, C ≥ 0, B^2 ≤ A C`)
with `y` is nonnegative (`A y_{a+2} + 2 B y_{a+1} + C y_a ≥ 0`). -/
theorem log_convex_functional_nonneg_on_weighted_quad
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {N : ℕ} (y : Fin (N + 1) → K)
    (hy_nn : ∀ k : Fin (N + 1), 0 ≤ y k)
    (hy_lc : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hk2 : k + 1 ≤ N) →
      y ⟨k, by omega⟩ ^ 2 ≤ y ⟨k - 1, by omega⟩ * y ⟨k + 1, by omega⟩)
    {a : ℕ} (ha : a + 2 ≤ N)
    {A B C : K} (hA : 0 ≤ A) (hC : 0 ≤ C) (hdisc : B ^ 2 ≤ A * C) :
    0 ≤ A * y ⟨a + 2, by omega⟩ + 2 * B * y ⟨a + 1, by omega⟩ + C * y ⟨a, by omega⟩ := by
  have hlc := hy_lc (a + 1) (by omega) ha
  have hidx : (⟨a + 1 - 1, by omega⟩ : Fin (N + 1)) = ⟨a, by omega⟩ := Fin.ext (by simp)
  rw [hidx] at hlc
  set y0 := y ⟨a, by omega⟩
  set y1 := y ⟨a + 1, by omega⟩
  set y2 := y ⟨a + 2, by omega⟩
  have hy0 : 0 ≤ y0 := hy_nn _
  have hy2 : 0 ≤ y2 := hy_nn _
  have hprod : (B * y1) ^ 2 ≤ (A * y2) * (C * y0) := by
    calc (B * y1) ^ 2 = B ^ 2 * y1 ^ 2 := by ring
      _ ≤ (A * C) * (y0 * y2) := mul_le_mul hdisc hlc (sq_nonneg y1) (mul_nonneg hA hC)
      _ = (A * y2) * (C * y0) := by ring
  have hsum_nn : 0 ≤ A * y2 + C * y0 := add_nonneg (mul_nonneg hA hy2) (mul_nonneg hC hy0)
  have hsq : (2 * B * y1) ^ 2 ≤ (A * y2 + C * y0) ^ 2 := by
    nlinarith [sq_nonneg (A * y2 - C * y0)]
  nlinarith

/-- A single degree-`N` homogeneous weighted-quadratic summand
`X^a * Y^(N - 2 - a) * (A * X^2 + 2 * B * X * Y + C * Y^2)` with `A ≥ 0`,
`C ≥ 0`, and `B^2 ≤ A * C`. -/
structure HomogWeightedQuadTerm (N : ℕ) (K : Type*) [CommRing K] [LinearOrder K] where
  a : ℕ
  ha : a + 2 ≤ N
  A : K
  B : K
  C : K
  hA : 0 ≤ A
  hC : 0 ≤ C
  hdisc : B ^ 2 ≤ A * C

/-- Homogeneous degree-`N` coefficient vector `c : Fin (N + 1) → K` of a
`HomogWeightedQuadTerm N K` in the basis `X^k * Y^(N - k)`. -/
def HomogWeightedQuadTerm.coeffs {N : ℕ} {K : Type*} [CommRing K] [LinearOrder K]
    (t : HomogWeightedQuadTerm N K) : Fin (N + 1) → K :=
  fun k =>
    if k.val = t.a then t.C
    else if k.val = t.a + 1 then 2 * t.B
    else if k.val = t.a + 2 then t.A
    else 0

/-- Exact conversion from any univariate weighted-quadratic certificate summand
`x^a * (1 - x)^(N - 2 - a) * (q0 + q1 * x + q2 * x^2)` (`q0 ≥ 0, q2 ≥ 0, q1^2 ≤ 4 q0 q2`)
on `[0, 1]` to a `HomogWeightedQuadTerm N K` under `X = x, Y = 1 - x`
(`q0 (X + Y)^2 + q1 X (X + Y) + q2 X^2 = (q0 + q1 + q2) X^2 + (2 q0 + q1) X Y + q0 Y^2`). -/
def HomogWeightedQuadTerm.ofUnivar {N : ℕ} {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a : ℕ) (ha : a + 2 ≤ N) (q0 q1 q2 : K)
    (hq0 : 0 ≤ q0) (hq2 : 0 ≤ q2) (hdisc : q1 ^ 2 ≤ 4 * q0 * q2) :
    HomogWeightedQuadTerm N K where
  a := a
  ha := ha
  A := q0 + q1 + q2
  B := q0 + q1 / 2
  C := q0
  hA := by
    have h1 := weighted_quadratic_nonneg_unit_interval (x := (1 : K))
      zero_le_one le_rfl hq0 hq2 hdisc 0 0
    simpa using h1
  hC := hq0
  hdisc := by
    have : (q0 + q1 + q2) * q0 - (q0 + q1 / 2) ^ 2 = (4 * q0 * q2 - q1 ^ 2) / 4 := by ring
    linarith

/-- Exact evaluation identity confirming `ofUnivar` reproduces
`x^a * (1 - x)^(N - 2 - a) * (q0 + q1 * x + q2 * x^2)` when evaluated at `X = x, Y = 1 - x`. -/
theorem HomogWeightedQuadTerm.ofUnivar_eval_eq {N : ℕ} {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a : ℕ) (ha : a + 2 ≤ N) (q0 q1 q2 x : K)
    (hq0 : 0 ≤ q0) (hq2 : 0 ≤ q2) (hdisc : q1 ^ 2 ≤ 4 * q0 * q2) :
    let t := HomogWeightedQuadTerm.ofUnivar a ha q0 q1 q2 hq0 hq2 hdisc
    x ^ a * (1 - x) ^ (N - 2 - a) *
        (t.A * x ^ 2 + 2 * t.B * x * (1 - x) + t.C * (1 - x) ^ 2) =
      x ^ a * (1 - x) ^ (N - 2 - a) * (q0 + q1 * x + q2 * x ^ 2) := by
  dsimp only [HomogWeightedQuadTerm.ofUnivar]
  ring

/-- Pairing of a single `HomogWeightedQuadTerm` against any moment vector `y` equals
`t.A * y_{a+2} + 2 * t.B * y_{a+1} + t.C * y_a`. -/
lemma homogPairing_term_eq {N : ℕ} {K : Type*} [CommRing K] [LinearOrder K]
    (t : HomogWeightedQuadTerm N K) (y : Fin (N + 1) → K) :
    homogPairing t.coeffs y =
      t.A * y ⟨t.a + 2, by have := t.ha; omega⟩ +
      2 * t.B * y ⟨t.a + 1, by have := t.ha; omega⟩ +
      t.C * y ⟨t.a, by have := t.ha; omega⟩ := by
  unfold homogPairing HomogWeightedQuadTerm.coeffs
  let i0 : Fin (N + 1) := ⟨t.a, by have := t.ha; omega⟩
  let i1 : Fin (N + 1) := ⟨t.a + 1, by have := t.ha; omega⟩
  let i2 : Fin (N + 1) := ⟨t.a + 2, by have := t.ha; omega⟩
  have hne01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hne02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
  have hne12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  let S : Finset (Fin (N + 1)) := {i0, i1, i2}
  have hsub : S ⊆ Finset.univ := Finset.subset_univ S
  rw [← Finset.sum_subset hsub]
  · simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne01, hne02,
      hne12, or_self, not_false_eq_true, Finset.sum_singleton, i0, i1, i2]
    have h10 : t.a + 1 ≠ t.a := by omega
    have h20 : t.a + 2 ≠ t.a := by omega
    have h21 : t.a + 2 ≠ t.a + 1 := by omega
    simp only [↓reduceIte, h10, h20, h21]
    ring
  · intro k _ hkS
    have hk0 : k.val ≠ t.a := fun h => hkS (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
    have hk1 : k.val ≠ t.a + 1 := fun h =>
      hkS (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))))
    have hk2 : k.val ≠ t.a + 2 := fun h =>
      hkS (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))))
    simp [hk0, hk1, hk2]

/-- Every finite sum of degree-`N` homogeneous weighted-quadratic summands pairs
nonnegatively with any nonnegative log-convex moment vector `y`. -/
theorem homogPairing_weighted_quad_sum_nonneg
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {N : ℕ} (y : Fin (N + 1) → K)
    (hy_nn : ∀ k : Fin (N + 1), 0 ≤ y k)
    (hy_lc : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hk2 : k + 1 ≤ N) →
      y ⟨k, by omega⟩ ^ 2 ≤ y ⟨k - 1, by omega⟩ * y ⟨k + 1, by omega⟩)
    (ts : List (HomogWeightedQuadTerm N K)) :
    0 ≤ homogPairing (fun k => (ts.map (fun t => t.coeffs k)).sum) y := by
  induction ts with
  | nil =>
    unfold homogPairing
    simp
  | cons t ts ih =>
    have hadd :
        homogPairing (fun k => ((t :: ts).map (fun s => s.coeffs k)).sum) y =
          homogPairing t.coeffs y + homogPairing (fun k => (ts.map (fun s => s.coeffs k)).sum) y := by
      unfold homogPairing
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [List.map_cons, List.sum_cons, add_mul]
    rw [hadd]
    have ht_nn : 0 ≤ homogPairing t.coeffs y := by
      rw [homogPairing_term_eq]
      exact log_convex_functional_nonneg_on_weighted_quad y hy_nn hy_lc t.ha t.hA t.hC t.hdisc
    exact add_nonneg ht_nn ih

/-- Homogeneous degree-4 coefficients of `2000 * F_{4, 1/1000}(X, Y) = 125 (X - Y)^4 + 2 (X + Y)^4`:
`127 Y^4 - 492 X Y^3 + 762 X^2 Y^2 - 492 X^3 Y + 127 X^4`. -/
def kntHomogDeg4 {K : Type*} [CommRing K] : Fin 5 → K :=
  ![127, -492, 762, -492, 127]

/-- the log-convex separating moment vector `y = ![9, 5, 3, 5, 9]`. -/
def kntDeg4Moments {K : Type*} [CommRing K] : Fin 5 → K :=
  ![9, 5, 3, 5, 9]

/-- Exact homogenization identity confirming `kntHomogDeg4` equals `2000 * ((x - 1/2)^4 + 1/1000)`
on `X = x, Y = 1 - x`. -/
theorem kntHomogDeg4_eval_eq {K : Type*} [Field K] [CharZero K] (x : K) :
    ∑ k : Fin 5, kntHomogDeg4 (K := K) k * x ^ k.val * (1 - x) ^ (4 - k.val) =
      2000 * ((x - 1 / 2) ^ 4 + 1 / 1000) := by
  simp only [Fin.sum_univ_five, kntHomogDeg4, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

/-- **Exact Degree-4 Repeated-Factor SONC/SAGE Impossibility:**
For EVERY linearly ordered field `K`, NO finite list `ts` of degree-4
weighted-quadratic summands (`HomogWeightedQuadTerm 4 K`, including every
univariate `x^a (1 - x)^(2 - a) (q0 + q1 x + q2 x^2)` via `ofUnivar`) sums to
`kntHomogDeg4` (the homogenized `2000 * ((x - 1/2)^4 + 1/1000)`), because
`kntDeg4Moments = ![9, 5, 3, 5, 9]` is nonnegative and log-convex (minors `2, 16, 2`),
hence nonnegative on every finite sum of weighted quadratics, yet pairs to
`-348 < 0` on `kntHomogDeg4`. Combined with `knt_quartic_repeated_sonc_deg5`,
this proves `N_rep = 5` is the exact sharp minimum degree on `[0, 1]`. -/
theorem knt_quartic_no_deg4_repeated_sonc
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ts : List (HomogWeightedQuadTerm 4 K)) :
    (fun k => (ts.map (fun t => t.coeffs k)).sum) ≠ kntHomogDeg4 := by
  intro heq
  have hy_nn : ∀ k : Fin 5, 0 ≤ kntDeg4Moments (K := K) k := fun k => by
    fin_cases k <;> simp [kntDeg4Moments]
  have hy_lc : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hk2 : k + 1 ≤ 4) →
      kntDeg4Moments (K := K) ⟨k, by omega⟩ ^ 2 ≤
        kntDeg4Moments (K := K) ⟨k - 1, by omega⟩ *
        kntDeg4Moments (K := K) ⟨k + 1, by omega⟩ := by
    intro k hk1 hk2
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl | rfl <;> norm_num [kntDeg4Moments]
  have hpair_nn := homogPairing_weighted_quad_sum_nonneg (kntDeg4Moments (K := K)) hy_nn hy_lc ts
  rw [heq] at hpair_nn
  have hpair_neg : homogPairing (kntHomogDeg4 (K := K)) (kntDeg4Moments (K := K)) = -348 := by
    unfold homogPairing kntHomogDeg4 kntDeg4Moments
    simp [Fin.sum_univ_five]
    norm_num
  linarith

/-! ## Section 5: Full Univariate Degree-`≤ 4` Repeated-Factor SONC Impossibility -/

/-- Exact univariate repeated-factor SONC/SAGE summand matching the full certificate
format of `verify_repeated_sonc_univar` (`x^a (1 - x)^b (q0 + q1 x + q2 x^2)` with
`q0 ≥ 0`, `q2 ≥ 0`, `q1^2 ≤ 4 q0 q2`, and total degree `a + b + 2 ≤ 4`). -/
structure UnivarDegLe4Term (K : Type*) [CommRing K] [LinearOrder K] where
  a : ℕ
  b : ℕ
  hdeg : a + b + 2 ≤ 4
  q0 : K
  q1 : K
  q2 : K
  hq0 : 0 ≤ q0
  hq2 : 0 ≤ q2
  hdisc : q1 ^ 2 ≤ 4 * q0 * q2

/-- Pointwise evaluation of a `UnivarDegLe4Term` at `x : K`. -/
def UnivarDegLe4Term.eval {K : Type*} [CommRing K] [LinearOrder K]
    (t : UnivarDegLe4Term K) (x : K) : K :=
  x ^ t.a * (1 - x) ^ t.b * (t.q0 + t.q1 * x + t.q2 * x ^ 2)

/-- Positive scalar scaling of a `HomogWeightedQuadTerm`. -/
def HomogWeightedQuadTerm.scale {N : ℕ} {K : Type*}
    [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (c : K) (hc : 0 ≤ c) (t : HomogWeightedQuadTerm N K) :
    HomogWeightedQuadTerm N K where
  a := t.a
  ha := t.ha
  A := c * t.A
  B := c * t.B
  C := c * t.C
  hA := mul_nonneg hc t.hA
  hC := mul_nonneg hc t.hC
  hdisc := by
    have hmul : 0 ≤ c ^ 2 * (t.A * t.C - t.B ^ 2) :=
      mul_nonneg (sq_nonneg c) (sub_nonneg.mpr t.hdisc)
    have hring : (c * t.A) * (c * t.C) - (c * t.B) ^ 2 = c ^ 2 * (t.A * t.C - t.B ^ 2) := by ring
    linarith

/-- Homogenizes ANY `UnivarDegLe4Term K` (including shorter summands with
`a + b + 2 < 4`) into a finite list of `HomogWeightedQuadTerm 4 K` by multiplying
by `(X + Y)^(4 - a - b - 2)` (`1`, `X + Y`, or `X^2 + 2 X Y + Y^2`) and scaling
by a nonnegative constant `s ≥ 0`. -/
def UnivarDegLe4Term.toHomogDeg4 {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : K) (hs : 0 ≤ s) (t : UnivarDegLe4Term K) :
    List (HomogWeightedQuadTerm 4 K) :=
  let mk (a' : ℕ) (ha' : a' + 2 ≤ 4) (c : K) (hc : 0 ≤ c) : HomogWeightedQuadTerm 4 K :=
    (HomogWeightedQuadTerm.ofUnivar a' ha' t.q0 t.q1 t.q2 t.hq0 t.hq2 t.hdisc).scale
      (s * c) (mul_nonneg hs hc)
  if h0 : t.a + t.b = 2 then
    [mk t.a (by omega) 1 zero_le_one]
  else if h1 : t.a + t.b = 1 then
    [mk (t.a + 1) (by omega) 1 zero_le_one, mk t.a (by omega) 1 zero_le_one]
  else
    [mk (t.a + 2) (by have := t.hdeg; omega) 1 zero_le_one,
     mk (t.a + 1) (by have := t.hdeg; omega) 2 (by norm_num),
     mk t.a (by have := t.hdeg; omega) 1 zero_le_one]

/-- Pointwise evaluation of a degree-4 homogeneous `(X, Y)` coefficient vector
at `(X, Y) = (x, 1 - x)`. -/
def evalHomogDeg4 {K : Type*} [CommRing K] (c : Fin 5 → K) (x : K) : K :=
  ∑ k : Fin 5, c k * x ^ k.val * (1 - x) ^ (4 - k.val)

lemma evalHomogDeg4_term {K : Type*} [CommRing K] [LinearOrder K]
    (t : HomogWeightedQuadTerm 4 K) (x : K) :
    evalHomogDeg4 t.coeffs x =
      x ^ t.a * (1 - x) ^ (2 - t.a) *
        (t.A * x ^ 2 + 2 * t.B * x * (1 - x) + t.C * (1 - x) ^ 2) := by
  have ha : t.a = 0 ∨ t.a = 1 ∨ t.a = 2 := by have := t.ha; omega
  unfold evalHomogDeg4 HomogWeightedQuadTerm.coeffs
  rcases ha with h | h | h <;> rw [h] <;> simp [Fin.sum_univ_five] <;> ring

lemma evalHomogDeg4_list_sum {K : Type*} [CommRing K] [LinearOrder K]
    (ts : List (HomogWeightedQuadTerm 4 K)) (x : K) :
    evalHomogDeg4 (fun k => (ts.map (fun t => t.coeffs k)).sum) x =
      (ts.map (fun t => evalHomogDeg4 t.coeffs x)).sum := by
  induction ts with
  | nil => simp [evalHomogDeg4]
  | cons t ts ih =>
    have hsplit :
        evalHomogDeg4 (fun k => ((t :: ts).map (fun s => s.coeffs k)).sum) x =
          evalHomogDeg4 t.coeffs x +
          evalHomogDeg4 (fun k => (ts.map (fun s => s.coeffs k)).sum) x := by
      unfold evalHomogDeg4
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [List.map_cons, List.sum_cons]
      ring
    rw [hsplit, ih, List.map_cons, List.sum_cons]

/-- Homogenizing a `UnivarDegLe4Term` (with `a + b + 2 ≤ 4`) preserves pointwise
evaluation on `X = x, Y = 1 - x` up to the scale factor `s`. -/
lemma UnivarDegLe4Term.toHomogDeg4_eval {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : K) (hs : 0 ≤ s) (t : UnivarDegLe4Term K) (x : K) :
    ((t.toHomogDeg4 s hs).map (fun h => evalHomogDeg4 h.coeffs x)).sum = s * t.eval x := by
  unfold UnivarDegLe4Term.toHomogDeg4 UnivarDegLe4Term.eval
  by_cases h0 : t.a + t.b = 2
  · rw [dif_pos h0]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [evalHomogDeg4_term]
    have hb : t.b = 2 - t.a := by omega
    rw [hb]
    dsimp only [HomogWeightedQuadTerm.scale, HomogWeightedQuadTerm.ofUnivar]
    ring
  · by_cases h1 : t.a + t.b = 1
    · rw [dif_neg h0, dif_pos h1]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [evalHomogDeg4_term, evalHomogDeg4_term]
      dsimp only [HomogWeightedQuadTerm.scale, HomogWeightedQuadTerm.ofUnivar]
      have hab : (t.a = 0 ∧ t.b = 1) ∨ (t.a = 1 ∧ t.b = 0) := by omega
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;> ring
    · have hab : t.a = 0 ∧ t.b = 0 := by have := t.hdeg; omega
      rw [dif_neg h0, dif_neg h1]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [evalHomogDeg4_term, evalHomogDeg4_term, evalHomogDeg4_term]
      dsimp only [HomogWeightedQuadTerm.scale, HomogWeightedQuadTerm.ofUnivar]
      rw [hab.1, hab.2]
      ring

/-- **5-Point Vandermonde Uniqueness on `[0, 1]` (`(X, Y) = (x, 1 - x)`):**
Over any linearly ordered field `K`, two degree-4 homogeneous coefficient vectors
`c, d : Fin 5 → K` whose evaluations agree on `[0, 1]` (specifically at the five
points `0, 1/4, 1/2, 3/4, 1 ∈ [0, 1]`) are identically equal (`c = d`). -/
theorem homog4_coeffs_eq_of_eval_eq_on_unit_interval
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c d : Fin 5 → K)
    (heq : ∀ x : K, 0 ≤ x → x ≤ 1 → evalHomogDeg4 c x = evalHomogDeg4 d x) :
    c = d := by
  have h0 := heq 0 (by norm_num) (by norm_num)
  have h1 := heq 1 (by norm_num) (by norm_num)
  have h14 := heq (1 / 4) (by norm_num) (by norm_num)
  have h12 := heq (1 / 2) (by norm_num) (by norm_num)
  have h34 := heq (3 / 4) (by norm_num) (by norm_num)
  simp only [evalHomogDeg4, Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h14 h12 h34
  norm_num at h0 h1 h14 h12 h34
  ring_nf at h14 h12 h34
  have hc1 : c 1 = d 1 := by linarith
  have hc2 : c 2 = d 2 := by linarith
  have hc3 : c 3 = d 3 := by linarith
  ext k
  fin_cases k
  · exact h0
  · exact hc1
  · exact hc2
  · exact hc3
  · exact h1

/-- **Full Univariate Degree-`≤ 4` Repeated-Factor SONC Impossibility on `[0, 1]`:**
For EVERY linearly ordered field `K` and EVERY finite list `ts` of univariate
repeated-factor weighted-quadratic summands `x^a (1 - x)^b (q0 + q1 x + q2 x^2)`
of total degree `a + b + 2 ≤ 4` (matching the exact full certificate format of
`verify_repeated_sonc_univar`, including lower-degree summands with `a + b + 2 < 4`),
the sum CANNOT equal `(x - 1/2)^4 + 1/1000` on `[0, 1]`.
Combined with `knt_quartic_pos_from_deg5_sonc`, this unconditionally establishes
`N_rep = 5` as the exact minimum repeated-factor SONC/SAGE degree on `[0, 1]`. -/
theorem knt_quartic_no_univar_deg_le4_repeated_sonc
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ts : List (UnivarDegLe4Term K)) :
    ¬ (∀ x : K, 0 ≤ x → x ≤ 1 →
      (ts.map (fun t => t.eval x)).sum = (x - 1 / 2) ^ 4 + 1 / 1000) := by
  intro hrep
  let hs : List (HomogWeightedQuadTerm 4 K) :=
    ts.flatMap (fun t => t.toHomogDeg4 (2000 : K) (by norm_num))
  have heval_hs : ∀ x : K, 0 ≤ x → x ≤ 1 →
      evalHomogDeg4 (fun k => (hs.map (fun h => h.coeffs k)).sum) x =
        evalHomogDeg4 (kntHomogDeg4 (K := K)) x := by
    intro x hx0 hx1
    rw [evalHomogDeg4_list_sum]
    have hflat : ∀ us : List (UnivarDegLe4Term K),
        ((us.flatMap (fun t => t.toHomogDeg4 (2000 : K) (by norm_num))).map
          (fun h => evalHomogDeg4 h.coeffs x)).sum =
        2000 * (us.map (fun t => t.eval x)).sum := by
      intro us
      induction us with
      | nil => simp
      | cons t rest ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, mul_add]
        rw [t.toHomogDeg4_eval (2000 : K) (by norm_num) x, ih]
    change ((ts.flatMap (fun t => t.toHomogDeg4 (2000 : K) (by norm_num))).map
      (fun h => evalHomogDeg4 h.coeffs x)).sum = _
    rw [hflat ts, hrep x hx0 hx1]
    exact (kntHomogDeg4_eval_eq x).symm
  have hcoeffs : (fun k => (hs.map (fun h => h.coeffs k)).sum) = kntHomogDeg4 :=
    homog4_coeffs_eq_of_eval_eq_on_unit_interval _ _ heval_hs
  exact knt_quartic_no_deg4_repeated_sonc hs hcoeffs

end Max.Hypotheses.Sonc.RepeatedFactorSonc
