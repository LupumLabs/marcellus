import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Max.Arithmetic.BareissAndLatticeSoundness
import Max.Arithmetic.IntegerAmgm
import Max.Hypotheses.Sonc.KntConstrainedSonc

/-!
# Squarefree Schmudgen-SONC Obstruction, Degree-21 Handelman Minimality & Bernstein Collisions

Mechanizes the sharp separation on `[0, 1]` for the KNT21 quartic
`f(x) = (x - 1/2)^4 + 1/1000`:
1. `knt_squarefree_nonneg` and `knt_functional_quartic_neg`: extends `kntFunctional`
   to the full squarefree Schmudgen-SONC cone `Q_sf = S + x S + (1 - x) S + x (1 - x) S`
   and evaluates `L(f) = -1 / 480 < 0`.
2. `knt_handelman_deg21_exact`: exact minimal degree-21 Handelman/Bernstein
   certificate (`D = 2394000`, strictly positive weights).
3. `knt_handelman_deg20_poly_exact`, `knt_handelman_deg20_b6_neg`, and
   `knt_no_handelman_le_20`: proves unconditionally via Bernstein uniqueness and
   nonnegative degree elevation (`BareissAndLatticeSoundness`) that NO nonnegative
   Handelman/Bernstein certificate of any degree `N ≤ 20` represents `f`, making
   degree `21` the exact sharp minimum.
4. `bernstein_falling_factorial_gap`: constructive integer collision-counting proof
   of `0 ≤ (k / N)^a - descFactorial k a / descFactorial N a ≤ a (a - 1) / (2 N)`.
5. `non_archimedean_bernstein_counterexample`: `(x - 1/2)^2 + ε` fails at every
   finite degree `N ≥ 2` over any non-Archimedean ordered field.
-/

namespace Max.Hypotheses.Sonc.HandelmanSharpness

open scoped BigOperators

set_option autoImplicit false

/-- KNT21 separating linear functional `L(p) = p(1/2) + (7/18) p_0 + (1/18) p_1` on `K[X]`. -/
def kntFunctional {K : Type*} [Field K] (p : Polynomial K) : K :=
  p.eval (1 / 2) + (7 / 18 : K) * p.coeff 0 + (1 / 18 : K) * p.coeff 1

/-- **Squarefree Schmudgen-SONC Extension of KNT21 Functional:**
For every `p ∈ K[X]` nonnegative at `0` and `1/2`, `L(x (1 - x) p) = (1/4) p(1/2) + (1/18) p(0) ≥ 0`.
Combined with `L ≥ 0` on `S + x S + (1 - x) S` and `L((x - 1/2)^4 + 1/1000) = -1/480 < 0`,
this defeats the entire squarefree Schmudgen-SONC cone `Q_sf`. -/
theorem knt_squarefree_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : Polynomial K) (hp0 : 0 ≤ p.eval 0) (hphalf : 0 ≤ p.eval (1 / 2)) :
    0 ≤ kntFunctional (Polynomial.X * (1 - Polynomial.X) * p) := by
  have heval : (Polynomial.X * (1 - Polynomial.X) * p).eval (1 / 2) =
      (1 / 4 : K) * p.eval (1 / 2) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    ring
  have hc0 : (Polynomial.X * (1 - Polynomial.X) * p).coeff 0 = 0 := by
    rw [mul_assoc, Polynomial.coeff_X_mul_zero]
  have hc1 : (Polynomial.X * (1 - Polynomial.X) * p).coeff 1 = p.eval 0 := by
    have hrew : Polynomial.X * (1 - Polynomial.X) * p =
        Polynomial.X * ((1 - Polynomial.X) * p) := mul_assoc _ _ _
    rw [hrew, Polynomial.coeff_X_mul, Polynomial.mul_coeff_zero, Polynomial.coeff_sub,
      Polynomial.coeff_one_zero, Polynomial.coeff_X_zero, sub_zero, one_mul,
      Polynomial.coeff_zero_eq_eval_zero]
  unfold kntFunctional
  rw [heval, hc0, hc1]
  have h1 : 0 ≤ (1 / 4 : K) * p.eval (1 / 2) := mul_nonneg (by norm_num) hphalf
  have h2 : 0 ≤ (1 / 18 : K) * p.eval 0 := mul_nonneg (by norm_num) hp0
  linarith

/-- Explicit KNT21 evaluation: `L((x - 1/2)^4 + 1/1000) = -1/480 < 0`. -/
theorem knt_functional_quartic_neg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    kntFunctional ((Polynomial.X - Polynomial.C (1 / 2 : K)) ^ 4 +
      Polynomial.C (1 / 1000 : K)) = -(1 / 480 : K) := by
  have hexp : (Polynomial.X - Polynomial.C (1 / 2 : K)) ^ 4 + Polynomial.C (1 / 1000 : K) =
      Polynomial.C (127 / 2000 : K) + Polynomial.C (-1 / 2 : K) * Polynomial.X +
      Polynomial.C (3 / 2 : K) * Polynomial.X ^ 2 + Polynomial.C (-2 : K) * Polynomial.X ^ 3 +
      Polynomial.X ^ 4 := by
    have h0 : Polynomial.C (1 / 2 : K) ^ 4 + Polynomial.C (1 / 1000 : K) =
        Polynomial.C (127 / 2000 : K) := by
      rw [← map_pow, ← map_add]; congr 1; norm_num
    have h1 : -(4 * Polynomial.C (1 / 2 : K) ^ 3) = Polynomial.C (-1 / 2 : K) := by
      rw [← map_pow, ← map_ofNat (Polynomial.C (R := K)), ← map_mul, ← map_neg]; congr 1; norm_num
    have h2 : 6 * Polynomial.C (1 / 2 : K) ^ 2 = Polynomial.C (3 / 2 : K) := by
      rw [← map_pow, ← map_ofNat (Polynomial.C (R := K)), ← map_mul]; congr 1; norm_num
    have h3 : -(4 * Polynomial.C (1 / 2 : K)) = Polynomial.C (-2 : K) := by
      rw [← map_ofNat (Polynomial.C (R := K)), ← map_mul, ← map_neg]; congr 1; norm_num
    calc (Polynomial.X - Polynomial.C (1 / 2 : K)) ^ 4 + Polynomial.C (1 / 1000 : K)
        = (Polynomial.C (1 / 2 : K) ^ 4 + Polynomial.C (1 / 1000 : K)) +
          (-(4 * Polynomial.C (1 / 2 : K) ^ 3)) * Polynomial.X +
          (6 * Polynomial.C (1 / 2 : K) ^ 2) * Polynomial.X ^ 2 +
          (-(4 * Polynomial.C (1 / 2 : K))) * Polynomial.X ^ 3 +
          Polynomial.X ^ 4 := by ring
      _ = _ := by rw [h0, h1, h2, h3]
  unfold kntFunctional
  have hev : ((Polynomial.X - Polynomial.C (1 / 2 : K)) ^ 4 + Polynomial.C (1 / 1000 : K)).eval (1 / 2) =
      (1 / 1000 : K) := by
    simp
  rw [hev, hexp]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_zero, Polynomial.coeff_X_pow, Polynomial.coeff_C_succ,
    Polynomial.coeff_X_one, mul_zero, add_zero, zero_add, mul_one]
  norm_num

/-- **Identification of the Two KNT21 Separating Functionals over `ℝ`:**
Shows that `kntFunctional p = p(1/2) + (7/18) p_0 + (1/18) p_1` coincides identically
with the moment-series functional `KntConstrainedSonc.kntFunctional p`. -/
theorem kntFunctional_eq_moment_functional (p : Polynomial ℝ) :
    kntFunctional p = Max.Hypotheses.Sonc.KntConstrainedSonc.kntFunctional p := by
  let N : ℕ := max p.natDegree 1
  have hNp : p.natDegree ≤ N := le_max_left _ _
  have hN1 : 1 ≤ N := le_max_right _ _
  rw [Max.Hypotheses.Sonc.KntConstrainedSonc.kntFunctional_eq_sum_of_natDegree_le hNp]
  have heval : p.eval (1 / 2) = ∑ k ∈ Finset.range (N + 1), p.coeff k * (1 / 2 : ℝ) ^ k :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hNp) (1 / 2)
  unfold kntFunctional
  rw [heval]
  have hsplit :
      ∑ k ∈ Finset.range (N + 1), p.coeff k *
        Max.Hypotheses.Sonc.KntConstrainedSonc.kntMoment k =
      ∑ k ∈ Finset.range (N + 1), p.coeff k * (1 / 2 : ℝ) ^ k +
        (7 / 18 : ℝ) * p.coeff 0 + (1 / 18 : ℝ) * p.coeff 1 := by
    have hge2 : ∀ k ∈ Finset.range (N + 1),
        p.coeff k * Max.Hypotheses.Sonc.KntConstrainedSonc.kntMoment k =
          p.coeff k * (1 / 2 : ℝ) ^ k +
          (if k = 0 then (7 / 18 : ℝ) * p.coeff 0 else 0) +
          (if k = 1 then (1 / 18 : ℝ) * p.coeff 1 else 0) := by
      intro k _
      match k with
      | 0 => simp [Max.Hypotheses.Sonc.KntConstrainedSonc.kntMoment]; ring
      | 1 => simp [Max.Hypotheses.Sonc.KntConstrainedSonc.kntMoment]; ring
      | n + 2 => simp [Max.Hypotheses.Sonc.KntConstrainedSonc.kntMoment]
    rw [Finset.sum_congr rfl hge2, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h0mem : (0 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have h1mem : (1 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    simp [h0mem, h1mem]
  linarith

/-- **Complete Squarefree Schmudgen-SONC Exclusion for `(X - 1/2)^4 + 1/1000`:**
Combines `KntConstrainedSonc.kntFunctional_nonneg_on_constrained_sonc_cone`
(covering arbitrary finite sums of bare, `X`-weighted, and `(1 - X)`-weighted univariate
SONC circuits) with `knt_squarefree_nonneg` (covering arbitrary `X (1 - X) q` terms with
`q(0) ≥ 0` and `q(1/2) ≥ 0`) to prove that `(X - 1/2)^4 + 1/1000` has NO representation
in the full squarefree Schmudgen-SONC cone `Q_sf = S + X S + (1 - X) S + X (1 - X) S`. -/
theorem quartic_not_in_squarefree_schmudgen_sonc_cone
    (gs qs : List (Polynomial ℝ))
    (hgs : ∀ g ∈ gs, Max.Hypotheses.Sonc.KntConstrainedSonc.KntConstrainedSoncGen g)
    (hqs : ∀ q ∈ qs, 0 ≤ q.eval 0 ∧ 0 ≤ q.eval (1 / 2)) :
    gs.sum + (qs.map (fun q => Polynomial.X * (1 - Polynomial.X) * q)).sum ≠
      (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ 4 + Polynomial.C (1 / 1000 : ℝ) := by
  intro heq
  have hgs_nn : 0 ≤ Max.Hypotheses.Sonc.KntConstrainedSonc.kntFunctional gs.sum :=
    Max.Hypotheses.Sonc.KntConstrainedSonc.kntFunctional_nonneg_on_constrained_sonc_cone gs hgs
  have hqs_nn :
      0 ≤ Max.Hypotheses.Sonc.KntConstrainedSonc.kntFunctional
            (qs.map (fun q => Polynomial.X * (1 - Polynomial.X) * q)).sum := by
    rw [Max.Hypotheses.Sonc.KntConstrainedSonc.kntFunctional_list_sum]
    clear heq hgs_nn
    induction qs with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hq : 0 ≤ Max.Hypotheses.Sonc.KntConstrainedSonc.kntFunctional
          (Polynomial.X * (1 - Polynomial.X) * q) := by
        rw [← kntFunctional_eq_moment_functional]
        have ⟨hq0, hqh⟩ := hqs q (by simp)
        exact knt_squarefree_nonneg q hq0 hqh
      exact add_nonneg hq (ih fun r hr => hqs r (by simp [hr]))
  have htot :
      0 ≤ Max.Hypotheses.Sonc.KntConstrainedSonc.kntFunctional
            (gs.sum + (qs.map (fun q => Polynomial.X * (1 - Polynomial.X) * q)).sum) := by
    rw [Max.Hypotheses.Sonc.KntConstrainedSonc.kntFunctional_add]
    exact add_nonneg hgs_nn hqs_nn
  rw [heq, Max.Hypotheses.Sonc.KntConstrainedSonc.kntFunctional_neg_on_quartic] at htot
  norm_num at htot

/-- **Nonnegativity of Univariate SONC Circuits on `[0, ∞)`:**
Every univariate SONC circuit (`IsUnivariateSoncCircuit`) evaluates nonnegatively at
every `x ≥ 0` over `ℝ` via `IntegerAmgm.amgm_circuit_nonneg`. -/
theorem isUnivariateSoncCircuit_eval_nonneg
    {q : Polynomial ℝ} (hq : Max.Hypotheses.Sonc.KntConstrainedSonc.IsUnivariateSoncCircuit q)
    {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ q.eval x := by
  rcases hq with ⟨c, a, hc, rfl⟩ | ⟨a, j, b, ca, cb, d, haj, hjb, hca, hcb, hd, hamgm, rfl⟩
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_nonneg hc (pow_nonneg hx a)
  · simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    let w : Fin 2 → ℕ := ![b - j, j - a]
    let c : Fin 2 → ℝ := ![ca * x ^ a, cb * x ^ b]
    let u : Fin 2 → ℝ := ![1, 1]
    have hW : ∑ i : Fin 2, w i = b - a := by simp [w, Fin.sum_univ_two]; omega
    have hmom_eq : (x ^ j) ^ (b - a) = (x ^ a) ^ (b - j) * (x ^ b) ^ (j - a) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      have h1 : j * (b - a) + a * j + b * a = a * (b - j) + b * (j - a) + a * j + b * a := by
        zify [le_of_lt haj, le_of_lt hjb, le_of_lt (lt_trans haj hjb)]
        ring
      omega
    have ham := Max.Arithmetic.IntegerAmgm.amgm_circuit_nonneg
      (w := w) (c := c) (u := u) (B := d * x ^ j) (v := 1)
      (fun i => by fin_cases i <;> simp [w] <;> omega)
      (by omega)
      (fun i => by
        fin_cases i
        · simp only [c]; exact mul_nonneg hca (pow_nonneg hx a)
        · simp only [c]; exact mul_nonneg hcb (pow_nonneg hx b))
      (fun i => by fin_cases i <;> simp [u])
      (mul_nonneg hd (pow_nonneg hx j))
      (by simp [u, Fin.prod_univ_two])
      (by
        rw [hW, Fin.prod_univ_two, Fin.prod_univ_two]
        simp only [w, c, Matrix.cons_val_zero, Matrix.cons_val_one]
        calc (d * x ^ j) ^ (b - a) *
              (((b - j : ℕ) : ℝ) ^ (b - j) * ((j - a : ℕ) : ℝ) ^ (j - a))
            = (d ^ (b - a) * ((b - j : ℕ) : ℝ) ^ (b - j) * ((j - a : ℕ) : ℝ) ^ (j - a)) *
                (x ^ j) ^ (b - a) := by rw [mul_pow]; ring
          _ ≤ (((b - a : ℕ) : ℝ) ^ (b - a) * ca ^ (b - j) * cb ^ (j - a)) *
                ((x ^ a) ^ (b - j) * (x ^ b) ^ (j - a)) := by
              rw [hmom_eq]
              exact mul_le_mul_of_nonneg_right hamgm (by positivity)
          _ = ((b - a : ℕ) : ℝ) ^ (b - a) * ((ca * x ^ a) ^ (b - j) * (cb * x ^ b) ^ (j - a)) := by
              rw [mul_pow, mul_pow]; ring)
    have hsum : ∑ i : Fin 2, c i * u i = ca * x ^ a + cb * x ^ b := by
      simp [c, u, Fin.sum_univ_two]
    rw [hsum, abs_one, mul_one] at ham
    linarith

/-- **Full Formalized Squarefree Schmudgen-SONC Cone Exclusion (Circuit-Level):**
For every finite sum of `KntConstrainedSoncGen` terms (`S + X S + (1 - X) S`) plus
`X * (1 - X) * q` terms with `IsUnivariateSoncCircuit q`, the result cannot equal
`(X - 1/2)^4 + 1/1000`. -/
theorem quartic_not_in_squarefree_sonc_circuits
    (gs qs : List (Polynomial ℝ))
    (hgs : ∀ g ∈ gs, Max.Hypotheses.Sonc.KntConstrainedSonc.KntConstrainedSoncGen g)
    (hqs : ∀ q ∈ qs, Max.Hypotheses.Sonc.KntConstrainedSonc.IsUnivariateSoncCircuit q) :
    gs.sum + (qs.map (fun q => Polynomial.X * (1 - Polynomial.X) * q)).sum ≠
      (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ 4 + Polynomial.C (1 / 1000 : ℝ) :=
  quartic_not_in_squarefree_schmudgen_sonc_cone gs qs hgs fun q hq =>
    ⟨isUnivariateSoncCircuit_eval_nonneg (hqs q hq) le_rfl,
      isUnivariateSoncCircuit_eval_nonneg (hqs q hq) (by norm_num)⟩

/-- **Minimal Degree-21 Handelman Certificate Weights:**
The symmetric degree-21 Bernstein weights `N_0..10 = [152019, 95019, ..., 3519]` certify
`2394000 ((x - 1/2)^4 + 1/1000)` identically with strictly positive weights. -/
def kntDeg21Weight (j : ℕ) : ℕ :=
  let m := if j ≤ 10 then j else 21 - j
  match m with
  | 0 => 152019
  | 1 => 95019
  | 2 => 55119
  | 3 => 28719
  | 4 => 12619
  | 5 => 4019
  | 6 => 519
  | 7 => 119
  | 8 => 1219
  | 9 => 2619
  | _ => 3519

theorem knt_handelman_deg21_exact {K : Type*} [Field K] [CharZero K] (x : K) :
    (2394000 : K) * ((x - 1 / 2) ^ 4 + 1 / 1000) =
      ∑ j ∈ Finset.range 22,
        (kntDeg21Weight j : K) * (Nat.choose 21 j : K) * x ^ j * (1 - x) ^ (21 - j) := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    kntDeg21Weight]
  norm_num [Nat.choose]
  ring

/-- Unique degree-20 Bernstein coefficients `b_{j,20}` of `(x - 1/2)^4 + 1/1000`,
written over the exact common denominator `1938000 = 2000 * 969`. -/
def kntDeg20Coeff (j : ℕ) : ℚ :=
  let m : ℚ := (j : ℚ)
  (123063 - 48450 * m + 15300 * (m * (m - 1) / 2) -
    3400 * (m * (m - 1) * (m - 2) / 6) +
    400 * (m * (m - 1) * (m - 2) * (m - 3) / 24)) / 1938000

/-- Exact degree-20 Bernstein polynomial identity for `(X - 1/2)^4 + 1/1000` in `ℚ[X]`. -/
theorem knt_handelman_deg20_poly_exact :
    ∑ j ∈ Finset.range 21,
      Polynomial.C (kntDeg20Coeff j) * Polynomial.C (Nat.choose 20 j : ℚ) *
        Polynomial.X ^ j * (1 - Polynomial.X) ^ (20 - j) =
    (Polynomial.X - Polynomial.C (1 / 2 : ℚ)) ^ 4 + Polynomial.C (1 / 1000 : ℚ) := by
  apply Polynomial.funext
  intro x
  simp only [Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_add, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, kntDeg20Coeff]
  norm_num [Nat.choose]
  ring

/-- Exact value of the forced degree-20 Bernstein coefficient `b_{6,20} = -137 / 1938000 < 0`. -/
theorem knt_handelman_deg20_b6_neg : kntDeg20Coeff 6 = -137 / 1938000 := by
  unfold kntDeg20Coeff
  norm_num

/-- **Complete Degree-21 Minimality Theorem:**
NO nonnegative Handelman/Bernstein representation of ANY degree `N ≤ 20` equals
`(X - 1/2)^4 + 1/1000` in `ℚ[X]`. Proved by elevating any degree-`N` nonnegative
representation to degree `20` (`bernstein_elevate`) and invoking uniqueness of the
degree-`20` Bernstein expansion (`bernstein_coeffs_unique`), which forces
`w20 6 = -137 / 1938000 < 0`. -/
theorem knt_no_handelman_le_20 {N : ℕ} (hN : N ≤ 20)
    (w : ℕ → ℚ) (hw : ∀ j ≤ N, 0 ≤ w j) :
    ∑ j ∈ Finset.range (N + 1),
      Polynomial.C (w j) * Polynomial.C (Nat.choose N j : ℚ) *
        Polynomial.X ^ j * (1 - Polynomial.X) ^ (N - j) ≠
    (Polynomial.X - Polynomial.C (1 / 2 : ℚ)) ^ 4 + Polynomial.C (1 / 1000 : ℚ) := by
  intro hrep
  obtain ⟨w20, hw20, helev⟩ :=
    Max.Arithmetic.BareissAndLatticeSoundness.bernstein_elevate hN w hw
  have heq :
      ∑ j ∈ Finset.range 21,
        Polynomial.C (w20 j) * Polynomial.C (Nat.choose 20 j : ℚ) *
          Polynomial.X ^ j * (1 - Polynomial.X) ^ (20 - j) =
      ∑ j ∈ Finset.range 21,
        Polynomial.C (kntDeg20Coeff j) * Polynomial.C (Nat.choose 20 j : ℚ) *
          Polynomial.X ^ j * (1 - Polynomial.X) ^ (20 - j) :=
    helev.trans (hrep.trans knt_handelman_deg20_poly_exact.symm)
  have huniq := Max.Arithmetic.BareissAndLatticeSoundness.bernstein_coeffs_unique
    w20 kntDeg20Coeff heq 6 (by decide)
  have hnonneg : 0 ≤ w20 6 := hw20 6 (by decide)
  rw [huniq, knt_handelman_deg20_b6_neg] at hnonneg
  norm_num at hnonneg

private lemma descFactorial_mono_left {k N m : ℕ} (hkN : k ≤ N) :
    Nat.descFactorial k m ≤ Nat.descFactorial N m := by
  induction m with
  | zero => simp
  | succ j ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
      exact Nat.mul_le_mul (Nat.sub_le_sub_right hkN j) ih

/-- **Constructive Bernstein Falling-Factorial Collision Bound:**
For all `0 ≤ k ≤ N`, `1 ≤ N`, and `a ≤ N`,
`0 ≤ (k / N)^a - descFactorial k a / descFactorial N a ≤ a (a - 1) / (2 N)`
over any linearly ordered field (zero probability, zero measure theory, zero `Complex`). -/
theorem bernstein_falling_factorial_gap
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {N k a : ℕ} (hN : 1 ≤ N) (hkN : k ≤ N) (haN : a ≤ N) :
    0 ≤ ((k : K) / (N : K)) ^ a -
          (Nat.descFactorial k a : K) / (Nat.descFactorial N a : K) ∧
      ((k : K) / (N : K)) ^ a -
          (Nat.descFactorial k a : K) / (Nat.descFactorial N a : K) ≤
        ((a * (a - 1) : ℕ) : K) / (2 * (N : K)) := by
  have hNpos : (0 : K) < (N : K) := Nat.cast_pos.mpr (by omega)
  have hNne : (N : K) ≠ 0 := ne_of_gt hNpos
  have hk0 : (0 : K) ≤ (k : K) / (N : K) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hNpos)
  have hk1 : (k : K) / (N : K) ≤ 1 := (div_le_one hNpos).mpr (Nat.cast_le.mpr hkN)
  induction a with
  | zero =>
      simp
  | succ m ih =>
      have hmN : m ≤ N := by omega
      have ⟨ih_lo, ih_hi⟩ := ih hmN
      have hdescN_pos : (0 : K) < (Nat.descFactorial N m : K) :=
        Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hmN)
      have hNm_pos : (0 : K) < ((N - m : ℕ) : K) := Nat.cast_pos.mpr (by omega)
      have hdesc_succ_N : (Nat.descFactorial N (m + 1) : K) =
          (Nat.descFactorial N m : K) * ((N - m : ℕ) : K) := by
        rw [Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
      have hdesc_succ_k : (Nat.descFactorial k (m + 1) : K) =
          (Nat.descFactorial k m : K) * ((k - m : ℕ) : K) := by
        rw [Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
      set q : K := (k : K) / (N : K)
      set r_m : K := (Nat.descFactorial k m : K) / (Nat.descFactorial N m : K)
      have hr_nonneg : 0 ≤ r_m := div_nonneg (Nat.cast_nonneg _) (le_of_lt hdescN_pos)
      have hr_le1 : r_m ≤ 1 := by
        dsimp only [r_m]
        exact (div_le_one hdescN_pos).mpr (Nat.cast_le.mpr (descFactorial_mono_left hkN))
      have hratio_le : ((k - m : ℕ) : K) / ((N - m : ℕ) : K) ≤ q := by
        rw [div_le_div_iff₀ hNm_pos hNpos]
        by_cases hkm : m ≤ k
        · have hck : ((k - m : ℕ) : K) = (k : K) - (m : K) := Nat.cast_sub hkm
          have hcN : ((N - m : ℕ) : K) = (N : K) - (m : K) := Nat.cast_sub hmN
          rw [hck, hcN]
          have hkn : (k : K) ≤ (N : K) := Nat.cast_le.mpr hkN
          have hm0 : (0 : K) ≤ (m : K) := Nat.cast_nonneg m
          nlinarith
        · have h0 : k - m = 0 := Nat.sub_eq_zero_of_le (by omega)
          rw [h0, Nat.cast_zero, zero_mul]
          exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt hNm_pos)
      have hstep_gap : q - ((k - m : ℕ) : K) / ((N - m : ℕ) : K) ≤ (m : K) / (N : K) := by
        by_cases hkm : m ≤ k
        · have hck : ((k - m : ℕ) : K) = (k : K) - (m : K) := Nat.cast_sub hkm
          have hcN : ((N - m : ℕ) : K) = (N : K) - (m : K) := Nat.cast_sub hmN
          have hdiff : q - ((k - m : ℕ) : K) / ((N - m : ℕ) : K) =
              ((m : K) * ((N : K) - (k : K))) / ((N : K) * ((N - m : ℕ) : K)) := by
            dsimp only [q]
            rw [hck, hcN]
            field_simp [hNne, ne_of_gt (show (0 : K) < (N : K) - (m : K) by rw [← hcN]; exact hNm_pos)]
            ring
          rw [hdiff, div_le_div_iff₀ (mul_pos hNpos hNm_pos) hNpos]
          have hNk_le : (N : K) - (k : K) ≤ ((N - m : ℕ) : K) := by
            rw [hcN]
            have : (m : K) ≤ (k : K) := Nat.cast_le.mpr hkm
            linarith
          have hm0 : (0 : K) ≤ (m : K) := Nat.cast_nonneg m
          have hstep1 : (m : K) * ((N : K) - (k : K)) ≤ (m : K) * ((N - m : ℕ) : K) :=
            mul_le_mul_of_nonneg_left hNk_le hm0
          have hstep2 : (m : K) * ((N : K) - (k : K)) * (N : K) ≤
              (m : K) * ((N - m : ℕ) : K) * (N : K) :=
            mul_le_mul_of_nonneg_right hstep1 (le_of_lt hNpos)
          linarith
        · have h0 : k - m = 0 := Nat.sub_eq_zero_of_le (by omega)
          rw [h0, Nat.cast_zero, zero_div, sub_zero]
          dsimp only [q]
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (le_of_lt hNpos)
      have hsucc_eq :
          q ^ (m + 1) - (Nat.descFactorial k (m + 1) : K) / (Nat.descFactorial N (m + 1) : K) =
            q * (q ^ m - r_m) + r_m * (q - ((k - m : ℕ) : K) / ((N - m : ℕ) : K)) := by
        rw [pow_succ', hdesc_succ_k, hdesc_succ_N, ← div_mul_div_comm]
        dsimp only [r_m]
        ring
      rw [hsucc_eq]
      constructor
      · exact add_nonneg (mul_nonneg hk0 ih_lo) (mul_nonneg hr_nonneg (sub_nonneg.mpr hratio_le))
      · have h1 : q * (q ^ m - r_m) ≤ 1 * (((m * (m - 1) : ℕ) : K) / (2 * (N : K))) :=
          mul_le_mul hk1 ih_hi ih_lo zero_le_one
        have h2 : r_m * (q - ((k - m : ℕ) : K) / ((N - m : ℕ) : K)) ≤ 1 * ((m : K) / (N : K)) :=
          mul_le_mul hr_le1 hstep_gap (sub_nonneg.mpr hratio_le) zero_le_one
        have hsum_eq :
            ((m * (m - 1) : ℕ) : K) / (2 * (N : K)) + (m : K) / (N : K) =
              (((m + 1) * m : ℕ) : K) / (2 * (N : K)) := by
          have hnat : m * (m - 1) + 2 * m = (m + 1) * m := by
            cases m with
            | zero => simp
            | succ j => simp only [Nat.add_sub_cancel]; ring
          have hcast : ((m * (m - 1) : ℕ) : K) + 2 * (m : K) = (((m + 1) * m : ℕ) : K) := by
            exact_mod_cast hnat
          field_simp [hNne]
          linarith
        simp only [Nat.add_sub_cancel]
        linarith

/-- **Non-Archimedean Handelman Failure Counterexample:**
Over any non-Archimedean ordered field `K` containing a positive infinitesimal `ε`
(`∀ N : ℕ, (4 * N : K) * ε < 1`), the central Bernstein coefficient of
`(x - 1/2)^2 + ε` is strictly negative for EVERY finite degree `N ≥ 2`. -/
theorem non_archimedean_bernstein_counterexample
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ε : K) (hinf : ∀ N : ℕ, (4 * (N : K)) * ε < 1) (N : ℕ) (hN : 2 ≤ N) :
    let k := N / 2
    (1 / 4 : K) + ε - (k : K) / (N : K) +
      ((k * (k - 1) : ℕ) : K) / ((N * (N - 1) : ℕ) : K) < 0 := by
  intro k
  have hN_pos : (0 : K) < (N : K) := Nat.cast_pos.mpr (by omega)
  have hNm1_pos : (0 : K) < ((N - 1 : ℕ) : K) := Nat.cast_pos.mpr (by omega)
  have hNNm1_pos : (0 : K) < ((N * (N - 1) : ℕ) : K) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have h4N := hinf N
  have h4Nm1 := hinf (N - 1)
  rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hk : k = m := by dsimp only [k]; omega
    have hval : (1 / 4 : K) - (k : K) / (N : K) +
        ((k * (k - 1) : ℕ) : K) / ((N * (N - 1) : ℕ) : K) = -(1 / (4 * ((N - 1 : ℕ) : K))) := by
      have hm1 : 1 ≤ m := by omega
      have hN2m : (N : K) = 2 * (m : K) := by exact_mod_cast (show N = 2 * m by omega)
      have hNm1_eq : ((N - 1 : ℕ) : K) = 2 * (m : K) - 1 := by
        have h1 : (N - 1 : ℕ) + 1 = 2 * m := by omega
        have h2 : ((N - 1 : ℕ) : K) + 1 = 2 * (m : K) := by exact_mod_cast h1
        linarith
      have hkm1 : ((m - 1 : ℕ) : K) = (m : K) - 1 := by simpa using Nat.cast_sub (R := K) hm1
      rw [hk, Nat.cast_mul, Nat.cast_mul, hkm1, hN2m, hNm1_eq]
      have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2m1_ne : 2 * (m : K) - 1 ≠ 0 := by rw [← hNm1_eq]; exact ne_of_gt hNm1_pos
      have h1 : (m : K) / (2 * (m : K)) = 1 / 2 := by
        rw [div_eq_div_iff (mul_ne_zero (by norm_num) hm_ne) (by norm_num)]
        ring
      have h2 : (m : K) * ((m : K) - 1) / (2 * (m : K) * (2 * (m : K) - 1)) =
          ((m : K) - 1) / (2 * (2 * (m : K) - 1)) := by
        rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hm_ne) h2m1_ne)
          (mul_ne_zero (by norm_num) h2m1_ne)]
        ring
      rw [h1, h2]
      have h3 : ((m : K) - 1) / (2 * (2 * (m : K) - 1)) + 1 / (4 * (2 * (m : K) - 1)) = 1 / 4 := by
        rw [div_add_div _ _ (mul_ne_zero (by norm_num) h2m1_ne) (mul_ne_zero (by norm_num) h2m1_ne),
          div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) h2m1_ne) (mul_ne_zero (by norm_num) h2m1_ne))
            (by norm_num)]
        ring
      linarith
    have heps : ε < 1 / (4 * ((N - 1 : ℕ) : K)) := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    linarith
  · have hk : k = m := by dsimp only [k]; omega
    have hval : (1 / 4 : K) - (k : K) / (N : K) +
        ((k * (k - 1) : ℕ) : K) / ((N * (N - 1) : ℕ) : K) = -(1 / (4 * (N : K))) := by
      have hm1 : 1 ≤ m := by omega
      have hN2m1 : (N : K) = 2 * (m : K) + 1 := by exact_mod_cast hm
      have hNm1_eq : ((N - 1 : ℕ) : K) = 2 * (m : K) := by
        exact_mod_cast (show N - 1 = 2 * m by omega)
      have hkm1 : ((m - 1 : ℕ) : K) = (m : K) - 1 := by simpa using Nat.cast_sub (R := K) hm1
      rw [hk, Nat.cast_mul, Nat.cast_mul, hkm1, hN2m1, hNm1_eq]
      have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2m1_ne : 2 * (m : K) + 1 ≠ 0 := by rw [← hN2m1]; exact ne_of_gt hN_pos
      field_simp [hm_ne, h2m1_ne]
      ring
    have heps : ε < 1 / (4 * (N : K)) := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    linarith

/-- Exact degree-`N` (`N ≥ 2`) Bernstein expansion of the perturbed quadratic
`(X - 1/2)^2 + ε` over any linearly ordered field `K`. -/
theorem bernstein_perturbed_quadratic_exact
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ε : K) (N : ℕ) (hN : 2 ≤ N) :
    (Polynomial.X - Polynomial.C (1 / 2 : K)) ^ 2 + Polynomial.C ε =
      ∑ k ∈ Finset.range (N + 1),
        Polynomial.C ((1 / 4 : K) + ε - (k : K) / (N : K) +
            ((k * (k - 1) : ℕ) : K) / ((N * (N - 1) : ℕ) : K)) *
          Polynomial.C (Nat.choose N k : K) *
          Polynomial.X ^ k * (1 - Polynomial.X) ^ (N - k) := by
  have hN_ne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNm1_ne : ((N - 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNNm1_ne : ((N * (N - 1) : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  -- 1 = ∑_{k=0}^N C(N, k) X^k (1 - X)^(N - k)
  have h1 : (1 : Polynomial K) =
      ∑ k ∈ Finset.range (N + 1),
        Polynomial.C (Nat.choose N k : K) * Polynomial.X ^ k * (1 - Polynomial.X) ^ (N - k) := by
    have hp := add_pow (Polynomial.X : Polynomial K) (1 - Polynomial.X) N
    have hsum1 : (Polynomial.X : Polynomial K) + (1 - Polynomial.X) = 1 := by ring
    rw [hsum1, one_pow] at hp
    conv_lhs => rw [hp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_natCast]; ring
  -- X = ∑_{k=0}^N (k / N) C(N, k) X^k (1 - X)^(N - k)
  have hX : (Polynomial.X : Polynomial K) =
      ∑ k ∈ Finset.range (N + 1),
        Polynomial.C ((k : K) / (N : K)) * Polynomial.C (Nat.choose N k : K) *
          Polynomial.X ^ k * (1 - Polynomial.X) ^ (N - k) := by
    have hp := add_pow (Polynomial.X : Polynomial K) (1 - Polynomial.X) (N - 1)
    have hsum1 : (Polynomial.X : Polynomial K) + (1 - Polynomial.X) = 1 := by ring
    rw [hsum1, one_pow] at hp
    have hmul : (Polynomial.X : Polynomial K) =
        ∑ j ∈ Finset.range N,
          Polynomial.C (Nat.choose (N - 1) j : K) *
            Polynomial.X ^ (j + 1) * (1 - Polynomial.X) ^ (N - (j + 1)) := by
      have hN1 : N - 1 + 1 = N := by omega
      calc (Polynomial.X : Polynomial K)
          = Polynomial.X * 1 := (mul_one _).symm
        _ = Polynomial.X * ∑ j ∈ Finset.range (N - 1 + 1),
              Polynomial.X ^ j * (1 - Polynomial.X) ^ (N - 1 - j) * (Nat.choose (N - 1) j : Polynomial K) := by
            rw [← hp]
        _ = ∑ j ∈ Finset.range N,
              Polynomial.X * (Polynomial.X ^ j * (1 - Polynomial.X) ^ (N - 1 - j) *
                (Nat.choose (N - 1) j : Polynomial K)) := by
            rw [hN1, Finset.mul_sum]
        _ = ∑ j ∈ Finset.range N,
              Polynomial.C (Nat.choose (N - 1) j : K) *
                Polynomial.X ^ (j + 1) * (1 - Polynomial.X) ^ (N - (j + 1)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hsub : N - 1 - j = N - (j + 1) := by omega
            rw [hsub, map_natCast, pow_succ]; ring
    conv_lhs => rw [hmul]
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_div, map_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hbin : (j + 1) * Nat.choose N (j + 1) = Nat.choose (N - 1) j * N := by
      have := Nat.add_one_mul_choose_eq (N - 1) j
      have hN1 : N - 1 + 1 = N := by omega
      rw [hN1] at this
      linarith
    have hcoeff : ((j + 1 : ℕ) : K) / (N : K) * (Nat.choose N (j + 1) : K) =
        (Nat.choose (N - 1) j : K) := by
      rw [div_mul_eq_mul_div, div_eq_iff hN_ne]
      exact_mod_cast hbin
    rw [← Polynomial.C_mul, hcoeff]
  -- X^2 = ∑_{k=0}^N (k (k - 1) / (N (N - 1))) C(N, k) X^k (1 - X)^(N - k)
  have hX2 : (Polynomial.X : Polynomial K) ^ 2 =
      ∑ k ∈ Finset.range (N + 1),
        Polynomial.C (((k * (k - 1) : ℕ) : K) / ((N * (N - 1) : ℕ) : K)) *
          Polynomial.C (Nat.choose N k : K) *
          Polynomial.X ^ k * (1 - Polynomial.X) ^ (N - k) := by
    have hp := add_pow (Polynomial.X : Polynomial K) (1 - Polynomial.X) (N - 2)
    have hsum1 : (Polynomial.X : Polynomial K) + (1 - Polynomial.X) = 1 := by ring
    rw [hsum1, one_pow] at hp
    have hmul : (Polynomial.X : Polynomial K) ^ 2 =
        ∑ j ∈ Finset.range (N - 1),
          Polynomial.C (Nat.choose (N - 2) j : K) *
            Polynomial.X ^ (j + 2) * (1 - Polynomial.X) ^ (N - (j + 2)) := by
      have hN2 : N - 2 + 1 = N - 1 := by omega
      calc (Polynomial.X : Polynomial K) ^ 2
          = Polynomial.X ^ 2 * 1 := (mul_one _).symm
        _ = Polynomial.X ^ 2 * ∑ j ∈ Finset.range (N - 2 + 1),
              Polynomial.X ^ j * (1 - Polynomial.X) ^ (N - 2 - j) * (Nat.choose (N - 2) j : Polynomial K) := by
            rw [← hp]
        _ = ∑ j ∈ Finset.range (N - 1),
              Polynomial.X ^ 2 * (Polynomial.X ^ j * (1 - Polynomial.X) ^ (N - 2 - j) *
                (Nat.choose (N - 2) j : Polynomial K)) := by
            rw [hN2, Finset.mul_sum]
        _ = ∑ j ∈ Finset.range (N - 1),
              Polynomial.C (Nat.choose (N - 2) j : K) *
                Polynomial.X ^ (j + 2) * (1 - Polynomial.X) ^ (N - (j + 2)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hsub : N - 2 - j = N - (j + 2) := by omega
            rw [hsub, map_natCast, pow_add]; ring
    have hrange : N + 1 = (N - 1) + 2 := by omega
    conv_lhs => rw [hmul]
    rw [hrange, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.zero_sub, Nat.mul_zero, Nat.sub_self, Nat.cast_zero, zero_div, map_zero,
      zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hbin1 : (j + 2) * Nat.choose N (j + 2) = N * Nat.choose (N - 1) (j + 1) := by
      have := Nat.add_one_mul_choose_eq (N - 1) (j + 1)
      have hN1 : N - 1 + 1 = N := by omega
      rw [hN1] at this
      linarith
    have hbin2 : (j + 1) * Nat.choose (N - 1) (j + 1) = (N - 1) * Nat.choose (N - 2) j := by
      have := Nat.add_one_mul_choose_eq (N - 2) j
      have hN2 : N - 2 + 1 = N - 1 := by omega
      rw [hN2] at this
      linarith
    have hbin : ((j + 2) * ((j + 2) - 1)) * Nat.choose N (j + 2) =
        Nat.choose (N - 2) j * (N * (N - 1)) := by
      have hsub1 : (j + 2) - 1 = j + 1 := by omega
      rw [hsub1]
      calc (j + 2) * (j + 1) * Nat.choose N (j + 2)
          = (j + 1) * ((j + 2) * Nat.choose N (j + 2)) := by ring
        _ = (j + 1) * (N * Nat.choose (N - 1) (j + 1)) := by rw [hbin1]
        _ = N * ((j + 1) * Nat.choose (N - 1) (j + 1)) := by ring
        _ = N * ((N - 1) * Nat.choose (N - 2) j) := by rw [hbin2]
        _ = Nat.choose (N - 2) j * (N * (N - 1)) := by ring
    have hcoeff : (((j + 2) * ((j + 2) - 1) : ℕ) : K) / ((N * (N - 1) : ℕ) : K) *
        (Nat.choose N (j + 2) : K) = (Nat.choose (N - 2) j : K) := by
      rw [div_mul_eq_mul_div, div_eq_iff hNNm1_ne]
      exact_mod_cast hbin
    rw [← Polynomial.C_mul, hcoeff]
  have hexpand :
      (Polynomial.X - Polynomial.C (1 / 2 : K)) ^ 2 + Polynomial.C ε =
        Polynomial.C ((1 / 4 : K) + ε) * 1 - Polynomial.X + Polynomial.X ^ 2 := by
    have hhalf : Polynomial.C (1 / 2 : K) * Polynomial.C (1 / 2 : K) = Polynomial.C (1 / 4 : K) := by
      rw [← Polynomial.C_mul]; norm_num
    have htwo : (2 : Polynomial K) * Polynomial.C (1 / 2 : K) = 1 := by
      rw [show (2 : Polynomial K) = Polynomial.C (2 : K) from (map_ofNat Polynomial.C 2).symm,
        ← Polynomial.C_mul]
      norm_num
    calc (Polynomial.X - Polynomial.C (1 / 2 : K)) ^ 2 + Polynomial.C ε
        = Polynomial.X ^ 2 - (2 * Polynomial.C (1 / 2 : K)) * Polynomial.X +
            Polynomial.C (1 / 2 : K) * Polynomial.C (1 / 2 : K) + Polynomial.C ε := by ring
      _ = Polynomial.X ^ 2 - 1 * Polynomial.X + Polynomial.C (1 / 4 : K) + Polynomial.C ε := by
            rw [htwo, hhalf]
      _ = Polynomial.C ((1 / 4 : K) + ε) * 1 - Polynomial.X + Polynomial.X ^ 2 := by
            rw [map_add]; ring
  rw [hexpand]
  symm
  calc
    ∑ k ∈ Finset.range (N + 1),
        Polynomial.C ((1 / 4 : K) + ε - (k : K) / (N : K) +
            ((k * (k - 1) : ℕ) : K) / ((N * (N - 1) : ℕ) : K)) *
          Polynomial.C (Nat.choose N k : K) *
          Polynomial.X ^ k * (1 - Polynomial.X) ^ (N - k)
      = Polynomial.C ((1 / 4 : K) + ε) *
          (∑ k ∈ Finset.range (N + 1),
            Polynomial.C (Nat.choose N k : K) * Polynomial.X ^ k * (1 - Polynomial.X) ^ (N - k)) -
        (∑ k ∈ Finset.range (N + 1),
          Polynomial.C ((k : K) / (N : K)) * Polynomial.C (Nat.choose N k : K) *
            Polynomial.X ^ k * (1 - Polynomial.X) ^ (N - k)) +
        (∑ k ∈ Finset.range (N + 1),
          Polynomial.C (((k * (k - 1) : ℕ) : K) / ((N * (N - 1) : ℕ) : K)) *
            Polynomial.C (Nat.choose N k : K) *
            Polynomial.X ^ k * (1 - Polynomial.X) ^ (N - k)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [map_add, map_sub]
          ring
    _ = Polynomial.C ((1 / 4 : K) + ε) * 1 - Polynomial.X + Polynomial.X ^ 2 := by
          rw [← h1, ← hX, ← hX2]

/-- **Non-Archimedean Handelman Nonrepresentation Theorem:**
Over any non-Archimedean ordered field `K` containing a positive infinitesimal `ε`
(`∀ N : ℕ, (4 * N : K) * ε < 1`), the strictly positive polynomial `(X - 1/2)^2 + ε`
admits NO nonnegative degree-`N` Bernstein/Handelman representation for ANY `N ≥ 2`. -/
theorem non_archimedean_no_bernstein_nonneg
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ε : K) (hinf : ∀ N : ℕ, (4 * (N : K)) * ε < 1)
    (N : ℕ) (hN : 2 ≤ N)
    (w : ℕ → K) (hw : ∀ k ≤ N, 0 ≤ w k) :
    (Polynomial.X - Polynomial.C (1 / 2 : K)) ^ 2 + Polynomial.C ε ≠
      ∑ k ∈ Finset.range (N + 1),
        Polynomial.C (w k) * Polynomial.C (Nat.choose N k : K) *
          Polynomial.X ^ k * (1 - Polynomial.X) ^ (N - k) := by
  intro heq
  have hexact := bernstein_perturbed_quadratic_exact ε N hN
  have huniq := Max.Arithmetic.BareissAndLatticeSoundness.bernstein_coeffs_unique _ w
    (hexact.symm.trans heq)
  have hk_le : N / 2 ≤ N := Nat.div_le_self N 2
  have hwk_eq := huniq (N / 2) hk_le
  have hneg := non_archimedean_bernstein_counterexample ε hinf N hN
  have hnonneg := hw (N / 2) hk_le
  linarith

end Max.Hypotheses.Sonc.HandelmanSharpness
