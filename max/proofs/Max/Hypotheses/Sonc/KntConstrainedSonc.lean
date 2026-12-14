import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Max.Arithmetic.IntegerAmgm

/-!
# KNT 2021 Degree-1 Constrained SONC Separation on `[0, 1]`

Mechanizes the Katthän-Naumann-Theobald (2021) separating moment functional
`v_0 = 25/18, v_1 = 5/9, v_k = 2^(-k)` (`k ≥ 2`), proving that it is
nonnegative on every finite sum of bare, `X`-weighted, or `(1 - X)`-weighted
univariate SONC circuits (for all `0 ≤ a < j < b`) and nonnegative monomials,
yet evaluates to `-1/480 < 0` on `(X - 1/2)^4 + 1/1000`.
-/

namespace Max.Hypotheses.Sonc.KntConstrainedSonc

set_option autoImplicit false

open scoped BigOperators
open Max.Arithmetic.IntegerAmgm

/-- KNT 2021 moment sequence `v_0 = 25/18, v_1 = 5/9, v_k = 2^(-k)` (`k ≥ 2`). -/
noncomputable def kntMoment : ℕ → ℝ
  | 0 => 25 / 18
  | 1 => 5 / 9
  | k => (1 / 2 : ℝ) ^ k

/-- Linear functional `L(p) = ∑_{k ≤ deg p} p.coeff k * v_k`. -/
noncomputable def kntFunctional (p : Polynomial ℝ) : ℝ :=
  ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * kntMoment k

lemma kntFunctional_eq_sum_of_natDegree_le {p : Polynomial ℝ} {N : ℕ} (hN : p.natDegree ≤ N) :
    kntFunctional p = ∑ k ∈ Finset.range (N + 1), p.coeff k * kntMoment k := by
  unfold kntFunctional
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) ?_
  intro k _ hnot
  have hlt : p.natDegree < k := by
    simp only [Finset.mem_range] at hnot
    omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]

lemma kntFunctional_zero : kntFunctional 0 = 0 := by
  simp [kntFunctional]

lemma kntFunctional_add (p q : Polynomial ℝ) :
    kntFunctional (p + q) = kntFunctional p + kntFunctional q := by
  let N := max p.natDegree q.natDegree
  have hp : p.natDegree ≤ N := le_max_left _ _
  have hq : q.natDegree ≤ N := le_max_right _ _
  have hpq : (p + q).natDegree ≤ N := Polynomial.natDegree_add_le_of_degree_le hp hq
  rw [kntFunctional_eq_sum_of_natDegree_le hpq,
      kntFunctional_eq_sum_of_natDegree_le hp,
      kntFunctional_eq_sum_of_natDegree_le hq,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_add]
  ring

lemma kntFunctional_sub (p q : Polynomial ℝ) :
    kntFunctional (p - q) = kntFunctional p - kntFunctional q := by
  have h := kntFunctional_add (p - q) q
  rw [sub_add_cancel] at h
  linarith

lemma kntFunctional_list_sum (ps : List (Polynomial ℝ)) :
    kntFunctional ps.sum = (ps.map kntFunctional).sum := by
  induction ps with
  | nil => simp [kntFunctional_zero]
  | cons p ps ih => simp [kntFunctional_add, ih]

lemma kntFunctional_C_mul_X_pow (c : ℝ) (n : ℕ) :
    kntFunctional (Polynomial.C c * Polynomial.X ^ n) = c * kntMoment n := by
  have hdeg : (Polynomial.C c * Polynomial.X ^ n).natDegree ≤ n :=
    (Polynomial.natDegree_C_mul_le c _).trans (by simp)
  rw [kntFunctional_eq_sum_of_natDegree_le hdeg]
  rw [Finset.sum_eq_single n]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro k _ hne
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  · intro habs
    exact False.elim (habs (Finset.mem_range.mpr (Nat.lt_succ_self n)))

lemma kntMoment_nonneg (n : ℕ) : 0 ≤ kntMoment n := by
  cases n with
  | zero => show (0 : ℝ) ≤ 25 / 18; norm_num
  | succ m =>
    cases m with
    | zero => show (0 : ℝ) ≤ 5 / 9; norm_num
    | succ r => simp [kntMoment]

lemma kntMoment_ge_half_pow (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ kntMoment n := by
  cases n with
  | zero => show (1 : ℝ) ≤ 25 / 18; norm_num
  | succ m =>
    cases m with
    | zero => show (1 / 2 : ℝ) ^ 1 ≤ 5 / 9; norm_num
    | succ r => simp [kntMoment]

lemma kntMoment_eq_half_pow {n : ℕ} (hn : 2 ≤ n) : kntMoment n = (1 / 2 : ℝ) ^ n := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ r => rfl

lemma kntMoment_diff_ge_half_pow_succ (n : ℕ) :
    (1 / 2 : ℝ) ^ (n + 1) ≤ kntMoment n - kntMoment (n + 1) := by
  cases n with
  | zero => show (1 / 2 : ℝ) ^ 1 ≤ 25 / 18 - 5 / 9; norm_num
  | succ m =>
    cases m with
    | zero => show (1 / 2 : ℝ) ^ 2 ≤ 5 / 9 - (1 / 2 : ℝ) ^ 2; norm_num
    | succ r =>
      have h1 : kntMoment (r + 2) = (1 / 2 : ℝ) ^ (r + 2) := rfl
      have h2 : kntMoment (r + 3) = (1 / 2 : ℝ) ^ (r + 3) := rfl
      rw [h1, h2, pow_succ]
      linarith

lemma kntMoment_diff_eq_half_pow_succ {n : ℕ} (hn : 2 ≤ n) :
    kntMoment n - kntMoment (n + 1) = (1 / 2 : ℝ) ^ (n + 1) := by
  rw [kntMoment_eq_half_pow hn, kntMoment_eq_half_pow (by omega), pow_succ]
  ring

/-- H3b (Refutation): `L((X - 1/2)^4 + 1/1000) = -1/480 < 0`, even though
`(x - 1/2)^4 + 1/1000 ≥ 1/1000 > 0` on all of `ℝ` (and `[0, 1]`). -/
theorem kntFunctional_neg_on_quartic :
    kntFunctional ((Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ 4 +
      Polynomial.C (1 / 1000 : ℝ)) = -(1 / 480 : ℝ) := by
  let p : Polynomial ℝ :=
    (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ 4 + Polynomial.C (1 / 1000 : ℝ)
  have hp_expand :
      p = Polynomial.C (1 / 16 + 1 / 1000 : ℝ) +
          Polynomial.C (-(1 / 2 : ℝ)) * Polynomial.X +
          Polynomial.C (3 / 2 : ℝ) * Polynomial.X ^ 2 +
          Polynomial.C (-2 : ℝ) * Polynomial.X ^ 3 +
          Polynomial.X ^ 4 := by
    simp only [p]
    have hC1 : Polynomial.C (1 / 16 + 1 / 1000 : ℝ) =
        Polynomial.C (1 / 16 : ℝ) + Polynomial.C (1 / 1000 : ℝ) := map_add _ _ _
    have hC2 : Polynomial.C (-(1 / 2 : ℝ)) = -(Polynomial.C (1 / 2 : ℝ)) := map_neg _ _
    have hC4 : Polynomial.C (-2 : ℝ) = -(Polynomial.C (2 : ℝ)) := map_neg _ _
    have h4 : (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ 4 =
        Polynomial.X ^ 4 - Polynomial.C (2 : ℝ) * Polynomial.X ^ 3 +
        Polynomial.C (3 / 2 : ℝ) * Polynomial.X ^ 2 -
        Polynomial.C (1 / 2 : ℝ) * Polynomial.X + Polynomial.C (1 / 16 : ℝ) := by
      have hexp : (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ 4 =
          Polynomial.X ^ 4 - (4 * Polynomial.C (1 / 2 : ℝ)) * Polynomial.X ^ 3 +
          (6 * Polynomial.C (1 / 2 : ℝ) ^ 2) * Polynomial.X ^ 2 -
          (4 * Polynomial.C (1 / 2 : ℝ) ^ 3) * Polynomial.X +
          Polynomial.C (1 / 2 : ℝ) ^ 4 := by ring
      have hc2 : 4 * Polynomial.C (1 / 2 : ℝ) = Polynomial.C (2 : ℝ) := by
        rw [← Polynomial.C_ofNat, ← map_mul]; congr 1; norm_num
      have hc3 : 6 * Polynomial.C (1 / 2 : ℝ) ^ 2 = Polynomial.C (3 / 2 : ℝ) := by
        rw [← Polynomial.C_ofNat, ← map_pow, ← map_mul]; congr 1; norm_num
      have hc4 : 4 * Polynomial.C (1 / 2 : ℝ) ^ 3 = Polynomial.C (1 / 2 : ℝ) := by
        rw [← Polynomial.C_ofNat, ← map_pow, ← map_mul]; congr 1; norm_num
      have hc16 : Polynomial.C (1 / 2 : ℝ) ^ 4 = Polynomial.C (1 / 16 : ℝ) := by
        rw [← map_pow]; congr 1; norm_num
      rw [hexp, hc2, hc3, hc4, hc16]
    rw [h4, hC1, hC2, hC4]
    ring
  have hdeg : p.natDegree ≤ 4 := by
    rw [hp_expand]
    have h0 : (Polynomial.C (1 / 16 + 1 / 1000 : ℝ)).natDegree ≤ 4 := by simp
    have h1 : (Polynomial.C (-(1 / 2 : ℝ)) * Polynomial.X).natDegree ≤ 4 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have h2 : (Polynomial.C (3 / 2 : ℝ) * Polynomial.X ^ 2).natDegree ≤ 4 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have h3 : (Polynomial.C (-2 : ℝ) * Polynomial.X ^ 3).natDegree ≤ 4 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have h4 : (Polynomial.X ^ 4 : Polynomial ℝ).natDegree ≤ 4 := by simp
    exact Polynomial.natDegree_add_le_of_degree_le
      (Polynomial.natDegree_add_le_of_degree_le
        (Polynomial.natDegree_add_le_of_degree_le
          (Polynomial.natDegree_add_le_of_degree_le h0 h1) h2) h3) h4
  change kntFunctional p = -(1 / 480 : ℝ)
  rw [kntFunctional_eq_sum_of_natDegree_le hdeg]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
  rw [hp_expand]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
    Polynomial.coeff_X, Polynomial.coeff_X_pow, kntMoment]
  norm_num

private lemma moment_nonneg_on_sonc_atom {M : ℕ → ℝ} {j k : ℕ} (hj : 0 < j) (hjk : j < k)
    {c0 ck b : ℝ} (hc0 : 0 ≤ c0) (hck : 0 ≤ ck) (hb : 0 ≤ b)
    (hM0 : 0 ≤ M 0) (hMk : 0 ≤ M k) (hMj : 0 ≤ M j)
    (hmom_le : M j ^ k ≤ M 0 ^ (k - j) * M k ^ j)
    (hamgm : b ^ k * ((k - j : ℕ) : ℝ) ^ (k - j) * (j : ℝ) ^ j ≤
      (k : ℝ) ^ k * c0 ^ (k - j) * ck ^ j) :
    0 ≤ c0 * M 0 + ck * M k - b * M j := by
  let w : Fin 2 → ℕ := ![k - j, j]
  let c : Fin 2 → ℝ := ![c0 * M 0, ck * M k]
  let u : Fin 2 → ℝ := ![1, 1]
  have hW : ∑ i : Fin 2, w i = k := by simp [w, Fin.sum_univ_two]; omega
  have ham := amgm_circuit_nonneg (w := w) (c := c) (u := u) (B := b * M j) (v := 1)
    (fun i => by fin_cases i <;> simp [w] <;> omega)
    (by omega)
    (fun i => by
      fin_cases i
      · simp only [c]; exact mul_nonneg hc0 hM0
      · simp only [c]; exact mul_nonneg hck hMk)
    (fun i => by fin_cases i <;> simp [u])
    (mul_nonneg hb hMj)
    (by simp [u, Fin.prod_univ_two])
    (by
      rw [hW, Fin.prod_univ_two, Fin.prod_univ_two]
      simp only [w, c, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc (b * M j) ^ k * (((k - j : ℕ) : ℝ) ^ (k - j) * (j : ℝ) ^ j)
          = (b ^ k * ((k - j : ℕ) : ℝ) ^ (k - j) * (j : ℝ) ^ j) * M j ^ k := by
            rw [mul_pow]; ring
        _ ≤ ((k : ℝ) ^ k * c0 ^ (k - j) * ck ^ j) * (M 0 ^ (k - j) * M k ^ j) :=
          mul_le_mul hamgm hmom_le (pow_nonneg hMj k) (by positivity)
        _ = (k : ℝ) ^ k * ((c0 * M 0) ^ (k - j) * (ck * M k) ^ j) := by
          rw [mul_pow, mul_pow]; ring)
  have hsum : ∑ i : Fin 2, c i * u i = c0 * M 0 + ck * M k := by
    simp [c, u, Fin.sum_univ_two]
  rw [hsum, abs_one, mul_one] at ham
  linarith

/-- H3b (KNT 2021 part 1: bare SONC atoms of arbitrary degree `k ≥ 2`):
`L(c0 + ck * X^k - b * X^j) ≥ 0` for every `0 < j < k` satisfying the AM-GM threshold. -/
theorem kntFunctional_nonneg_on_all_sonc_atoms {j k : ℕ} (hj : 0 < j) (hjk : j < k)
    {c0 ck b : ℝ} (hc0 : 0 ≤ c0) (hck : 0 ≤ ck) (hb : 0 ≤ b)
    (hamgm : b ^ k * ((k - j : ℕ) : ℝ) ^ (k - j) * (j : ℝ) ^ j ≤
      (k : ℝ) ^ k * c0 ^ (k - j) * ck ^ j) :
    0 ≤ c0 * kntMoment 0 + ck * kntMoment k - b * kntMoment j := by
  have hk2 : 2 ≤ k := by omega
  have hvk : kntMoment k = (1 / 2 : ℝ) ^ k := by
    cases k with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ m => rfl
  have hmom0_nn : 0 ≤ kntMoment 0 := by show (0 : ℝ) ≤ 25 / 18; norm_num
  have hmomk_nn : 0 ≤ kntMoment k := by rw [hvk]; positivity
  have hmomj_nn : 0 ≤ kntMoment j := by
    cases j with
    | zero => omega
    | succ n =>
      cases n with
      | zero => show (0 : ℝ) ≤ 5 / 9; norm_num
      | succ m => simp [kntMoment]
  refine moment_nonneg_on_sonc_atom hj hjk hc0 hck hb hmom0_nn hmomk_nn hmomj_nn ?_ hamgm
  rw [hvk]
  by_cases hj1 : j = 1
  · subst hj1
    simp only [kntMoment, pow_one]
    have hstep : (5 / 9 : ℝ) ^ k = (10 / 9 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    rw [hstep]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hksub : k = (k - 1) + 1 := by omega
    have hm1 : 1 ≤ k - 1 := by omega
    have h54 : (10 / 9 : ℝ) ≤ (5 / 4 : ℝ) ^ (k - 1) := by
      calc (10 / 9 : ℝ) ≤ (5 / 4 : ℝ) ^ 1 := by norm_num
        _ ≤ (5 / 4 : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) hm1
    have h25 : (25 / 18 : ℝ) ^ (k - 1) = (10 / 9 : ℝ) ^ (k - 1) * (5 / 4 : ℝ) ^ (k - 1) := by
      rw [← mul_pow]; norm_num
    calc (10 / 9 : ℝ) ^ k = (10 / 9 : ℝ) ^ ((k - 1) + 1) := by rw [← hksub]
      _ = (10 / 9 : ℝ) ^ (k - 1) * (10 / 9 : ℝ) := pow_succ _ _
      _ ≤ (10 / 9 : ℝ) ^ (k - 1) * (5 / 4 : ℝ) ^ (k - 1) :=
        mul_le_mul_of_nonneg_left h54 (by positivity)
      _ = (25 / 18 : ℝ) ^ (k - 1) := h25.symm
  · have hj2 : 2 ≤ j := by omega
    have hvj : kntMoment j = (1 / 2 : ℝ) ^ j := by
      cases j with
      | zero => omega
      | succ n =>
        cases n with
        | zero => omega
        | succ m => rfl
    rw [hvj]
    have hv0 : (1 : ℝ) ≤ kntMoment 0 ^ (k - j) := by
      simp only [kntMoment]
      exact one_le_pow₀ (by norm_num)
    calc ((1 / 2 : ℝ) ^ j) ^ k = 1 * ((1 / 2 : ℝ) ^ k) ^ j := by
          rw [one_mul, ← pow_mul, ← pow_mul, mul_comm]
      _ ≤ kntMoment 0 ^ (k - j) * ((1 / 2 : ℝ) ^ k) ^ j :=
          mul_le_mul_of_nonneg_right hv0 (by positivity)

/-- H3b (KNT 2021 part 2: `X`-weighted SONC atoms on `[0, 1]`):
`L(X * (c0 + ck * X^k - b * X^j)) ≥ 0` for every `0 < j < k` (`k ≥ 2`). -/
theorem kntFunctional_nonneg_on_X_mul_sonc_atoms {j k : ℕ} (hj : 0 < j) (hjk : j < k)
    {c0 ck b : ℝ} (hc0 : 0 ≤ c0) (hck : 0 ≤ ck) (hb : 0 ≤ b)
    (hamgm : b ^ k * ((k - j : ℕ) : ℝ) ^ (k - j) * (j : ℝ) ^ j ≤
      (k : ℝ) ^ k * c0 ^ (k - j) * ck ^ j) :
    0 ≤ c0 * kntMoment 1 + ck * kntMoment (k + 1) - b * kntMoment (j + 1) := by
  let M : ℕ → ℝ := fun n => kntMoment (n + 1)
  have hM0 : M 0 = 5 / 9 := rfl
  have hMk : M k = (1 / 2 : ℝ) ^ (k + 1) := by
    cases k with
    | zero => omega
    | succ n => rfl
  have hMj : M j = (1 / 2 : ℝ) ^ (j + 1) := by
    cases j with
    | zero => omega
    | succ n => rfl
  have hM0_nn : 0 ≤ M 0 := by rw [hM0]; norm_num
  have hMk_nn : 0 ≤ M k := by rw [hMk]; positivity
  have hMj_nn : 0 ≤ M j := by rw [hMj]; positivity
  change 0 ≤ c0 * M 0 + ck * M k - b * M j
  refine moment_nonneg_on_sonc_atom hj hjk hc0 hck hb hM0_nn hMk_nn hMj_nn ?_ hamgm
  rw [hM0, hMk, hMj]
  have h59 : (1 / 2 : ℝ) ^ (k - j) ≤ (5 / 9 : ℝ) ^ (k - j) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) (k - j)
  have hexp : (j + 1) * k = (k - j) + (k + 1) * j := by
    have : j ≤ k := le_of_lt hjk
    zify [this]
    ring
  calc ((1 / 2 : ℝ) ^ (j + 1)) ^ k
      = (1 / 2 : ℝ) ^ ((j + 1) * k) := (pow_mul _ _ _).symm
    _ = (1 / 2 : ℝ) ^ ((k - j) + (k + 1) * j) := by rw [hexp]
    _ = (1 / 2 : ℝ) ^ (k - j) * ((1 / 2 : ℝ) ^ (k + 1)) ^ j := by rw [pow_add, pow_mul]
    _ ≤ (5 / 9 : ℝ) ^ (k - j) * ((1 / 2 : ℝ) ^ (k + 1)) ^ j :=
        mul_le_mul_of_nonneg_right h59 (by positivity)

/-- H3b (KNT 2021 part 3: `(1 - X)`-weighted SONC atoms on `[0, 1]`):
`L((1 - X) * (c0 + ck * X^k - b * X^j)) ≥ 0` for every `0 < j < k` (`k ≥ 2`). -/
theorem kntFunctional_nonneg_on_one_sub_X_mul_sonc_atoms {j k : ℕ} (hj : 0 < j) (hjk : j < k)
    {c0 ck b : ℝ} (hc0 : 0 ≤ c0) (hck : 0 ≤ ck) (hb : 0 ≤ b)
    (hamgm : b ^ k * ((k - j : ℕ) : ℝ) ^ (k - j) * (j : ℝ) ^ j ≤
      (k : ℝ) ^ k * c0 ^ (k - j) * ck ^ j) :
    0 ≤ c0 * (kntMoment 0 - kntMoment 1) +
        ck * (kntMoment k - kntMoment (k + 1)) -
        b * (kntMoment j - kntMoment (j + 1)) := by
  let M : ℕ → ℝ := fun n => kntMoment n - kntMoment (n + 1)
  have hk2 : 2 ≤ k := by omega
  have hM0 : M 0 = 5 / 6 := by
    change (25 / 18 : ℝ) - 5 / 9 = 5 / 6
    norm_num
  have hM1 : M 1 = 11 / 36 := by
    change (5 / 9 : ℝ) - (1 / 2 : ℝ) ^ 2 = 11 / 36
    norm_num
  have hMk : M k = (1 / 2 : ℝ) ^ (k + 1) := by
    have hk_eq : kntMoment k = (1 / 2 : ℝ) ^ k := by
      cases k with
      | zero => omega
      | succ n =>
        cases n with
        | zero => omega
        | succ m => rfl
    have hk1_eq : kntMoment (k + 1) = (1 / 2 : ℝ) ^ (k + 1) := by
      cases k with
      | zero => omega
      | succ n => rfl
    change kntMoment k - kntMoment (k + 1) = (1 / 2 : ℝ) ^ (k + 1)
    rw [hk_eq, hk1_eq, pow_succ]
    ring
  have hM0_nn : 0 ≤ M 0 := by rw [hM0]; norm_num
  have hMk_nn : 0 ≤ M k := by rw [hMk]; positivity
  have hMj_nn : 0 ≤ M j := by
    by_cases hj1 : j = 1
    · subst hj1; rw [hM1]; norm_num
    · have hj2 : 2 ≤ j := by omega
      have hj_eq : kntMoment j = (1 / 2 : ℝ) ^ j := by
        cases j with
        | zero => omega
        | succ n =>
          cases n with
          | zero => omega
          | succ m => rfl
      have hj1_eq : kntMoment (j + 1) = (1 / 2 : ℝ) ^ (j + 1) := by
        cases j with
        | zero => omega
        | succ n => rfl
      change 0 ≤ kntMoment j - kntMoment (j + 1)
      rw [hj_eq, hj1_eq, pow_succ]
      have hpow : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
      linarith
  change 0 ≤ c0 * M 0 + ck * M k - b * M j
  refine moment_nonneg_on_sonc_atom hj hjk hc0 hck hb hM0_nn hMk_nn hMj_nn ?_ hamgm
  rw [hM0, hMk]
  by_cases hj1 : j = 1
  · subst hj1
    rw [hM1, pow_one]
    have hstep : (11 / 36 : ℝ) ^ k = (11 / 18 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    have hstep2 : (5 / 6 : ℝ) ^ (k - 1) * (1 / 2 : ℝ) ^ (k + 1) =
        ((5 / 6 : ℝ) ^ (k - 1) * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ k := by
      rw [pow_succ]; ring
    rw [hstep, hstep2]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hksub : k = (k - 1) + 1 := by omega
    have hm1 : 1 ≤ k - 1 := by omega
    have hratio : (11 / 9 : ℝ) ≤ (15 / 11 : ℝ) ^ (k - 1) := by
      calc (11 / 9 : ℝ) ≤ (15 / 11 : ℝ) ^ 1 := by norm_num
        _ ≤ (15 / 11 : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) hm1
    have hmul : (11 / 18 : ℝ) ^ (k - 1) * (11 / 9 : ℝ) ≤ (5 / 6 : ℝ) ^ (k - 1) := by
      have h56 : (5 / 6 : ℝ) ^ (k - 1) = (11 / 18 : ℝ) ^ (k - 1) * (15 / 11 : ℝ) ^ (k - 1) := by
        rw [← mul_pow]; norm_num
      rw [h56]
      exact mul_le_mul_of_nonneg_left hratio (by positivity)
    calc (11 / 18 : ℝ) ^ k
        = (11 / 18 : ℝ) ^ ((k - 1) + 1) := by rw [← hksub]
      _ = ((11 / 18 : ℝ) ^ (k - 1) * (11 / 9 : ℝ)) * (1 / 2 : ℝ) := by rw [pow_succ]; ring
      _ ≤ (5 / 6 : ℝ) ^ (k - 1) * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hmul (by norm_num)
  · have hj2 : 2 ≤ j := by omega
    have hMj : M j = (1 / 2 : ℝ) ^ (j + 1) := by
      have hj_eq : kntMoment j = (1 / 2 : ℝ) ^ j := by
        cases j with
        | zero => omega
        | succ n =>
          cases n with
          | zero => omega
          | succ m => rfl
      have hj1_eq : kntMoment (j + 1) = (1 / 2 : ℝ) ^ (j + 1) := by
        cases j with
        | zero => omega
        | succ n => rfl
      change kntMoment j - kntMoment (j + 1) = (1 / 2 : ℝ) ^ (j + 1)
      rw [hj_eq, hj1_eq, pow_succ]
      ring
    rw [hMj]
    have h56 : (1 / 2 : ℝ) ^ (k - j) ≤ (5 / 6 : ℝ) ^ (k - j) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) (k - j)
    have hexp : (j + 1) * k = (k - j) + (k + 1) * j := by
      have : j ≤ k := le_of_lt hjk
      zify [this]
      ring
    calc ((1 / 2 : ℝ) ^ (j + 1)) ^ k
        = (1 / 2 : ℝ) ^ ((j + 1) * k) := (pow_mul _ _ _).symm
      _ = (1 / 2 : ℝ) ^ ((k - j) + (k + 1) * j) := by rw [hexp]
      _ = (1 / 2 : ℝ) ^ (k - j) * ((1 / 2 : ℝ) ^ (k + 1)) ^ j := by rw [pow_add, pow_mul]
      _ ≤ (5 / 6 : ℝ) ^ (k - j) * ((1 / 2 : ℝ) ^ (k + 1)) ^ j :=
          mul_le_mul_of_nonneg_right h56 (by positivity)

private lemma moment_nonneg_on_shifted_sonc_atom {M : ℕ → ℝ} {a j b : ℕ}
    (haj : a < j) (hjb : j < b) {ca cb d : ℝ}
    (hca : 0 ≤ ca) (hcb : 0 ≤ cb) (hd : 0 ≤ d)
    (hMa : 0 ≤ M a) (hMb : 0 ≤ M b) (hMj : 0 ≤ M j)
    (hmom_le : M j ^ (b - a) ≤ M a ^ (b - j) * M b ^ (j - a))
    (hamgm : d ^ (b - a) * ((b - j : ℕ) : ℝ) ^ (b - j) * ((j - a : ℕ) : ℝ) ^ (j - a) ≤
      ((b - a : ℕ) : ℝ) ^ (b - a) * ca ^ (b - j) * cb ^ (j - a)) :
    0 ≤ ca * M a + cb * M b - d * M j := by
  let w : Fin 2 → ℕ := ![b - j, j - a]
  let c : Fin 2 → ℝ := ![ca * M a, cb * M b]
  let u : Fin 2 → ℝ := ![1, 1]
  have hW : ∑ i : Fin 2, w i = b - a := by simp [w, Fin.sum_univ_two]; omega
  have ham := amgm_circuit_nonneg (w := w) (c := c) (u := u) (B := d * M j) (v := 1)
    (fun i => by fin_cases i <;> simp [w] <;> omega)
    (by omega)
    (fun i => by
      fin_cases i
      · simp only [c]; exact mul_nonneg hca hMa
      · simp only [c]; exact mul_nonneg hcb hMb)
    (fun i => by fin_cases i <;> simp [u])
    (mul_nonneg hd hMj)
    (by simp [u, Fin.prod_univ_two])
    (by
      rw [hW, Fin.prod_univ_two, Fin.prod_univ_two]
      simp only [w, c, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc (d * M j) ^ (b - a) * (((b - j : ℕ) : ℝ) ^ (b - j) * ((j - a : ℕ) : ℝ) ^ (j - a))
          = (d ^ (b - a) * ((b - j : ℕ) : ℝ) ^ (b - j) * ((j - a : ℕ) : ℝ) ^ (j - a)) *
              M j ^ (b - a) := by rw [mul_pow]; ring
        _ ≤ (((b - a : ℕ) : ℝ) ^ (b - a) * ca ^ (b - j) * cb ^ (j - a)) *
            (M a ^ (b - j) * M b ^ (j - a)) :=
          mul_le_mul hamgm hmom_le (pow_nonneg hMj _) (by positivity)
        _ = ((b - a : ℕ) : ℝ) ^ (b - a) * ((ca * M a) ^ (b - j) * (cb * M b) ^ (j - a)) := by
          rw [mul_pow, mul_pow]; ring)
  have hsum : ∑ i : Fin 2, c i * u i = ca * M a + cb * M b := by
    simp [c, u, Fin.sum_univ_two]
  rw [hsum, abs_one, mul_one] at ham
  linarith

/-- Arbitrary-support univariate SONC circuit polynomial `ca * X^a + cb * X^b - d * X^j`
with `0 ≤ a < j < b`, `ca, cb, d ≥ 0`, and cleared AM-GM threshold
`d^(b - a) * (b - j)^(b - j) * (j - a)^(j - a) ≤ (b - a)^(b - a) * ca^(b - j) * cb^(j - a)`. -/
def IsUnivariateSoncCircuit (p : Polynomial ℝ) : Prop :=
  (∃ (c : ℝ) (a : ℕ), 0 ≤ c ∧ p = Polynomial.C c * Polynomial.X ^ a) ∨
  (∃ (a j b : ℕ) (ca cb d : ℝ),
    a < j ∧ j < b ∧ 0 ≤ ca ∧ 0 ≤ cb ∧ 0 ≤ d ∧
    d ^ (b - a) * ((b - j : ℕ) : ℝ) ^ (b - j) * ((j - a : ℕ) : ℝ) ^ (j - a) ≤
      ((b - a : ℕ) : ℝ) ^ (b - a) * ca ^ (b - j) * cb ^ (j - a) ∧
    p = Polynomial.C ca * Polynomial.X ^ a + Polynomial.C cb * Polynomial.X ^ b -
      Polynomial.C d * Polynomial.X ^ j)

/-- Generator of the degree-1 `[0, 1]`-constrained univariate SONC cone
`S_0 + X * S_1 + (1 - X) * S_2` (bare circuits/monomials, `X`-weighted, or `(1 - X)`-weighted). -/
def KntConstrainedSoncGen (g : Polynomial ℝ) : Prop :=
  IsUnivariateSoncCircuit g ∨
  (∃ q, IsUnivariateSoncCircuit q ∧ g = Polynomial.X * q) ∨
  (∃ q, IsUnivariateSoncCircuit q ∧ g = (1 - Polynomial.X) * q)

lemma kntFunctional_nonneg_of_circuit {q : Polynomial ℝ} (hq : IsUnivariateSoncCircuit q) :
    0 ≤ kntFunctional q := by
  rcases hq with ⟨c, a, hc, rfl⟩ | ⟨a, j, b, ca, cb, d, haj, hjb, hca, hcb, hd, hamgm, rfl⟩
  · rw [kntFunctional_C_mul_X_pow]
    exact mul_nonneg hc (kntMoment_nonneg a)
  · rw [kntFunctional_sub, kntFunctional_add,
        kntFunctional_C_mul_X_pow, kntFunctional_C_mul_X_pow, kntFunctional_C_mul_X_pow]
    by_cases ha0 : a = 0
    · subst ha0
      simpa only [Nat.sub_zero] using
        kntFunctional_nonneg_on_all_sonc_atoms haj hjb hca hcb hd (by simpa only [Nat.sub_zero] using hamgm)
    · have hj2 : 2 ≤ j := by omega
      have hb2 : 2 ≤ b := by omega
      refine moment_nonneg_on_shifted_sonc_atom haj hjb hca hcb hd
        (kntMoment_nonneg a) (kntMoment_nonneg b) (kntMoment_nonneg j) ?_ hamgm
      rw [kntMoment_eq_half_pow hj2, kntMoment_eq_half_pow hb2]
      have ha_ge : (1 / 2 : ℝ) ^ a ≤ kntMoment a := kntMoment_ge_half_pow a
      have hexp : j * (b - a) = a * (b - j) + b * (j - a) := by
        have h1 : a ≤ j := le_of_lt haj
        have h2 : j ≤ b := le_of_lt hjb
        have h3 : a ≤ b := le_trans h1 h2
        zify [h1, h2, h3]
        ring
      calc ((1 / 2 : ℝ) ^ j) ^ (b - a)
          = (1 / 2 : ℝ) ^ (j * (b - a)) := (pow_mul _ _ _).symm
        _ = (1 / 2 : ℝ) ^ (a * (b - j) + b * (j - a)) := by rw [hexp]
        _ = ((1 / 2 : ℝ) ^ a) ^ (b - j) * ((1 / 2 : ℝ) ^ b) ^ (j - a) := by
            rw [pow_add, pow_mul, pow_mul]
        _ ≤ kntMoment a ^ (b - j) * ((1 / 2 : ℝ) ^ b) ^ (j - a) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha_ge _) (by positivity)

lemma kntFunctional_nonneg_of_X_mul_circuit {q : Polynomial ℝ} (hq : IsUnivariateSoncCircuit q) :
    0 ≤ kntFunctional (Polynomial.X * q) := by
  have hmulX : ∀ (c : ℝ) (n : ℕ),
      Polynomial.X * (Polynomial.C c * Polynomial.X ^ n) =
        Polynomial.C c * Polynomial.X ^ (n + 1) := by
    intro c n; rw [pow_succ]; ring
  rcases hq with ⟨c, a, hc, rfl⟩ | ⟨a, j, b, ca, cb, d, haj, hjb, hca, hcb, hd, hamgm, rfl⟩
  · rw [hmulX, kntFunctional_C_mul_X_pow]
    exact mul_nonneg hc (kntMoment_nonneg (a + 1))
  · have hrew :
        Polynomial.X * (Polynomial.C ca * Polynomial.X ^ a + Polynomial.C cb * Polynomial.X ^ b -
          Polynomial.C d * Polynomial.X ^ j) =
        Polynomial.C ca * Polynomial.X ^ (a + 1) + Polynomial.C cb * Polynomial.X ^ (b + 1) -
          Polynomial.C d * Polynomial.X ^ (j + 1) := by
      rw [mul_sub, mul_add, hmulX, hmulX, hmulX]
    rw [hrew, kntFunctional_sub, kntFunctional_add,
        kntFunctional_C_mul_X_pow, kntFunctional_C_mul_X_pow, kntFunctional_C_mul_X_pow]
    let M : ℕ → ℝ := fun n => kntMoment (n + 1)
    change 0 ≤ ca * M a + cb * M b - d * M j
    refine moment_nonneg_on_shifted_sonc_atom haj hjb hca hcb hd
      (kntMoment_nonneg (a + 1)) (kntMoment_nonneg (b + 1)) (kntMoment_nonneg (j + 1)) ?_ hamgm
    have hMj : M j = (1 / 2 : ℝ) ^ (j + 1) := kntMoment_eq_half_pow (by omega)
    have hMb : M b = (1 / 2 : ℝ) ^ (b + 1) := kntMoment_eq_half_pow (by omega)
    have hMa : (1 / 2 : ℝ) ^ (a + 1) ≤ M a := kntMoment_ge_half_pow (a + 1)
    rw [hMj, hMb]
    have hexp : (j + 1) * (b - a) = (a + 1) * (b - j) + (b + 1) * (j - a) := by
      have h1 : a ≤ j := le_of_lt haj
      have h2 : j ≤ b := le_of_lt hjb
      have h3 : a ≤ b := le_trans h1 h2
      zify [h1, h2, h3]
      ring
    calc ((1 / 2 : ℝ) ^ (j + 1)) ^ (b - a)
        = (1 / 2 : ℝ) ^ ((j + 1) * (b - a)) := (pow_mul _ _ _).symm
      _ = (1 / 2 : ℝ) ^ ((a + 1) * (b - j) + (b + 1) * (j - a)) := by rw [hexp]
      _ = ((1 / 2 : ℝ) ^ (a + 1)) ^ (b - j) * ((1 / 2 : ℝ) ^ (b + 1)) ^ (j - a) := by
          rw [pow_add, pow_mul, pow_mul]
      _ ≤ M a ^ (b - j) * ((1 / 2 : ℝ) ^ (b + 1)) ^ (j - a) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hMa _) (by positivity)

lemma kntFunctional_nonneg_of_one_sub_X_mul_circuit {q : Polynomial ℝ}
    (hq : IsUnivariateSoncCircuit q) :
    0 ≤ kntFunctional ((1 - Polynomial.X) * q) := by
  have hmul : ∀ (c : ℝ) (n : ℕ),
      (1 - Polynomial.X) * (Polynomial.C c * Polynomial.X ^ n) =
        Polynomial.C c * Polynomial.X ^ n - Polynomial.C c * Polynomial.X ^ (n + 1) := by
    intro c n; rw [pow_succ]; ring
  rcases hq with ⟨c, a, hc, rfl⟩ | ⟨a, j, b, ca, cb, d, haj, hjb, hca, hcb, hd, hamgm, rfl⟩
  · rw [hmul, kntFunctional_sub, kntFunctional_C_mul_X_pow, kntFunctional_C_mul_X_pow]
    have hdiff : 0 ≤ kntMoment a - kntMoment (a + 1) :=
      le_trans (by positivity) (kntMoment_diff_ge_half_pow_succ a)
    nlinarith
  · have hrew :
        (1 - Polynomial.X) * (Polynomial.C ca * Polynomial.X ^ a + Polynomial.C cb * Polynomial.X ^ b -
          Polynomial.C d * Polynomial.X ^ j) =
        (Polynomial.C ca * Polynomial.X ^ a - Polynomial.C ca * Polynomial.X ^ (a + 1)) +
        (Polynomial.C cb * Polynomial.X ^ b - Polynomial.C cb * Polynomial.X ^ (b + 1)) -
        (Polynomial.C d * Polynomial.X ^ j - Polynomial.C d * Polynomial.X ^ (j + 1)) := by
      rw [mul_sub, mul_add, hmul, hmul, hmul]
    rw [hrew, kntFunctional_sub, kntFunctional_add, kntFunctional_sub, kntFunctional_sub,
        kntFunctional_sub, kntFunctional_C_mul_X_pow, kntFunctional_C_mul_X_pow,
        kntFunctional_C_mul_X_pow, kntFunctional_C_mul_X_pow, kntFunctional_C_mul_X_pow,
        kntFunctional_C_mul_X_pow]
    have hlin :
        (ca * kntMoment a - ca * kntMoment (a + 1)) +
        (cb * kntMoment b - cb * kntMoment (b + 1)) -
        (d * kntMoment j - d * kntMoment (j + 1)) =
        ca * (kntMoment a - kntMoment (a + 1)) +
        cb * (kntMoment b - kntMoment (b + 1)) -
        d * (kntMoment j - kntMoment (j + 1)) := by ring
    rw [hlin]
    by_cases ha0 : a = 0
    · subst ha0
      simpa only [Nat.sub_zero] using
        kntFunctional_nonneg_on_one_sub_X_mul_sonc_atoms haj hjb hca hcb hd
          (by simpa only [Nat.sub_zero] using hamgm)
    · let M : ℕ → ℝ := fun n => kntMoment n - kntMoment (n + 1)
      change 0 ≤ ca * M a + cb * M b - d * M j
      have hMa_nn : 0 ≤ M a := le_trans (by positivity) (kntMoment_diff_ge_half_pow_succ a)
      have hMb_nn : 0 ≤ M b := le_trans (by positivity) (kntMoment_diff_ge_half_pow_succ b)
      have hMj_nn : 0 ≤ M j := le_trans (by positivity) (kntMoment_diff_ge_half_pow_succ j)
      refine moment_nonneg_on_shifted_sonc_atom haj hjb hca hcb hd hMa_nn hMb_nn hMj_nn ?_ hamgm
      have hMj : M j = (1 / 2 : ℝ) ^ (j + 1) := kntMoment_diff_eq_half_pow_succ (by omega)
      have hMb : M b = (1 / 2 : ℝ) ^ (b + 1) := kntMoment_diff_eq_half_pow_succ (by omega)
      have hMa : (1 / 2 : ℝ) ^ (a + 1) ≤ M a := kntMoment_diff_ge_half_pow_succ a
      rw [hMj, hMb]
      have hexp : (j + 1) * (b - a) = (a + 1) * (b - j) + (b + 1) * (j - a) := by
        have h1 : a ≤ j := le_of_lt haj
        have h2 : j ≤ b := le_of_lt hjb
        have h3 : a ≤ b := le_trans h1 h2
        zify [h1, h2, h3]
        ring
      calc ((1 / 2 : ℝ) ^ (j + 1)) ^ (b - a)
          = (1 / 2 : ℝ) ^ ((j + 1) * (b - a)) := (pow_mul _ _ _).symm
        _ = (1 / 2 : ℝ) ^ ((a + 1) * (b - j) + (b + 1) * (j - a)) := by rw [hexp]
        _ = ((1 / 2 : ℝ) ^ (a + 1)) ^ (b - j) * ((1 / 2 : ℝ) ^ (b + 1)) ^ (j - a) := by
            rw [pow_add, pow_mul, pow_mul]
        _ ≤ M a ^ (b - j) * ((1 / 2 : ℝ) ^ (b + 1)) ^ (j - a) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hMa _) (by positivity)

/-- H3b (Full KNT 2021 separation theorem on the degree-1 `[0, 1]`-constrained SONC cone):
for ANY finite sum `gs.sum` of bare, `X`-weighted, or `(1 - X)`-weighted univariate SONC
circuits or nonnegative monomials (including arbitrary shifted circuits `0 ≤ a < j < b`),
`kntFunctional gs.sum ≥ 0`, so `(X - 1/2)^4 + 1/1000` is NOT representable in this cone. -/
theorem kntFunctional_nonneg_on_constrained_sonc_cone (gs : List (Polynomial ℝ))
    (hgs : ∀ g ∈ gs, KntConstrainedSoncGen g) :
    0 ≤ kntFunctional gs.sum := by
  rw [kntFunctional_list_sum]
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hg : 0 ≤ kntFunctional g := by
      rcases hgs g (by simp) with h0 | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact kntFunctional_nonneg_of_circuit h0
      · exact kntFunctional_nonneg_of_X_mul_circuit hq
      · exact kntFunctional_nonneg_of_one_sub_X_mul_circuit hq
    exact add_nonneg hg (ih fun x hx => hgs x (by simp [hx]))

theorem quartic_not_in_degree_one_constrained_sonc_cone (gs : List (Polynomial ℝ))
    (hgs : ∀ g ∈ gs, KntConstrainedSoncGen g) :
    gs.sum ≠ (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ 4 + Polynomial.C (1 / 1000 : ℝ) := by
  intro heq
  have hnn := kntFunctional_nonneg_on_constrained_sonc_cone gs hgs
  rw [heq, kntFunctional_neg_on_quartic] at hnn
  norm_num at hnn

end Max.Hypotheses.Sonc.KntConstrainedSonc
