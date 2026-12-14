import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ramified Eisenstein `p`-Adic Valuation Bounds, Composition, and Strict-Disk Dominance

Mechanizes:
1. Unbounded 2-adic powering jump family (`alpha = -(1 + 2^k)`), non-monotonicity
   of `a * n - e * v_p(n)`, and exact soundness of the sparse `(T + 2)`-point
   tail minimum `ramified_log_tail_sparse_min_sound`.
2. Coordinate exponent sum identity `∑_{j < e} ⌈(K - j) / e⌉ = K`, formal
   composition valuation bound `(p - 1)(v_p(m!) + ∑ v_p(k_i)) ≤ (∑ k_i) - 1`,
   outside-disk failure witness, and strict isometry disk first-term dominance
.
-/

namespace Max.Hypotheses.Diophantine.RamifiedEisenstein

open scoped BigOperators

set_option autoImplicit false

/-- H5 counterexample: at `p = 2, e = 2`, `alpha = -9` satisfies
`alpha - 1 = -10` (`v_2(10) = 1`, so `v_pi = 2`) while `alpha^2 - 1 = 80`
(`v_2(80) = 4`, so `v_pi = 8`): the jump is `6 > e * 1 = 2`! -/
theorem padic_pow_jump_counterexample :
    padicValNat 2 10 = 1 ∧ padicValNat 2 80 = 4 ∧ 2 * (4 - 1) > 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, ?_, by omega⟩
  · have h10 : (10 : ℕ) = 2 ^ 1 * 5 := by norm_num
    rw [h10, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]
  · have h80 : (80 : ℕ) = 2 ^ 4 * 5 := by norm_num
    rw [h80, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]

/-- Unbounded 2-adic powering jump family: for every `k >= 2`, `alpha = -(1 + 2^k)`
has `v_2(alpha - 1) = v_2(2 + 2^k) = 1`, yet `2^(k + 1) | (alpha^2 - 1)` (valuation
jump `k`, unboundedly large!). -/
theorem padic_pow_jump_unbounded (k : ℕ) (hk : 2 ≤ k) :
    padicValNat 2 (2 + 2 ^ k) = 1 ∧ 2 ^ (k + 1) ∣ ((1 + 2 ^ k) ^ 2 - 1) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ m =>
      simp only [Nat.succ_sub_one, pow_succ]
      ring
  constructor
  · have hsplit : 2 + 2 ^ k = 2 ^ 1 * (1 + 2 ^ (k - 1)) := by
      rw [hpow, pow_one]
      ring
    have hodd : ¬ (2 ∣ (1 + 2 ^ (k - 1))) := by
      have hdvd : 2 ∣ 2 ^ (k - 1) := dvd_pow_self 2 (by omega)
      omega
    rw [hsplit, padicValNat.mul (by norm_num) (by positivity),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hodd]
  · refine ⟨1 + 2 ^ (k - 1), ?_⟩
    have h1 : (1 + 2 ^ k) ^ 2 = 2 ^ (k + 1) * (1 + 2 ^ (k - 1)) + 1 := by
      calc
        (1 + 2 ^ k) ^ 2 = 1 + 2 * 2 ^ k + 2 ^ k * 2 ^ k := by ring
        _ = 1 + 2 * 2 ^ k + 2 ^ k * (2 * 2 ^ (k - 1)) := by
          congr 1
          nth_rw 2 [hpow]
        _ = (2 ^ k * 2) * (1 + 2 ^ (k - 1)) + 1 := by ring
        _ = 2 ^ (k + 1) * (1 + 2 ^ (k - 1)) + 1 := by rw [pow_succ]
    omega

/-- H5 counterexample: non-monotonicity of `n -> a * n - e * v_p(n)`
inside the strict isometry disk `(p - 1) * a > e`. At `p = 2, e = 2, a = 3`,
`n = 7` has order `21` while `n = 8` drops strictly to `18 < 20`. -/
theorem ramified_log_tail_nonmonotone :
    (3 * 7 - 2 * padicValNat 2 7 : ℤ) = 21 ∧
    (3 * 8 - 2 * padicValNat 2 8 : ℤ) = 18 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · rw [padicValNat.eq_zero_of_not_dvd (by norm_num)]
    norm_num
  · have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
    rw [h8, padicValNat.prime_pow]
    norm_num

/-- Sparse candidate index `k_t = ceil(N / p^t)` bumped by `+1` if `p | k_t`,
so `p ∤ k_t` and `n_t = p^t * k_t` is the smallest integer `>= N` with `v_p(n) = t`. -/
def sparseCandFactor (p N t : ℕ) : ℕ :=
  let q := (N - 1) / p ^ t + 1
  if p ∣ q then q + 1 else q

/-- Pure-elementary helper: for `p >= 2` and `(p - 1) * a > e`, the power-of-`p`
sequence `s -> a * p^s - e * s` is monotone increasing for all `s : ℕ`. -/
lemma ramified_pow_seq_mono {p e a : ℕ} (hp : 2 ≤ p) (hdisk : e < (p - 1) * a) :
    ∀ {s1 s2 : ℕ}, s1 ≤ s2 →
      (a * p ^ s1 : ℤ) - (e * s1 : ℤ) ≤ (a * p ^ s2 : ℤ) - (e * s2 : ℤ) := by
  intro s1 s2 hle
  induction hle with
  | refl => exact le_refl _
  | @step m hm ih =>
    have hpow_ge : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
    have hstep :
        (a * p ^ m : ℤ) - (e * m : ℤ) ≤ (a * p ^ (m + 1) : ℤ) - (e * (m + 1) : ℤ) := by
      have hdiff :
          ((a * p ^ (m + 1) : ℤ) - (e * (m + 1) : ℤ)) - ((a * p ^ m : ℤ) - (e * m : ℤ)) =
          (p ^ m : ℤ) * ((p - 1 : ℤ) * a) - e := by
        rw [pow_succ]
        ring
      have h1 : (1 : ℤ) ≤ (p ^ m : ℤ) := by exact_mod_cast hpow_ge
      have h2 : (e : ℤ) < ((p - 1 : ℤ) * a) := by
        have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
        have hd : (e : ℤ) < ((p - 1 : ℕ) * a : ℕ) := by exact_mod_cast hdisk
        push_cast at hd
        rwa [hp1] at hd
      have h3 : ((p - 1 : ℤ) * a) ≤ (p ^ m : ℤ) * ((p - 1 : ℤ) * a) :=
        le_mul_of_one_le_left (by omega) h1
      linarith
    exact le_trans ih hstep

/-- H5 positive repair: exact soundness of the sparse `(T + 2)`-point
minimum of `a * n - e * v_p(n)` over all `n >= N` inside the strict isometry disk
`(p - 1) * a > e`. Every `n >= N` is bounded below either by `n_t = p^t * sparseCandFactor p N t`
for some `t` with `p^t <= N`, or by the single overflow candidate `p^(T + 1)`. -/
theorem ramified_log_tail_sparse_min_sound {p e a N T : ℕ}
    [Fact p.Prime]
    (hdisk : e < (p - 1) * a)
    (hN : 1 ≤ N)
    (hT_le : p ^ T ≤ N) :
    ∀ n : ℕ, N ≤ n →
      (∃ t : ℕ, t ≤ T ∧ p ^ t ≤ N ∧
        (a * (p ^ t * sparseCandFactor p N t) : ℤ) - (e * t : ℤ) ≤
        (a * n : ℤ) - (e * padicValNat p n : ℤ)) ∨
      ((a * p ^ (T + 1) : ℤ) - (e * (T + 1) : ℤ) ≤
        (a * n : ℤ) - (e * padicValNat p n : ℤ)) := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  intro n hn
  have hn_pos : 0 < n := lt_of_lt_of_le (by omega) hn
  set t := padicValNat p n
  have hdvd_pt : p ^ t ∣ n := pow_padicValNat_dvd
  by_cases ht_le : t ≤ T
  · have hpt_le : p ^ t ≤ N :=
      le_trans (Nat.pow_le_pow_right hp_prime.pos ht_le) hT_le
    left
    refine ⟨t, ht_le, hpt_le, ?_⟩
    rcases hdvd_pt with ⟨k, hk_eq⟩
    have hk_ndvd : ¬ (p ∣ k) := by
      intro hpk
      rcases hpk with ⟨m, rfl⟩
      have hpow_dvd : p ^ (t + 1) ∣ n := by
        refine ⟨m, ?_⟩
        rw [hk_eq, pow_succ]
        ring
      have hle_t : t + 1 ≤ padicValNat p n :=
        (padicValNat_dvd_iff_le (ne_of_gt hn_pos)).mp hpow_dvd
      omega
    have hpt_pos : 0 < p ^ t := pow_pos hp_prime.pos t
    have hq_le_k : (N - 1) / p ^ t + 1 ≤ k := by
      have hmul : N ≤ k * p ^ t := by rw [mul_comm, ← hk_eq]; exact hn
      have hdiv : (N - 1) / p ^ t < k := by
        rw [Nat.div_lt_iff_lt_mul hpt_pos]
        omega
      omega
    have hcand_le_k : sparseCandFactor p N t ≤ k := by
      unfold sparseCandFactor
      dsimp only
      split_ifs with hdivp
      · by_contra hlt
        have heq : (N - 1) / p ^ t + 1 = k := by omega
        rw [heq] at hdivp
        exact hk_ndvd hdivp
      · exact hq_le_k
    have hnt_le_n : p ^ t * sparseCandFactor p N t ≤ n := by
      rw [hk_eq]
      exact Nat.mul_le_mul_left (p ^ t) hcand_le_k
    have hnt_le_nZ : (p ^ t * sparseCandFactor p N t : ℤ) ≤ (n : ℤ) := by
      exact_mod_cast hnt_le_n
    have ha_nn : (0 : ℤ) ≤ (a : ℤ) := by positivity
    have hmulZ : (a : ℤ) * (p ^ t * sparseCandFactor p N t : ℤ) ≤ (a : ℤ) * (n : ℤ) :=
      mul_le_mul_of_nonneg_left hnt_le_nZ ha_nn
    linarith
  · right
    have ht_ge : T + 1 ≤ t := by omega
    have hpt_le_n : p ^ t ≤ n := Nat.le_of_dvd hn_pos hdvd_pt
    have hmono := ramified_pow_seq_mono hp2 hdisk ht_ge
    have hpt_le_nZ : (p ^ t : ℤ) ≤ (n : ℤ) := by exact_mod_cast hpt_le_n
    have ha_nn : (0 : ℤ) ≤ (a : ℤ) := by positivity
    have hmulZ : (a : ℤ) * (p ^ t : ℤ) ≤ (a : ℤ) * (n : ℤ) :=
      mul_le_mul_of_nonneg_left hpt_le_nZ ha_nn
    push_cast at hmono
    linarith

/-! ## Section 2: Eisenstein Coordinate Exponents, Composition Valuation, and Strict Disk -/

/-- Exact coordinate exponent `s_j = ⌈(K - j) / e⌉` for `R / (π^K)` in an Eisenstein extension
of ramification index `e ≥ 1`. -/
def eisensteinCoordExp (e K j : ℕ) : ℕ :=
  if j < K then (K - 1 - j) / e + 1 else 0

/-- H5a (Coordinate exponent sum identity): `∑_{j < e} s_j = K` for every `e ≥ 1` and `K`. -/
theorem eisenstein_coord_exp_sum {e : ℕ} (he : 1 ≤ e) (K : ℕ) :
    ∑ j : Fin e, eisensteinCoordExp e K j = K := by
  induction K with
  | zero =>
    simp [eisensteinCoordExp]
  | succ K ih =>
    let r : Fin e := ⟨K % e, Nat.mod_lt K (by omega)⟩
    have hstep : ∀ j : Fin e,
        eisensteinCoordExp e (K + 1) j =
          eisensteinCoordExp e K j + (if j = r then 1 else 0) := by
      intro j
      unfold eisensteinCoordExp
      by_cases hjlt : (j : ℕ) < K
      · have hjlt' : (j : ℕ) < K + 1 := by omega
        simp only [hjlt, hjlt', ↓reduceIte]
        have hsub : K + 1 - 1 - (j : ℕ) = (K - 1 - (j : ℕ)) + 1 := by omega
        rw [hsub]
        by_cases hjr : j = r
        · have hmod : (j : ℕ) = K % e := congrArg Fin.val hjr
          have hdvd : e ∣ K - (j : ℕ) := by
            have hdiv := Nat.div_add_mod K e
            refine ⟨K / e, ?_⟩
            omega
          obtain ⟨q, hq⟩ := hdvd
          have hq1 : 1 ≤ q := by
            by_contra hq0
            have : q = 0 := by omega
            subst this
            omega
          have h1 : K - 1 - (j : ℕ) = e * (q - 1) + (e - 1) := by
            have : e * q = e * (q - 1) + e := by
              calc e * q = e * ((q - 1) + 1) := by congr 1; omega
                _ = e * (q - 1) + e := by ring
            omega
          have h2 : (K - 1 - (j : ℕ)) + 1 = e * q := by omega
          have hdiv1 : (K - 1 - (j : ℕ)) / e = q - 1 := by
            rw [h1, Nat.mul_add_div (by omega : 0 < e),
              Nat.div_eq_of_lt (by omega : e - 1 < e), add_zero]
          have hdiv2 : ((K - 1 - (j : ℕ)) + 1) / e = q := by
            rw [h2, Nat.mul_div_right _ (by omega : 0 < e)]
          rw [hdiv1, hdiv2]
          simp only [hjr, ↓reduceIte]
          omega
        · have hmod_ne : (j : ℕ) ≠ K % e := fun h => hjr (Fin.ext h)
          have hndvd : ¬ e ∣ (K - (j : ℕ)) := by
            intro hdvd
            obtain ⟨q, hq⟩ := hdvd
            have hK : K = e * q + (j : ℕ) := by omega
            have hrem : K % e = (j : ℕ) := by
              rw [hK, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
            exact hmod_ne hrem.symm
          have hdiv_eq : ((K - 1 - (j : ℕ)) + 1) / e = (K - 1 - (j : ℕ)) / e := by
            have hmod_lt : (K - 1 - (j : ℕ)) % e + 1 < e := by
              have hsub2 : K - (j : ℕ) = (K - 1 - (j : ℕ)) + 1 := by omega
              have hlt := Nat.mod_lt (K - 1 - (j : ℕ)) (by omega : 0 < e)
              by_contra hge
              have heq : (K - 1 - (j : ℕ)) % e = e - 1 := by omega
              have hdvd' : e ∣ (K - 1 - (j : ℕ)) + 1 := by
                have hdm := Nat.div_add_mod (K - 1 - (j : ℕ)) e
                refine ⟨(K - 1 - (j : ℕ)) / e + 1, ?_⟩
                calc (K - 1 - (j : ℕ)) + 1
                    = e * ((K - 1 - (j : ℕ)) / e) + (K - 1 - (j : ℕ)) % e + 1 := by omega
                  _ = e * ((K - 1 - (j : ℕ)) / e) + e := by omega
                  _ = e * ((K - 1 - (j : ℕ)) / e + 1) := by ring
              rw [← hsub2] at hdvd'
              exact hndvd hdvd'
            have hdm := Nat.div_add_mod (K - 1 - (j : ℕ)) e
            have hadd : (K - 1 - (j : ℕ)) + 1 =
                e * ((K - 1 - (j : ℕ)) / e) + ((K - 1 - (j : ℕ)) % e + 1) := by omega
            rw [hadd, Nat.mul_add_div (by omega : 0 < e),
              Nat.div_eq_of_lt hmod_lt, add_zero]
          rw [hdiv_eq]
          simp [hjr]
      · by_cases hjeq : (j : ℕ) = K
        · have hjr : j = r := by
            apply Fin.ext
            show (j : ℕ) = K % e
            rw [hjeq, Nat.mod_eq_of_lt (hjeq ▸ j.isLt)]
          have hrK : (r : ℕ) = K := by rw [← hjr]; exact hjeq
          simp [hjr, hrK]
        · have hjgt : ¬ (j : ℕ) < K + 1 := by omega
          have hjr : j ≠ r := by
            intro h
            have hmod : (j : ℕ) = K % e := congrArg Fin.val h
            have hle : K % e ≤ K := Nat.mod_le K e
            omega
          simp [hjlt, hjgt, hjr]
    calc ∑ j : Fin e, eisensteinCoordExp e (K + 1) j
        = ∑ j : Fin e, (eisensteinCoordExp e K j + (if j = r then 1 else 0)) :=
          Finset.sum_congr rfl fun j _ => hstep j
      _ = (∑ j : Fin e, eisensteinCoordExp e K j) + ∑ j : Fin e, (if j = r then 1 else 0) :=
          Finset.sum_add_distrib
      _ = K + 1 := by simp [ih]

/-- Elementary Bernoulli inequality `1 + (p - 1) * k ≤ p ^ k` for `p ≥ 1`. -/
lemma prime_pow_ge_linear {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    1 + (p - 1) * k ≤ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : (1 + (p - 1) * k) * p ≤ p ^ k * p := Nat.mul_le_mul_right p ih
    have hexp : 1 + (p - 1) * (k + 1) ≤ (1 + (p - 1) * k) * p := by
      let d := p - 1
      have hp_eq : p = d + 1 := by omega
      change 1 + d * (k + 1) ≤ (1 + d * k) * p
      rw [hp_eq]
      calc 1 + d * (k + 1) ≤ 1 + d * (k + 1) + d * d * k := Nat.le_add_right _ _
        _ = (1 + d * k) * (d + 1) := by ring
    rw [pow_succ]
    exact le_trans hexp hmul

/-- Elementary `p`-adic valuation upper bound: `(p - 1) * v_p(n) ≤ n - 1` for `n ≥ 1`. -/
theorem padicValNat_mul_pred_le {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) :
    (p - 1) * padicValNat p n ≤ n - 1 := by
  have hp : 1 ≤ p := le_of_lt (Fact.out : p.Prime).one_lt
  have hdvd : p ^ padicValNat p n ∣ n := pow_padicValNat_dvd
  have hle : p ^ padicValNat p n ≤ n := Nat.le_of_dvd (by omega) hdvd
  have hlin := prime_pow_ge_linear hp (padicValNat p n)
  omega

/-- Legendre factorial valuation bound: `(p - 1) * v_p(m!) ≤ m - 1` for `m ≥ 1`. -/
theorem padicValNat_factorial_mul_pred_le {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    (p - 1) * padicValNat p m.factorial ≤ m - 1 := by
  have hleg := sub_one_mul_padicValNat_factorial (p := p) m
  have hdig_pos : 1 ≤ (p.digits m).sum := by
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    have hne : p.digits m ≠ [] := by
      intro hnil
      have h0 := Nat.ofDigits_digits p m
      rw [hnil] at h0
      simp at h0
      omega
    have hlast_ne : (p.digits m).getLast hne ≠ 0 :=
      Nat.getLast_digit_ne_zero p (by omega : m ≠ 0)
    have hmem : (p.digits m).getLast hne ∈ p.digits m := List.getLast_mem hne
    have hle : (p.digits m).getLast hne ≤ (p.digits m).sum := List.le_sum_of_mem hmem
    omega
  omega

/-- H5b (Formal-composition total-degree valuation theorem): for any prime `p`, `m ≥ 1`, and
tuple `k : Fin m → ℕ` with `k_i ≥ 1`,
`(p - 1) * (v_p(m!) + ∑_i v_p(k_i)) ≤ (∑_i k_i) - 1`. -/
theorem formal_composition_valuation_bound {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (k : Fin m → ℕ) (hk : ∀ i, 1 ≤ k i) :
    (p - 1) * (padicValNat p m.factorial + ∑ i : Fin m, padicValNat p (k i)) ≤
      (∑ i : Fin m, k i) - 1 := by
  have hfac := padicValNat_factorial_mul_pred_le (p := p) hm
  have hsum : (p - 1) * (∑ i : Fin m, padicValNat p (k i)) ≤ (∑ i : Fin m, k i) - m := by
    have h1 :
        ∑ i : Fin m, ((p - 1) * padicValNat p (k i) + 1) ≤ ∑ i : Fin m, k i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := padicValNat_mul_pred_le (p := p) (hk i)
      have hki := hk i
      omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have htotal_ge : m ≤ ∑ i : Fin m, k i := by
    calc m = ∑ _i : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, k i := Finset.sum_le_sum fun i _ => hk i
  rw [mul_add]
  omega

/-- H5c (Failure of first-term valuation dominance outside the strict isometry disk):
at `p = 2, e = 4, a = 1`, `val(4) = -4 < -2 = val(2) < 1 = val(1)`. -/
theorem outside_disk_sparse_tail_failure :
    let val : ℕ → ℤ := fun n => (1 : ℤ) * n - 4 * (padicValNat 2 n : ℤ)
    val 4 < val 2 ∧ val 2 < val 1 ∧ val 4 = -4 := by
  have h1 : padicValNat 2 1 = 0 := by simp
  have h2 : padicValNat 2 2 = 1 := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hpow := padicValNat.prime_pow (p := 2) 1
    simpa only [pow_one] using hpow
  have h4 : padicValNat 2 4 = 2 := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [this]
    exact padicValNat.prime_pow (p := 2) 2
  dsimp only
  rw [h1, h2, h4]
  norm_num

/-- H5c (Positive strict isometry disk dominance repair): for ANY prime `p`,
ramification index `e ≥ 1`, and valuation `a` strictly inside the strict isometry disk
`(p - 1) * a > e`, every `n ≥ 2` satisfies `a * n - e * v_p(n) > a`. -/
theorem strict_disk_first_term_dominance {p e a n : ℕ} [Fact p.Prime]
    (hdisk : e < (p - 1) * a) (hn : 2 ≤ n) :
    (a : ℤ) < (a : ℤ) * n - (e : ℤ) * (padicValNat p n : ℤ) := by
  have hp : 1 ≤ p - 1 := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hv := padicValNat_mul_pred_le (p := p) (n := n) (by omega)
  have hkey :
      (p - 1 : ℤ) * ((a : ℤ) * n - (e : ℤ) * (padicValNat p n : ℤ) - (a : ℤ)) ≥ (n - 1 : ℤ) := by
    have h1 : ((e + 1 : ℕ) : ℤ) ≤ ((p - 1 : ℕ) : ℤ) * (a : ℤ) := by
      exact_mod_cast (Nat.succ_le_of_lt hdisk)
    have h2 : ((p - 1 : ℕ) : ℤ) * (padicValNat p n : ℤ) ≤ (n - 1 : ℤ) := by
      have : (p - 1) * padicValNat p n ≤ n - 1 := hv
      omega
    have hn1 : (0 : ℤ) ≤ (n - 1 : ℤ) := by omega
    have he0 : (0 : ℤ) ≤ (e : ℤ) := by positivity
    have hstep1 :
        ((n - 1 : ℤ)) * (((p - 1 : ℕ) : ℤ) * (a : ℤ)) ≥ (n - 1 : ℤ) * ((e : ℤ) + 1) := by
      have : ((e : ℤ) + 1) ≤ ((p - 1 : ℕ) : ℤ) * (a : ℤ) := by
        simpa [Nat.cast_add, Nat.cast_one] using h1
      exact mul_le_mul_of_nonneg_left this hn1
    have hstep2 :
        (e : ℤ) * (((p - 1 : ℕ) : ℤ) * (padicValNat p n : ℤ)) ≤ (e : ℤ) * (n - 1 : ℤ) :=
      mul_le_mul_of_nonneg_left h2 he0
    have hcast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    rw [hcast] at hstep1 hstep2
    nlinarith
  have hpos : (0 : ℤ) < (p - 1 : ℤ) * ((a : ℤ) * n - (e : ℤ) * (padicValNat p n : ℤ) - (a : ℤ)) := by
    linarith
  have hpz : (0 : ℤ) < (p : ℤ) - 1 := by omega
  nlinarith

end Max.Hypotheses.Diophantine.RamifiedEisenstein
