import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `Complex`-Free Soundness for Cleared Integer Bernstein Conversion, Positive-Scaled Signed-PRS Tarski Queries, and Root-Sign-Sum Localization

Completely `Complex`-free, spectral-free, `sorry`-free, `native_decide`-free Lean 4
proofs of the **mathematical specifications** underlying the Tier-1 `#![no_std]`
real-root sign oracle kernels in `crates/max-arith/src/root_oracle.rs`:

1. **Unnormalized Cleared Integer Bernstein Conversion `(B1)` / `(B3)`:**
   - `bernsteinRow_exact_identity`: proves over ANY `CommRing R` the division-free
     identity `∑_{j=0}^n C_j u^j (1 - u)^(n - j) = ∑_{k=0}^n c_k (a + (b - a) u)^k q^(n - k)`.
   - `cleared_sum_eq_pow_mul_eval`: proves over ANY `Field K` with `p.natDegree ≤ n`
     and `q ≠ 0` that `∑_{k=0}^n p.coeff k * x^k * q^(n - k) = q^n * p.eval (x / q)`.
   - `bernstein_open_pos_sound` and `bernstein_closed_pos_sound`: prove over ANY
     linearly ordered field `K` (for `p.natDegree ≤ n`, `q > 0`, `a < b`) that
     `∀ j, 0 ≤ C j` with `∃ j, 0 < C j` certifies strict positivity on the OPEN
     interval `(a/q, b/q)`, while adding `0 < C 0` and `0 < C n` certifies strict
     positivity on the CLOSED interval `[a/q, b/q]`.
2. **Full `Complex`-Free Positive-Scaled Signed-PRS Sturm-Tarski Theorem over `ℝ` (`(S1)`-`(S4)`):**
   - `signed_prs_tarski_sound`: for ANY monic `m : ℝ[X]`, `p : ℝ[X]`, `a < b`,
     `m.eval a ≠ 0`, `m.eval b ≠ 0`, `c > 0`, and ANY positive-scaled signed PRS
     `Ps = [P_0, ..., P_k]` satisfying `(S2)`-`(S4)` (covering non-squarefree `m`,
     even-multiplicity roots, nonconstant terminal common factor `P_k`, zero seed
     `len = 1`, and endpoint zeros of intermediate `P_i`), proves:
     `signVariations (Ps.map (eval a)) - signVariations (Ps.map (eval b)) =
       ∑ α ∈ distinctRealRootsIn m a b, realSign (p.eval α)`.
   - `isolated_root_sign_of_signed_prs`: combines a root-count query `== 1` with
     a sign query to certify existence and uniqueness of `α ∈ (a, b)` with
     `m.eval α = 0` together with the exact sign (`> 0`, `= 0`, or `< 0`) of
     `p.eval α`.
3. **Root-Sign-Sum Localization Identity `(H7)`:**
   - `localized_sign_sum_identity`: proves over `ℝ` that for `κ(T) = (q T - a)(b - q T)`
     (`q > 0`, `a < b`, `m.eval (a/q) ≠ 0`, `m.eval (b/q) ≠ 0`),
     `2 * localSignSum m p (a/q) (b/q) = globalSignSum m p + globalSignSum m (p * κ)`.

**Scope of Formal Guarantees (Explicit Boundaries):**
- These theorems certify the mathematical Bernstein, signed-PRS, and root-sign-sum
  identities from mathematical hypotheses. Because `proofs/capture.toml` registers
  `max-arith-direct` in `check_only` mode, the Aeneas refinement theorems linking
  Rust acceptance verdicts in `crates/max-arith/src/root_oracle.rs` to these
  mathematical premises are deferred follow-up work.
- `localized_sign_sum_identity` proves the algebraic localization identity on
  distinct-real-root sign sums (`globalSignSum` / `localSignSum`). Connecting it
  to the four matrix congruence inertias checked by `verify_hermite_localized_sign_4x4`
  additionally requires formalizing the Hermite-Sylvester theorem identifying
  `sig(H_m(g)) = globalSignSum m g`, which is also deferred follow-up work.
-/

namespace Max.Arithmetic.BernsteinAndSignedPrsSoundness

open Polynomial Set Finset
open scoped BigOperators

/-! ## Section 1: Unnormalized Cleared Integer Bernstein Conversion `(B1)` / `(B3)` -/

/-- One step recurrence `(B3)`: given row `k - 1` coefficients `prev`,
produces row `k` coefficients `F_{k,j} = a * F_{k-1,j} + b * F_{k-1,j-1} + c * q^k * choose(k, j)`. -/
def bernsteinStep {R : Type*} [CommRing R] (a b q_pow_c : R) (k : ℕ) (prev : ℕ → R) : ℕ → R :=
  fun j =>
    (if j < k then a * prev j else 0) +
    (if 0 < j then b * prev (j - 1) else 0) +
    q_pow_c * (Nat.choose k j : R)

/-- Unnormalized cleared Bernstein row after `k` steps of `(B3)` for coefficients `c : ℕ → R`
of a degree-`n` polynomial. -/
def bernsteinRow {R : Type*} [CommRing R] (c : ℕ → R) (n : ℕ) (a b q : R) : ℕ → ℕ → R
  | 0 => fun j => if j = 0 then c n else 0
  | k + 1 => bernsteinStep a b (c (n - (k + 1)) * q ^ (k + 1)) (k + 1) (bernsteinRow c n a b q k)

/-- Weighted homogeneous evaluation `∑_{j=0}^k row(j) * u^j * v^(k - j)`. -/
def bernsteinHomogEval {R : Type*} [CommRing R] (row : ℕ → R) (k : ℕ) (u v : R) : R :=
  ∑ j ∈ Finset.range (k + 1), row j * u ^ j * v ^ (k - j)

private lemma bernsteinStep_homogEval {R : Type*} [CommRing R]
    (a b s : R) (k : ℕ) (prev : ℕ → R) (u v : R) :
    bernsteinHomogEval (bernsteinStep a b s (k + 1) prev) (k + 1) u v =
      (a * v + b * u) * bernsteinHomogEval prev k u v + s * (u + v) ^ (k + 1) := by
  unfold bernsteinHomogEval bernsteinStep
  have hsplit :
      ∑ j ∈ Finset.range (k + 2),
        ((if j < k + 1 then a * prev j else 0) +
         (if 0 < j then b * prev (j - 1) else 0) +
         s * (Nat.choose (k + 1) j : R)) * u ^ j * v ^ (k + 1 - j) =
      (∑ j ∈ Finset.range (k + 2), (if j < k + 1 then a * prev j else 0) * u ^ j * v ^ (k + 1 - j)) +
      (∑ j ∈ Finset.range (k + 2), (if 0 < j then b * prev (j - 1) else 0) * u ^ j * v ^ (k + 1 - j)) +
      (∑ j ∈ Finset.range (k + 2), s * (Nat.choose (k + 1) j : R) * u ^ j * v ^ (k + 1 - j)) := by
    simp only [add_mul, Finset.sum_add_distrib]
  rw [hsplit]
  have hA :
      (∑ j ∈ Finset.range (k + 2), (if j < k + 1 then a * prev j else 0) * u ^ j * v ^ (k + 1 - j)) =
      a * v * ∑ j ∈ Finset.range (k + 1), prev j * u ^ j * v ^ (k - j) := by
    rw [Finset.sum_range_succ]
    simp only [lt_self_iff_false, ↓reduceIte, zero_mul, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j < k + 1 := Finset.mem_range.mp hj
    rw [if_pos hjk]
    have hexp : k + 1 - j = (k - j) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  have hB :
      (∑ j ∈ Finset.range (k + 2), (if 0 < j then b * prev (j - 1) else 0) * u ^ j * v ^ (k + 1 - j)) =
      b * u * ∑ j ∈ Finset.range (k + 1), prev j * u ^ j * v ^ (k - j) := by
    rw [Finset.sum_range_succ']
    simp only [lt_self_iff_false, ↓reduceIte, zero_mul, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.succ_pos, ↓reduceIte, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [pow_succ]
    ring
  have hC :
      (∑ j ∈ Finset.range (k + 2), s * (Nat.choose (k + 1) j : R) * u ^ j * v ^ (k + 1 - j)) =
      s * (u + v) ^ (k + 1) := by
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hA, hB, hC]
  ring

/-- Cleared homogeneous Horner partial sum after `k` steps (`k ≤ n`). -/
def clearedHornerPrefix {R : Type*} [CommRing R] (c : ℕ → R) (n : ℕ) (x q : R) : ℕ → R
  | 0 => c n
  | k + 1 => x * clearedHornerPrefix c n x q k + c (n - (k + 1)) * q ^ (k + 1)

private lemma clearedHornerPrefix_eq_sum {R : Type*} [CommRing R]
    (c : ℕ → R) (n : ℕ) (x q : R) :
    ∀ k ≤ n, clearedHornerPrefix c n x q k =
      ∑ i ∈ Finset.range (k + 1), c (n - k + i) * x ^ i * q ^ (k - i) := by
  intro k
  induction k with
  | zero =>
      intro _
      simp [clearedHornerPrefix]
  | succ k ih =>
      intro hk
      rw [clearedHornerPrefix, ih (by omega), Finset.mul_sum]
      symm
      rw [Finset.sum_range_succ']
      have hterm0 : n - (k + 1) + 0 = n - (k + 1) := by omega
      rw [hterm0, pow_zero, mul_one, Nat.sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i < k + 1 := Finset.mem_range.mp hi
      have hidx : n - (k + 1) + (i + 1) = n - k + i := by omega
      have hsub : k + 1 - (i + 1) = k - i := by omega
      rw [hidx, hsub, pow_succ]
      ring

/-- ** `(B1)` / `(B3)` Exact Unnormalized Cleared Bernstein Identity (Over Any `CommRing`):**
Running `n` steps of recurrence `(B3)` computes `C_j = bernsteinRow c n a b q n j` such that
`∑_{j=0}^n C_j u^j (1 - u)^(n - j) = ∑_{i=0}^n c_i * (a + (b - a) u)^i * q^(n - i)`. -/
theorem bernsteinRow_exact_identity {R : Type*} [CommRing R]
    (c : ℕ → R) (n : ℕ) (a b q u : R) :
    bernsteinHomogEval (bernsteinRow c n a b q n) n u (1 - u) =
      ∑ i ∈ Finset.range (n + 1), c i * (a + (b - a) * u) ^ i * q ^ (n - i) := by
  have hrec : ∀ k ≤ n,
      bernsteinHomogEval (bernsteinRow c n a b q k) k u (1 - u) =
        clearedHornerPrefix c n (a + (b - a) * u) q k := by
    intro k
    induction k with
    | zero =>
        intro _
        simp [bernsteinHomogEval, bernsteinRow, clearedHornerPrefix]
    | succ k ih =>
        intro hk
        rw [bernsteinRow, bernsteinStep_homogEval, ih (by omega), clearedHornerPrefix]
        have h1 : a * (1 - u) + b * u = a + (b - a) * u := by ring
        have h2 : u + (1 - u) = 1 := by ring
        rw [h1, h2, one_pow, mul_one]
  rw [hrec n le_rfl, clearedHornerPrefix_eq_sum c n (a + (b - a) * u) q n le_rfl]
  simp only [Nat.sub_self, zero_add]

/-- Relating the cleared homogeneous sum to `q^n * p.eval ((a + (b - a) u) / q)` over any field. -/
theorem cleared_sum_eq_pow_mul_eval {K : Type*} [Field K]
    (p : K[X]) (n : ℕ) (hdeg : p.natDegree ≤ n) (x q : K) (hq : q ≠ 0) :
    ∑ i ∈ Finset.range (n + 1), p.coeff i * x ^ i * q ^ (n - i) =
      q ^ n * p.eval (x / q) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [div_pow]
  have hqpow : q ^ n = q ^ (n - i) * q ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hin]
  rw [hqpow]
  have hqi : q ^ i ≠ 0 := pow_ne_zero i hq
  field_simp [hqi]

/-- ** H3a Open-Interval Bernstein Positivity Soundness (Over Any `LinearOrderedField`):**
If `q > 0`, `a < b`, every unnormalized Bernstein coefficient `C_j ≥ 0`, and at least one
`C_j > 0`, then `p(x) > 0` for EVERY `x` in the OPEN interval `(a/q, b/q)`. -/
theorem bernstein_open_pos_sound
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : K[X]) (n : ℕ) (hdeg : p.natDegree ≤ n) (a b q : K)
    (hq : 0 < q) (hab : a < b)
    (hnn : ∀ j < n + 1, 0 ≤ bernsteinRow p.coeff n a b q n j)
    (hpos : ∃ j < n + 1, 0 < bernsteinRow p.coeff n a b q n j) :
    ∀ x : K, a / q < x → x < b / q → 0 < p.eval x := by
  intro x hax hxb
  set u : K := (q * x - a) / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hu0 : 0 < u := by
    apply div_pos _ hba
    have : a < q * x := by
      have h1 := mul_lt_mul_of_pos_left hax hq
      rwa [mul_div_cancel₀ a hq.ne'] at h1
    linarith
  have hu1 : u < 1 := by
    rw [div_lt_one hba]
    have : q * x < b := by
      have h1 := mul_lt_mul_of_pos_left hxb hq
      rwa [mul_div_cancel₀ b hq.ne'] at h1
    linarith
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hx_eq : (a + (b - a) * u) / q = x := by
    dsimp only [u]
    have hba_ne : b - a ≠ 0 := hba.ne'
    have hq_ne : q ≠ 0 := hq.ne'
    field_simp [hba_ne, hq_ne]
    ring
  have hid := bernsteinRow_exact_identity p.coeff n a b q u
  have hev := cleared_sum_eq_pow_mul_eval p n hdeg (a + (b - a) * u) q hq.ne'
  rw [hx_eq] at hev
  have hsum_pos : 0 < bernsteinHomogEval (bernsteinRow p.coeff n a b q n) n u (1 - u) := by
    unfold bernsteinHomogEval
    obtain ⟨j₀, hj₀, hcj₀⟩ := hpos
    apply Finset.sum_pos'
    · intro j hj
      have hjn : j < n + 1 := Finset.mem_range.mp hj
      exact mul_nonneg (mul_nonneg (hnn j hjn) (pow_nonneg hu0.le j)) (pow_nonneg h1u.le (n - j))
    · refine ⟨j₀, Finset.mem_range.mpr hj₀, ?_⟩
      exact mul_pos (mul_pos hcj₀ (pow_pos hu0 j₀)) (pow_pos h1u (n - j₀))
  have hqeval : 0 < q ^ n * p.eval x := by
    rw [← hev, ← hid]
    exact hsum_pos
  have hqn : 0 < q ^ n := pow_pos hq n
  exact pos_of_mul_pos_right hqeval hqn.le

/-- ** H3a Closed-Interval Bernstein Positivity Soundness (Over Any `LinearOrderedField`):**
Adding strict endpoint positivity `C_0 > 0` and `C_n > 0` strengthens open-interval
positivity to the entire CLOSED bracket `[a/q, b/q]`. -/
theorem bernstein_closed_pos_sound
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : K[X]) (n : ℕ) (hdeg : p.natDegree ≤ n) (a b q : K)
    (hq : 0 < q) (hab : a < b)
    (hnn : ∀ j < n + 1, 0 ≤ bernsteinRow p.coeff n a b q n j)
    (hc0 : 0 < bernsteinRow p.coeff n a b q n 0)
    (hcn : 0 < bernsteinRow p.coeff n a b q n n) :
    ∀ x : K, a / q ≤ x → x ≤ b / q → 0 < p.eval x := by
  intro x hax hxb
  rcases eq_or_lt_of_le hax with rfl | hax_lt
  · have hid := bernsteinRow_exact_identity p.coeff n a b q 0
    have hev := cleared_sum_eq_pow_mul_eval p n hdeg (a + (b - a) * 0) q hq.ne'
    have hsum : bernsteinHomogEval (bernsteinRow p.coeff n a b q n) n 0 (1 - 0) =
        bernsteinRow p.coeff n a b q n 0 := by
      unfold bernsteinHomogEval
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        rw [zero_pow hj0, mul_zero, zero_mul]
      · intro h0
        exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0
    have hqeval : 0 < q ^ n * p.eval (a / q) := by
      have ha0 : (a + (b - a) * 0) / q = a / q := by ring
      rw [ha0] at hev
      rw [← hev, ← hid, hsum]
      exact hc0
    exact pos_of_mul_pos_right hqeval (pow_pos hq n).le
  · rcases eq_or_lt_of_le hxb with rfl | hxb_lt
    · have hid := bernsteinRow_exact_identity p.coeff n a b q 1
      have hev := cleared_sum_eq_pow_mul_eval p n hdeg (a + (b - a) * 1) q hq.ne'
      have hsum : bernsteinHomogEval (bernsteinRow p.coeff n a b q n) n 1 (1 - 1) =
          bernsteinRow p.coeff n a b q n n := by
        unfold bernsteinHomogEval
        rw [Finset.sum_eq_single n]
        · simp
        · intro j hj hjn
          have hjlt : j < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjn
          have hsub : n - j ≠ 0 := by omega
          simp [zero_pow hsub]
        · intro hn
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn
      have hqeval : 0 < q ^ n * p.eval (b / q) := by
        have hb1 : (a + (b - a) * 1) / q = b / q := by ring
        rw [hb1] at hev
        rw [← hev, ← hid, hsum]
        exact hcn
      exact pos_of_mul_pos_right hqeval (pow_pos hq n).le
    · exact bernstein_open_pos_sound p n hdeg a b q hq hab hnn ⟨0, Nat.zero_lt_succ n, hc0⟩ x hax_lt hxb_lt

/-! ## Section 2: Sign Variations and Interior-Zero Invariance -/

/-- Exact real sign `∈ {-1, 0, 1}`. -/
noncomputable def realSign (x : ℝ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

lemma realSign_pos {x : ℝ} (h : 0 < x) : realSign x = 1 := by
  simp [realSign, h]

lemma realSign_neg {x : ℝ} (h : x < 0) : realSign x = -1 := by
  simp [realSign, not_lt.mpr h.le, h]

lemma realSign_zero : realSign 0 = 0 := by
  simp [realSign]

/-- Count strict sign changes in a list of nonzero signs `∈ {-1, 1}`. -/
def countSignChanges : List ℤ → ℤ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a ≠ b then 1 else 0) + countSignChanges (b :: rest)

/-- Extract signs of all nonzero elements in a real list (dropping zeros). -/
noncomputable def nonzeroSigns : List ℝ → List ℤ
  | [] => []
  | x :: xs => if x = 0 then nonzeroSigns xs else realSign x :: nonzeroSigns xs

/-- Number of sign variations `V(xs)` of a real list after deleting zeros. -/
noncomputable def signVariations (xs : List ℝ) : ℤ :=
  countSignChanges (nonzeroSigns xs)

private lemma countSignChanges_neg (zs : List ℤ) :
    countSignChanges (zs.map (fun z => -z)) = countSignChanges zs := by
  match zs with
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest =>
      simp only [List.map_cons, countSignChanges]
      have hne : (-a ≠ -b) ↔ (a ≠ b) := by
        constructor <;> intro h heq <;> apply h <;> linarith
      rw [if_congr hne rfl rfl]
      congr 1
      simpa only [List.map_cons] using countSignChanges_neg (b :: rest)

private lemma nonzeroSigns_scale_pos {c : ℝ} (hc : 0 < c) (xs : List ℝ) :
    nonzeroSigns (xs.map (c * ·)) = nonzeroSigns xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.map_cons, nonzeroSigns]
      by_cases hx : x = 0
      · subst hx; simp [ih]
      · have hcx : c * x ≠ 0 := mul_ne_zero hc.ne' hx
        rw [if_neg hcx, if_neg hx, ih]
        congr 1
        rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
        · rw [realSign_neg hx_neg, realSign_neg (mul_neg_of_pos_of_neg hc hx_neg)]
        · rw [realSign_pos hx_pos, realSign_pos (mul_pos hc hx_pos)]

private lemma nonzeroSigns_scale_neg {c : ℝ} (hc : c < 0) (xs : List ℝ) :
    nonzeroSigns (xs.map (c * ·)) = (nonzeroSigns xs).map (fun z => -z) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.map_cons, nonzeroSigns]
      by_cases hx : x = 0
      · subst hx; simp [ih]
      · have hcx : c * x ≠ 0 := mul_ne_zero hc.ne hx
        rw [if_neg hcx, if_neg hx, List.map_cons, ih]
        congr 1
        rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
        · rw [realSign_neg hx_neg, realSign_pos (mul_pos_of_neg_of_neg hc hx_neg)]
          norm_num
        · rw [realSign_pos hx_pos, realSign_neg (mul_neg_of_neg_of_pos hc hx_pos)]

/-- Scaling every entry of a real list by any nonzero scalar `c ≠ 0` preserves
the number of sign variations identically. -/
theorem signVariations_scale {c : ℝ} (hc : c ≠ 0) (xs : List ℝ) :
    signVariations (xs.map (c * ·)) = signVariations xs := by
  unfold signVariations
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · rw [nonzeroSigns_scale_neg hneg, countSignChanges_neg]
  · rw [nonzeroSigns_scale_pos hpos]

private lemma realSign_eq_of_mul_pos {x y : ℝ} (h : 0 < x * y) : realSign x = realSign y := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul h.ne') with hx | hx
  · have hy : y < 0 := by nlinarith
    rw [realSign_neg hx, realSign_neg hy]
  · have hy : 0 < y := by nlinarith
    rw [realSign_pos hx, realSign_pos hy]

private lemma realSign_ne_of_mul_neg {x y : ℝ} (h : x * y < 0) : realSign x ≠ realSign y := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul h.ne) with hx | hx
  · have hy : 0 < y := by nlinarith
    rw [realSign_neg hx, realSign_pos hy]; norm_num
  · have hy : y < 0 := by nlinarith
    rw [realSign_pos hx, realSign_neg hy]; norm_num

private lemma signVariations_cons_cons_ne {x y : ℝ} {rest : List ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    signVariations (x :: y :: rest) =
      (if x * y < 0 then 1 else 0) + signVariations (y :: rest) := by
  unfold signVariations
  simp only [nonzeroSigns, if_neg hx, if_neg hy, countSignChanges]
  congr 1
  have hiff : (realSign x ≠ realSign y) ↔ (x * y < 0) := by
    constructor
    · intro hne
      rcases lt_or_gt_of_ne (mul_ne_zero hx hy) with hlt | hgt
      · exact hlt
      · exact absurd (realSign_eq_of_mul_pos hgt) hne
    · exact realSign_ne_of_mul_neg
  exact if_congr hiff rfl rfl

/-- Structural Sturm-sign condition on a real evaluation list `xs`:
the head and tail are nonzero, and every interior zero `xs[i] = 0` is flanked by
strictly opposite-sign neighbors `xs[i - 1] * xs[i + 1] < 0`. -/
inductive SturmList : List ℝ → Prop
  | single {x : ℝ} (hx : x ≠ 0) : SturmList [x]
  | cons_ne {x y : ℝ} {rest : List ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
      (hrest : SturmList (y :: rest)) : SturmList (x :: y :: rest)
  | cons_zero {x z : ℝ} {rest : List ℝ} (hx : x ≠ 0) (hz : z ≠ 0)
      (hopp : x * z < 0) (hrest : SturmList (z :: rest)) :
      SturmList (x :: 0 :: z :: rest)

/-- **Core Interior-Zero Sign-Variation Invariance Lemma:**
If `xs` satisfies `SturmList xs` and `ys` agrees in strict sign with `xs` at every
position where `xs` is nonzero (while allowing arbitrary values: positive, negative,
or zero wherever `xs` is zero), then `signVariations ys = signVariations xs`. -/
theorem signVariations_eq_of_sturm_perturbation :
    ∀ {xs ys : List ℝ}, SturmList xs →
      List.Forall₂ (fun x y => x ≠ 0 → 0 < x * y) xs ys →
      signVariations ys = signVariations xs
  | [_], [y], SturmList.single hx, List.Forall₂.cons hxy List.Forall₂.nil => by
      have hy : y ≠ 0 := right_ne_zero_of_mul (hxy hx).ne'
      simp [signVariations, nonzeroSigns, hx, hy, countSignChanges]
  | x :: y :: rest, u :: v :: urest,
      SturmList.cons_ne hx hy hrest,
      List.Forall₂.cons hxu (List.Forall₂.cons hyv htail) => by
      have hu : u ≠ 0 := right_ne_zero_of_mul (hxu hx).ne'
      have hv : v ≠ 0 := right_ne_zero_of_mul (hyv hy).ne'
      rw [signVariations_cons_cons_ne hu hv, signVariations_cons_cons_ne hx hy]
      rw [signVariations_eq_of_sturm_perturbation hrest (List.Forall₂.cons hyv htail)]
      have hsign : (u * v < 0) ↔ (x * y < 0) := by
        have h1 := hxu hx
        have h2 := hyv hy
        constructor <;> intro h
        · have : (x * y) * (u * v) = (x * u) * (y * v) := by ring
          nlinarith [mul_pos h1 h2]
        · have : (x * y) * (u * v) = (x * u) * (y * v) := by ring
          nlinarith [mul_pos h1 h2]
      rw [if_congr hsign rfl rfl]
  | x :: 0 :: z :: rest, u :: w :: v :: urest,
      SturmList.cons_zero hx hz hopp hrest,
      List.Forall₂.cons hxu (List.Forall₂.cons _ (List.Forall₂.cons hzv htail)) => by
      have hu : u ≠ 0 := right_ne_zero_of_mul (hxu hx).ne'
      have hv : v ≠ 0 := right_ne_zero_of_mul (hzv hz).ne'
      have huv_neg : u * v < 0 := by
        have h1 := hxu hx
        have h2 := hzv hz
        have : (x * z) * (u * v) = (x * u) * (z * v) := by ring
        nlinarith [mul_pos h1 h2]
      have hrec := signVariations_eq_of_sturm_perturbation hrest (List.Forall₂.cons hzv htail)
      have hrhs : signVariations (x :: 0 :: z :: rest) = 1 + signVariations (z :: rest) := by
        unfold signVariations
        simp only [nonzeroSigns, if_neg hx, ↓reduceIte, if_neg hz, countSignChanges]
        rw [if_pos (realSign_ne_of_mul_neg hopp)]
      rw [hrhs, ← hrec]
      by_cases hw : w = 0
      · subst hw
        unfold signVariations
        simp only [nonzeroSigns, if_neg hu, ↓reduceIte, if_neg hv, countSignChanges]
        rw [if_pos (realSign_ne_of_mul_neg huv_neg)]
      · rw [signVariations_cons_cons_ne hu hw, signVariations_cons_cons_ne hw hv]
        -- Since u * v < 0 and w ≠ 0, w has opposite sign to exactly one of u, v.
        have hcase : (u * w < 0 ∧ 0 < w * v) ∨ (0 < u * w ∧ w * v < 0) := by
          rcases lt_or_gt_of_ne (mul_ne_zero hu hw) with huw | huw
          · left
            refine ⟨huw, ?_⟩
            have hprod : (u * w) * (w * v) = (u * v) * w ^ 2 := by ring
            have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero hw
            nlinarith [mul_neg_of_neg_of_pos huv_neg hw2]
          · right
            refine ⟨huw, ?_⟩
            have hprod : (u * w) * (w * v) = (u * v) * w ^ 2 := by ring
            have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero hw
            nlinarith [mul_neg_of_neg_of_pos huv_neg hw2]
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [if_pos h1, if_neg (not_lt.mpr h2.le)]; ring
        · rw [if_neg (not_lt.mpr h1.le), if_pos h2]; ring

/-! ## Section 3: Positive-Scaled Signed-PRS Specification and Divisibility Reduction -/

/-- Exact positive-scaled signed-PRS chain condition `(S3)`-`(S4)` on a list of
real polynomials `Ps`:
- `[P]` with `P ≠ 0` is terminal,
- `[P_0, P_1]` requires terminal divisibility `a * P_0 = Q * P_1` (`a > 0`, `P_1 ≠ 0`),
- `P_0 :: P_1 :: P_2 :: rest` requires `a * P_0 = Q * P_1 - b * P_2` (`a, b > 0`)
  and recursively `PosScaledPrsChain (P_1 :: P_2 :: rest)`. -/
inductive PosScaledPrsChain : List ℝ[X] → Prop
  | single {P : ℝ[X]} (hP : P ≠ 0) : PosScaledPrsChain [P]
  | pair {P₀ P₁ : ℝ[X]} (hP₀ : P₀ ≠ 0) (hP₁ : P₁ ≠ 0)
      (a : ℝ) (ha : 0 < a) (Q : ℝ[X])
      (hterm : C a * P₀ = Q * P₁) : PosScaledPrsChain [P₀, P₁]
  | step {P₀ P₁ P₂ : ℝ[X]} {rest : List ℝ[X]} (hP₀ : P₀ ≠ 0)
      (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (Q : ℝ[X])
      (hrec : C a * P₀ = Q * P₁ - C b * P₂)
      (htail : PosScaledPrsChain (P₁ :: P₂ :: rest)) :
      PosScaledPrsChain (P₀ :: P₁ :: P₂ :: rest)

private lemma posScaledPrsChain_ne_nil {Ps : List ℝ[X]} (h : PosScaledPrsChain Ps) :
    Ps ≠ [] := by
  cases h <;> simp

private lemma posScaledPrsChain_all_ne_zero :
    ∀ {Ps : List ℝ[X]}, PosScaledPrsChain Ps → ∀ P ∈ Ps, P ≠ 0
  | _, PosScaledPrsChain.single hP, Q, hQ => by
      simp only [List.mem_singleton] at hQ; exact hQ ▸ hP
  | _, PosScaledPrsChain.pair hP₀ hP₁ _ _ _ _, Q, hQ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl <;> assumption
  | _, PosScaledPrsChain.step hP₀ _ _ _ _ _ _ htail, Q, hQ => by
      rcases List.mem_cons.mp hQ with rfl | hmem
      · exact hP₀
      · exact posScaledPrsChain_all_ne_zero htail Q hmem

/-- Every polynomial in a `PosScaledPrsChain` is divisible by the terminal
polynomial `g = Ps.getLast`, and dividing out `g` yields a reduced `PosScaledPrsChain`
whose terminal polynomial is `1` (`C 1`). -/
private lemma posScaledPrsChain_factor_last :
    ∀ {Ps : List ℝ[X]}, PosScaledPrsChain Ps →
      ∃ (g : ℝ[X]) (Rs : List ℝ[X]),
        g ≠ 0 ∧
        Ps = Rs.map (g * ·) ∧
        PosScaledPrsChain Rs ∧
        (∃ hne : Rs ≠ [], Rs.getLast hne = 1) ∧
        (∀ D : ℝ[X], (∀ P ∈ Ps.take 2, D ∣ P) → D ∣ g)
  | [P], PosScaledPrsChain.single hP => by
      refine ⟨P, [1], hP, ?_, PosScaledPrsChain.single one_ne_zero, ⟨by simp, by simp⟩, ?_⟩
      · simp
      · intro D hD
        exact hD P (by simp)
  | [P₀, P₁], PosScaledPrsChain.pair hP₀ hP₁ a ha Q hterm => by
      refine ⟨P₁, [C a⁻¹ * Q, 1], hP₁, ?_, ?_, ⟨by simp, by simp⟩, ?_⟩
      · simp only [List.map_cons, List.map_nil, mul_one, List.cons.injEq, and_true]
        have h1 : P₁ * (C a⁻¹ * Q) = C a⁻¹ * (Q * P₁) := by ring
        rw [h1, ← hterm, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha.ne', C_1, one_mul]
      · have hR₀ : C a⁻¹ * Q ≠ 0 := by
          intro h0
          apply hP₀
          have : C a * P₀ = 0 := by
            rw [hterm]
            have hQ0 : Q = 0 := by
              have := congrArg (C a * ·) h0
              simp only [mul_zero, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha.ne', C_1, one_mul] at this
              exact this
            rw [hQ0, zero_mul]
          have := congrArg (C a⁻¹ * ·) this
          simp only [mul_zero, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha.ne', C_1, one_mul] at this
          exact this
        refine PosScaledPrsChain.pair hR₀ one_ne_zero a ha Q ?_
        rw [mul_one, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha.ne', C_1, one_mul]
      · intro D hD
        exact hD P₁ (by simp)
  | P₀ :: P₁ :: P₂ :: rest, PosScaledPrsChain.step hP₀ a b ha hb Q hrec htail => by
      obtain ⟨g, Rs, hg, hmap, hRchain, ⟨hRne, hRlast⟩, hdiv⟩ := posScaledPrsChain_factor_last htail
      match Rs with
      | [] => exact absurd rfl hRne
      | [_] => simp at hmap
      | R₁ :: R₂ :: rrest =>
          simp only [List.map_cons, List.cons.injEq] at hmap
          rcases hmap with ⟨hP₁_eq, hP₂_eq, hrest_eq⟩
          set R₀ : ℝ[X] := C a⁻¹ * (Q * R₁ - C b * R₂)
          have hP₀_eq : P₀ = g * R₀ := by
            have h1 : C a * P₀ = C a * (g * R₀) := by
              dsimp only [R₀]
              calc C a * P₀ = Q * P₁ - C b * P₂ := hrec
                _ = Q * (g * R₁) - C b * (g * R₂) := by rw [hP₁_eq, hP₂_eq]
                _ = C a * (g * (C a⁻¹ * (Q * R₁ - C b * R₂))) := by
                    have hca : C a * C a⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ ha.ne', C_1]
                    calc Q * (g * R₁) - C b * (g * R₂)
                        = 1 * (g * (Q * R₁ - C b * R₂)) := by ring
                      _ = (C a * C a⁻¹) * (g * (Q * R₁ - C b * R₂)) := by rw [hca]
                      _ = C a * (g * (C a⁻¹ * (Q * R₁ - C b * R₂))) := by ring
            have := congrArg (C a⁻¹ * ·) h1
            simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ ha.ne', C_1, one_mul] at this
            exact this
          have hR₀_ne : R₀ ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at hP₀_eq
            exact hP₀ hP₀_eq
          have hRrec : C a * R₀ = Q * R₁ - C b * R₂ := by
            dsimp only [R₀]
            rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha.ne', C_1, one_mul]
          refine ⟨g, R₀ :: R₁ :: R₂ :: rrest, hg, ?_,
            PosScaledPrsChain.step hR₀_ne a b ha hb Q hRrec hRchain, ⟨by simp, by simpa using hRlast⟩, ?_⟩
          · simp only [List.map_cons, hP₀_eq, hP₁_eq, hP₂_eq, hrest_eq]
          · intro D hD
            have hDP₀ : D ∣ P₀ := hD P₀ (by simp)
            have hDP₁ : D ∣ P₁ := hD P₁ (by simp)
            have hDP₂ : D ∣ P₂ := by
              have h1 : D ∣ C b * P₂ := by
                have heq : C b * P₂ = Q * P₁ - C a * P₀ := by
                  rw [hrec]; ring
                rw [heq]
                exact dvd_sub (dvd_mul_of_dvd_right hDP₁ Q) (dvd_mul_of_dvd_right hDP₀ (C a))
              obtain ⟨K, hK⟩ := h1
              refine ⟨C b⁻¹ * K, ?_⟩
              have := congrArg (C b⁻¹ * ·) hK
              simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hb.ne', C_1, one_mul] at this
              rw [this]; ring
            exact hdiv D (fun P hP => by
              simp only [List.take_succ_cons, List.take_zero, List.mem_cons,
                List.not_mem_nil, or_false] at hP
              rcases hP with rfl | rfl
              · exact hDP₁
              · exact hDP₂)

/-- In a reduced `PosScaledPrsChain` whose last entry is `1`, no two consecutive
polynomials vanish simultaneously at any `x : ℝ`. -/
private lemma reduced_chain_no_common_root :
    ∀ {Rs : List ℝ[X]}, PosScaledPrsChain Rs → ∀ (hne : Rs ≠ []),
      Rs.getLast hne = 1 →
      ∀ x : ℝ, (∀ R₁ R₂, [R₁, R₂] <:+: Rs → ¬ (R₁.eval x = 0 ∧ R₂.eval x = 0))
  | [R], PosScaledPrsChain.single _, _, _, _, _, _, hsub => by
      exfalso
      obtain ⟨l₁, l₂, hl⟩ := hsub
      have hlen := congrArg List.length hl
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      omega
  | [R₀, R₁], PosScaledPrsChain.pair _ _ _ _ _ _, _, hlast, x, A, B, hsub => by
      have hR1_eq : R₁ = 1 := by simpa using hlast
      subst hR1_eq
      rintro ⟨_, hB⟩
      obtain ⟨l₁, l₂, hl⟩ := hsub
      match l₁ with
      | [] =>
          simp only [List.nil_append] at hl
          rcases List.cons.inj hl with ⟨rfl, hl2⟩
          rcases List.cons.inj hl2 with ⟨rfl, _⟩
          simp at hB
      | _ :: _ =>
          have hlen := congrArg List.length hl
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          omega
  | R₀ :: R₁ :: R₂ :: rest, PosScaledPrsChain.step _ a b ha hb Q hrec htail, _, hlast, x, A, B, hsub => by
      have hlast' : (R₁ :: R₂ :: rest).getLast (by simp) = 1 := by
        simpa using hlast
      have ih := reduced_chain_no_common_root htail (by simp) hlast' x
      obtain ⟨l₁, l₂, hl⟩ := hsub
      match l₁ with
      | [] =>
          simp only [List.nil_append] at hl
          rcases List.cons.inj hl with ⟨hA, hl2⟩
          rcases List.cons.inj hl2 with ⟨hB, _⟩
          subst hA; subst hB
          rintro ⟨h0, h1⟩
          have hev := congrArg (Polynomial.eval x) hrec
          simp only [eval_mul, eval_C, eval_sub, h0, h1, mul_zero, zero_sub] at hev
          have h2 : R₂.eval x = 0 := by nlinarith
          exact ih B R₂ ⟨[], rest, rfl⟩ ⟨h1, h2⟩
      | _ :: l₁' =>
          simp only [List.cons_append, List.cons.injEq] at hl
          exact ih A B ⟨l₁', l₂, hl.2⟩

/-- In a reduced `PosScaledPrsChain` ending in `1`, evaluating at any `x : ℝ`
with `R₀.eval x ≠ 0` yields a `SturmList`. -/
private lemma reduced_chain_eval_sturmList :
    ∀ {Rs : List ℝ[X]}, PosScaledPrsChain Rs → ∀ (hne : Rs ≠ []),
      Rs.getLast hne = 1 →
      ∀ x : ℝ, (Rs.head hne).eval x ≠ 0 →
      SturmList (Rs.map (fun R => R.eval x))
  | [R], PosScaledPrsChain.single _, _, _, x, hx =>
      SturmList.single hx
  | [R₀, R₁], PosScaledPrsChain.pair _ _ _ _ _ _, _, hlast, x, hx => by
      have hR1_eq : R₁ = 1 := by simpa using hlast
      subst hR1_eq
      exact SturmList.cons_ne hx (by simp) (SturmList.single (by simp))
  | R₀ :: R₁ :: R₂ :: rest,
      PosScaledPrsChain.step _ a b ha hb Q hrec htail, _, hlast, x, hx => by
      have hlast' : (R₁ :: R₂ :: rest).getLast (by simp) = 1 := by simpa using hlast
      by_cases hx1 : R₁.eval x = 0
      · have hx2 : R₂.eval x ≠ 0 := by
          intro h2
          exact reduced_chain_no_common_root htail (by simp) hlast' x R₁ R₂ ⟨[], rest, rfl⟩ ⟨hx1, h2⟩
        have hev := congrArg (Polynomial.eval x) hrec
        simp only [eval_mul, eval_C, eval_sub, hx1, mul_zero, zero_sub] at hev
        have hopp : R₀.eval x * R₂.eval x < 0 := by
          have hprod : (a * R₀.eval x) * R₂.eval x = -(b * (R₂.eval x) ^ 2) := by
            rw [hev]; ring
          have hr2 : 0 < R₂.eval x ^ 2 := sq_pos_of_ne_zero hx2
          nlinarith [mul_pos hb hr2]
        have htail_rest : PosScaledPrsChain (R₂ :: rest) := by
          cases htail with
          | pair _ hP₂ _ _ _ _ => exact PosScaledPrsChain.single hP₂
          | step _ _ _ _ _ _ _ htail2 => exact htail2
        have hlast2 : (R₂ :: rest).getLast (by simp) = 1 := by
          cases rest with
          | nil => simpa using hlast'
          | cons _ _ => simpa using hlast'
        have hst2 := reduced_chain_eval_sturmList htail_rest (by simp) hlast2 x hx2
        simpa [hx1] using SturmList.cons_zero hx hx2 hopp hst2
      · exact SturmList.cons_ne hx hx1 (reduced_chain_eval_sturmList htail (by simp) hlast' x hx1)

/-! ## Section 4: Real-Interval Constancy and Root-Multiplicity Pole-Jump Lemma -/

/-- If a real polynomial `P` has no root in `(u, v)`, then `P` has constant strict sign
on `(u, v)`: for all `x, y ∈ (u, v)`, `0 < P.eval x * P.eval y`. -/
private lemma poly_same_sign_of_no_roots {P : ℝ[X]} {u v : ℝ}
    (hno : ∀ t, u < t → t < v → P.eval t ≠ 0) :
    ∀ x y, u < x → x < v → u < y → y < v → 0 < P.eval x * P.eval y := by
  intro x y hux hxv huy hyv
  have hx : P.eval x ≠ 0 := hno x hux hxv
  have hy : P.eval y ≠ 0 := hno y huy hyv
  by_contra hle
  push Not at hle
  have hneg : P.eval x * P.eval y < 0 := lt_of_le_of_ne hle (mul_ne_zero hx hy)
  wlog hxy : x ≤ y generalizing x y
  · exact this y x huy hyv hux hxv hy hx (by linarith) (by linarith) (le_of_not_ge hxy)
  have hcont : ContinuousOn (fun t => P.eval t) (Set.Icc x y) :=
    P.continuous.continuousOn
  have hzero : ∃ z ∈ Set.Icc x y, P.eval z = 0 := by
    rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
    · have hy_pos : 0 < P.eval y := by nlinarith
      exact intermediate_value_Icc hxy hcont ⟨hx_neg.le, hy_pos.le⟩
    · have hy_neg : P.eval y < 0 := by nlinarith
      exact intermediate_value_Icc' hxy hcont ⟨hy_neg.le, hx_pos.le⟩
  obtain ⟨z, ⟨hxz, hzy⟩, hz0⟩ := hzero
  exact hno z (lt_of_lt_of_le hux hxz) (lt_of_le_of_lt hzy hyv) hz0

/-- Same-sign transport from an endpoint `a` into `(a, b)` when `P` has no root in `(a, b)`
and `P.eval a ≠ 0`. -/
private lemma poly_same_sign_left_endpoint {P : ℝ[X]} {a b : ℝ}
    (ha : P.eval a ≠ 0) (hno : ∀ t, a < t → t < b → P.eval t ≠ 0) :
    ∀ x, a < x → x < b → 0 < P.eval a * P.eval x := by
  intro x hax hxb
  have hx : P.eval x ≠ 0 := hno x hax hxb
  by_contra hle
  push Not at hle
  have hneg : P.eval a * P.eval x < 0 := lt_of_le_of_ne hle (mul_ne_zero ha hx)
  have hcont : ContinuousOn (fun t => P.eval t) (Set.Icc a x) := P.continuous.continuousOn
  have hzero : ∃ z ∈ Set.Icc a x, P.eval z = 0 := by
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
    · have hx_pos : 0 < P.eval x := by nlinarith
      exact intermediate_value_Icc hax.le hcont ⟨ha_neg.le, hx_pos.le⟩
    · have hx_neg : P.eval x < 0 := by nlinarith
      exact intermediate_value_Icc' hax.le hcont ⟨hx_neg.le, ha_pos.le⟩
  obtain ⟨z, ⟨haz, hzx⟩, hz0⟩ := hzero
  rcases eq_or_lt_of_le haz with rfl | haz_lt
  · exact ha hz0
  · exact hno z haz_lt (lt_of_le_of_lt hzx hxb) hz0

/-- Same-sign transport from a right endpoint `b` into `(a, b)` when `P` has no root in `(a, b)`
and `P.eval b ≠ 0`. -/
private lemma poly_same_sign_right_endpoint {P : ℝ[X]} {a b : ℝ}
    (hb : P.eval b ≠ 0) (hno : ∀ t, a < t → t < b → P.eval t ≠ 0) :
    ∀ x, a < x → x < b → 0 < P.eval b * P.eval x := by
  intro x hax hxb
  have hx : P.eval x ≠ 0 := hno x hax hxb
  by_contra hle
  push Not at hle
  have hneg : P.eval b * P.eval x < 0 := lt_of_le_of_ne hle (mul_ne_zero hb hx)
  have hcont : ContinuousOn (fun t => P.eval t) (Set.Icc x b) := P.continuous.continuousOn
  have hzero : ∃ z ∈ Set.Icc x b, P.eval z = 0 := by
    rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
    · have hb_pos : 0 < P.eval b := by nlinarith
      exact intermediate_value_Icc hxb.le hcont ⟨hx_neg.le, hb_pos.le⟩
    · have hb_neg : P.eval b < 0 := by nlinarith
      exact intermediate_value_Icc' hxb.le hcont ⟨hb_neg.le, hx_pos.le⟩
  obtain ⟨z, ⟨hxz, hzb⟩, hz0⟩ := hzero
  rcases eq_or_lt_of_le hzb with rfl | hzb_lt
  · exact hb hz0
  · exact hno z (lt_of_lt_of_le hax hxz) hzb_lt hz0

/-- Polynomial multiplicity decomposition `m = (X - C α)^e * h` with `e ≥ 1` and `h.eval α ≠ 0`
at any root `α` of a nonzero polynomial `m : ℝ[X]`. -/
private lemma root_multiplicity_decomp {m : ℝ[X]} (hm : m ≠ 0) {α : ℝ} (hroot : m.eval α = 0) :
    ∃ (e : ℕ) (h : ℝ[X]), 1 ≤ e ∧ h.eval α ≠ 0 ∧ m = (X - C α) ^ e * h := by
  set e := m.rootMultiplicity α
  have he_pos : 0 < e := (Polynomial.rootMultiplicity_pos hm).mpr hroot
  obtain ⟨h, hm_eq⟩ := Polynomial.pow_rootMultiplicity_dvd m α
  have hh_ne : h.eval α ≠ 0 := by
    intro h0
    have hdvd : (X - C α) ∣ h := Polynomial.dvd_iff_isRoot.mpr h0
    obtain ⟨h', hh'⟩ := hdvd
    have hpow : (X - C α) ^ (e + 1) ∣ m := by
      refine ⟨h', ?_⟩
      rw [hm_eq, hh', pow_succ]
      ring
    have hle := (Polynomial.le_rootMultiplicity_iff hm).mpr hpow
    omega
  exact ⟨e, h, he_pos, hh_ne, hm_eq⟩

/-- **Core Multiplicity-Safe Pole-Jump Polynomial Identity:**
For `m = (X - C α)^e * h` (`e ≥ 1, h(α) ≠ 0`) and `C c * m' * p = Q₀ * m + P₁` (`c > 0`):
1. `m * P₁ = (X - C α)^(2 e - 1) * G` where `G(α) = c * e * h(α)^2 * p(α)`.
2. If `p(α) = 0`, then `(X - C α)^e ∣ P₁` (and `(X - C α)^e ∣ m`).
3. If `p(α) ≠ 0`, then `(X - C α)^e ∤ P₁`. -/
private lemma seed_pole_jump_identity
    {m p Q₀ P₁ : ℝ[X]} {c : ℝ} (hc : 0 < c) (hm : m ≠ 0)
    (hseed : C c * m.derivative * p = Q₀ * m + P₁)
    {α : ℝ} (hroot : m.eval α = 0) :
    ∃ (e : ℕ) (h G : ℝ[X]),
      1 ≤ e ∧
      h.eval α ≠ 0 ∧
      m = (X - C α) ^ e * h ∧
      m * P₁ = (X - C α) ^ (2 * e - 1) * G ∧
      G.eval α = c * (e : ℝ) * (h.eval α) ^ 2 * p.eval α ∧
      (p.eval α = 0 → (X - C α) ^ e ∣ P₁) ∧
      (p.eval α ≠ 0 → ¬ ((X - C α) ^ e ∣ P₁)) := by
  obtain ⟨e, h, he, hh_ne, hm_eq⟩ := root_multiplicity_decomp hm hroot
  have hderiv :
      m.derivative = (X - C α) ^ (e - 1) * (C (e : ℝ) * h + (X - C α) * h.derivative) := by
    rw [hm_eq, Polynomial.derivative_mul, Polynomial.derivative_pow]
    have hX : (X - C α).derivative = 1 := by simp
    rw [hX, mul_one]
    have hpow : (X - C α) ^ e = (X - C α) ^ (e - 1) * (X - C α) := by
      rw [← pow_succ, Nat.sub_add_cancel he]
    rw [hpow]
    ring
  have hP₁ : P₁ = C c * m.derivative * p - Q₀ * m := by
    calc P₁ = (Q₀ * m + P₁) - Q₀ * m := by ring
      _ = C c * m.derivative * p - Q₀ * m := by rw [hseed]
  set G : ℝ[X] :=
    C c * p * h * (C (e : ℝ) * h + (X - C α) * h.derivative) - Q₀ * (X - C α) * h ^ 2
  have hmP₁ : m * P₁ = (X - C α) ^ (2 * e - 1) * G := by
    rw [hP₁]
    have hexp1 : e + (e - 1) = 2 * e - 1 := by omega
    have hexp2 : e + e = (2 * e - 1) + 1 := by omega
    have hstep1 :
        m * (C c * m.derivative * p - Q₀ * m) =
        ((X - C α) ^ e * h) *
          (C c * ((X - C α) ^ (e - 1) * (C (e : ℝ) * h + (X - C α) * h.derivative)) * p
            - Q₀ * ((X - C α) ^ e * h)) := by
      rw [hderiv, hm_eq]
    rw [hstep1]
    calc ((X - C α) ^ e * h) *
            (C c * ((X - C α) ^ (e - 1) * (C (e : ℝ) * h + (X - C α) * h.derivative)) * p
              - Q₀ * ((X - C α) ^ e * h))
        = (X - C α) ^ (e + (e - 1)) * (C c * p * h * (C (e : ℝ) * h + (X - C α) * h.derivative))
          - (X - C α) ^ (e + e) * (Q₀ * h ^ 2) := by
            rw [pow_add, pow_add]; ring
      _ = (X - C α) ^ (2 * e - 1) * G := by
            rw [hexp1, hexp2, pow_succ]
            dsimp only [G]
            ring
  have hG_eval : G.eval α = c * (e : ℝ) * (h.eval α) ^ 2 * p.eval α := by
    dsimp only [G]
    simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X, eval_pow, sub_self,
      zero_mul, mul_zero, add_zero, sub_zero]
    ring
  have hzero_dvd : p.eval α = 0 → (X - C α) ^ e ∣ P₁ := by
    intro hp0
    obtain ⟨p', hp'⟩ := Polynomial.dvd_iff_isRoot.mpr hp0
    rw [hP₁, hderiv, hp', hm_eq]
    have hpow : (X - C α) ^ (e - 1) * (X - C α) = (X - C α) ^ e := by
      rw [← pow_succ, Nat.sub_add_cancel he]
    refine ⟨C c * (C (e : ℝ) * h + (X - C α) * h.derivative) * p' - Q₀ * h, ?_⟩
    calc C c * ((X - C α) ^ (e - 1) * (C (e : ℝ) * h + (X - C α) * h.derivative)) * ((X - C α) * p')
          - Q₀ * ((X - C α) ^ e * h)
        = ((X - C α) ^ (e - 1) * (X - C α)) *
            (C c * (C (e : ℝ) * h + (X - C α) * h.derivative) * p')
          - (X - C α) ^ e * (Q₀ * h) := by ring
      _ = (X - C α) ^ e * (C c * (C (e : ℝ) * h + (X - C α) * h.derivative) * p' - Q₀ * h) := by
            rw [hpow]; ring
  have hne_dvd : p.eval α ≠ 0 → ¬ ((X - C α) ^ e ∣ P₁) := by
    intro hp_ne hdvd
    obtain ⟨K, hK⟩ := hdvd
    have h1 : (X - C α) ^ (2 * e - 1) * G = (X - C α) ^ (2 * e - 1) * ((X - C α) * (h * K)) := by
      rw [← hmP₁, hm_eq, hK]
      have hexp : e + e = (2 * e - 1) + 1 := by omega
      calc (X - C α) ^ e * h * ((X - C α) ^ e * K)
          = (X - C α) ^ (e + e) * (h * K) := by rw [pow_add]; ring
        _ = (X - C α) ^ (2 * e - 1) * ((X - C α) * (h * K)) := by rw [hexp, pow_succ]; ring
    have hX_ne : (X - C α : ℝ[X]) ^ (2 * e - 1) ≠ 0 :=
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α)
    have hG_eq : G = (X - C α) * (h * K) := mul_left_cancel₀ hX_ne h1
    have hG0 : G.eval α = 0 := by rw [hG_eq]; simp
    rw [hG_eval] at hG0
    have he_ne : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hh2_ne : (h.eval α) ^ 2 ≠ 0 := pow_ne_zero 2 hh_ne
    have hprod_ne : c * (e : ℝ) * (h.eval α) ^ 2 * p.eval α ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hc.ne' he_ne) hh2_ne) hp_ne
    exact hprod_ne hG0
  exact ⟨e, h, G, he, hh_ne, hm_eq, hmP₁, hG_eval, hzero_dvd, hne_dvd⟩

/-- Pick a point `u' ∈ (u, α)` strictly avoiding every point in a finite set `S : Finset ℝ`. -/
private lemma exists_left_avoiding (S : Finset ℝ) {u α : ℝ} (huα : u < α) :
    ∃ u' : ℝ, u < u' ∧ u' < α ∧ ∀ r ∈ S, ∀ t, u' ≤ t → t < α → t ≠ r := by
  let below := (S.filter (fun r => u < r ∧ r < α)) ∪ {u}
  have hne : below.Nonempty := ⟨u, Finset.mem_union_right _ (Finset.mem_singleton_self u)⟩
  set m := below.max' hne
  have hum : u ≤ m := Finset.le_max' below u (Finset.mem_union_right _ (Finset.mem_singleton_self u))
  have hmα : m < α := by
    have hmem := Finset.max'_mem below hne
    simp only [below, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at hmem
    rcases hmem with ⟨_, _, hlt⟩ | hmu
    · exact hlt
    · rw [show m = u from hmu]; exact huα
  refine ⟨(m + α) / 2, by linarith, by linarith, ?_⟩
  intro r hr t ht1 ht2 htr
  subst htr
  have hru : u < t := by linarith
  have hmem_below : t ∈ below :=
    Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, hru, ht2⟩)
  have hle : t ≤ m := Finset.le_max' below t hmem_below
  linarith

/-- Pick a point `v' ∈ (α, v)` strictly avoiding every point in a finite set `S : Finset ℝ`. -/
private lemma exists_right_avoiding (S : Finset ℝ) {α v : ℝ} (hαv : α < v) :
    ∃ v' : ℝ, α < v' ∧ v' < v ∧ ∀ r ∈ S, ∀ t, α < t → t ≤ v' → t ≠ r := by
  let above := (S.filter (fun r => α < r ∧ r < v)) ∪ {v}
  have hne : above.Nonempty := ⟨v, Finset.mem_union_right _ (Finset.mem_singleton_self v)⟩
  set m := above.min' hne
  have hmv : m ≤ v := Finset.min'_le above v (Finset.mem_union_right _ (Finset.mem_singleton_self v))
  have hαm : α < m := by
    have hmem := Finset.min'_mem above hne
    simp only [above, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at hmem
    rcases hmem with ⟨_, hgt, _⟩ | hmv'
    · exact hgt
    · rw [show m = v from hmv']; exact hαv
  refine ⟨(α + m) / 2, by linarith, by linarith, ?_⟩
  intro r hr t ht1 ht2 htr
  subst htr
  have hrv : t < v := by linarith
  have hmem_above : t ∈ above :=
    Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, ht1, hrv⟩)
  have hge : m ≤ t := Finset.min'_le above t hmem_above
  linarith

private lemma coprime_X_sub_C_pow_of_eval_ne_zero {R : ℝ[X]} {α : ℝ} (hR : R.eval α ≠ 0) (e : ℕ) :
    IsCoprime ((X - C α) ^ e) R := by
  have h1 : IsCoprime (X - C α) R := by
    refine (Polynomial.irreducible_X_sub_C α).coprime_iff_not_dvd.mpr ?_
    intro hdvd
    exact hR (Polynomial.dvd_iff_isRoot.mp hdvd)
  exact h1.pow_left

/-- Extract the second polynomial `P₁` of a PRS list, or `0` for the zero-seed length-1 case. -/
noncomputable def secondOrZero : List ℝ[X] → ℝ[X]
  | _ :: P₁ :: _ => P₁
  | _ => 0

/-- Across a single isolated critical point `α ∈ (u, v)`, if `u < α < v` and NO
polynomial in the reduced chain `Rs` vanishes on `[u, α)` or `(α, v]`, then the
sign-variation jump `V(Rs, u) - V(Rs, v)` equals `realSign (p.eval α)` when
`m.eval α = 0` and `0` when `m.eval α ≠ 0`. -/
private lemma reduced_chain_single_jump
    {m p Q₀ g : ℝ[X]} {c : ℝ} (hc : 0 < c) (hm : m ≠ 0) (hg : g ≠ 0)
    {Rs : List ℝ[X]} (hRchain : PosScaledPrsChain Rs) (hRne : Rs ≠ [])
    (hRlast : Rs.getLast hRne = 1)
    (hdiv_g : ∀ D : ℝ[X], (∀ P ∈ (Rs.map (g * ·)).take 2, D ∣ P) → D ∣ g)
    (hhead : g * Rs.head hRne = m)
    (hseed : C c * m.derivative * p = Q₀ * m + g * secondOrZero Rs)
    {u α v : ℝ} (huα : u < α) (hαv : α < v)
    (hno_left : ∀ R ∈ Rs, ∀ t, u ≤ t → t < α → R.eval t ≠ 0)
    (hno_right : ∀ R ∈ Rs, ∀ t, α < t → t ≤ v → R.eval t ≠ 0) :
    signVariations (Rs.map (fun R => R.eval u)) - signVariations (Rs.map (fun R => R.eval v)) =
      if m.eval α = 0 then realSign (p.eval α) else 0 := by
  have hpert_left : ∀ {Ls : List ℝ[X]}, (∀ R ∈ Ls, ∀ t, u ≤ t → t < α → R.eval t ≠ 0) →
      List.Forall₂ (fun x y => x ≠ 0 → 0 < x * y)
        (Ls.map (fun R => R.eval α)) (Ls.map (fun R => R.eval u)) := by
    intro Ls hLs
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_iff_get.mpr ⟨rfl, fun i hi _ => ?_⟩
    intro hne
    have hmem : Ls[i] ∈ Ls := List.getElem_mem hi
    have hno : ∀ t, u < t → t < α → Ls[i].eval t ≠ 0 :=
      fun t ht1 ht2 => hLs Ls[i] hmem t ht1.le ht2
    have hm1 : u < (u + α) / 2 := by linarith
    have hm2 : (u + α) / 2 < α := by linarith
    have h1 := poly_same_sign_right_endpoint hne hno ((u + α) / 2) hm1 hm2
    have h2 := poly_same_sign_left_endpoint (hLs Ls[i] hmem u le_rfl huα) hno ((u + α) / 2) hm1 hm2
    have hprod : (Ls[i].eval α * Ls[i].eval u) * (Ls[i].eval ((u + α) / 2)) ^ 2 =
        (Ls[i].eval α * Ls[i].eval ((u + α) / 2)) * (Ls[i].eval u * Ls[i].eval ((u + α) / 2)) := by ring
    change 0 < Ls[i].eval α * Ls[i].eval u
    exact pos_of_mul_pos_left (b := (Ls[i].eval ((u + α) / 2)) ^ 2)
      (by rw [hprod]; exact mul_pos h1 h2) (sq_nonneg _)
  have hpert_right : ∀ {Ls : List ℝ[X]}, (∀ R ∈ Ls, ∀ t, α < t → t ≤ v → R.eval t ≠ 0) →
      List.Forall₂ (fun x y => x ≠ 0 → 0 < x * y)
        (Ls.map (fun R => R.eval α)) (Ls.map (fun R => R.eval v)) := by
    intro Ls hLs
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_iff_get.mpr ⟨rfl, fun i hi _ => ?_⟩
    intro hne
    have hmem : Ls[i] ∈ Ls := List.getElem_mem hi
    have hno : ∀ t, α < t → t < v → Ls[i].eval t ≠ 0 :=
      fun t ht1 ht2 => hLs Ls[i] hmem t ht1 ht2.le
    have hm1 : α < (α + v) / 2 := by linarith
    have hm2 : (α + v) / 2 < v := by linarith
    have h1 := poly_same_sign_left_endpoint hne hno ((α + v) / 2) hm1 hm2
    have h2 := poly_same_sign_right_endpoint (hLs Ls[i] hmem v hαv le_rfl) hno ((α + v) / 2) hm1 hm2
    have hprod : (Ls[i].eval α * Ls[i].eval v) * (Ls[i].eval ((α + v) / 2)) ^ 2 =
        (Ls[i].eval α * Ls[i].eval ((α + v) / 2)) * (Ls[i].eval v * Ls[i].eval ((α + v) / 2)) := by ring
    change 0 < Ls[i].eval α * Ls[i].eval v
    exact pos_of_mul_pos_left (b := (Ls[i].eval ((α + v) / 2)) ^ 2)
      (by rw [hprod]; exact mul_pos h1 h2) (sq_nonneg _)
  by_cases hR0 : (Rs.head hRne).eval α ≠ 0
  · -- Case A: R₀(α) ≠ 0 -> both sides equal V(Rs, α), so jump = 0.
    have hst := reduced_chain_eval_sturmList hRchain hRne hRlast α hR0
    have hL := signVariations_eq_of_sturm_perturbation hst (hpert_left hno_left)
    have hR := signVariations_eq_of_sturm_perturbation hst (hpert_right hno_right)
    rw [hL, hR, sub_self]
    symm
    split_ifs with hm0
    · obtain ⟨e, h, G, he, hh_ne, hm_eq, hmP₁, hG_eval, _, hne_dvd⟩ :=
        seed_pole_jump_identity hc hm hseed hm0
      have hp0 : p.eval α = 0 := by
        by_contra hp_ne
        have hnot_dvd := hne_dvd hp_ne
        have hcop := coprime_X_sub_C_pow_of_eval_ne_zero hR0 e
        have hdvd_m : (X - C α) ^ e ∣ g * Rs.head hRne := by
          rw [hhead, hm_eq]; exact dvd_mul_right _ _
        have hdvd_g : (X - C α) ^ e ∣ g := hcop.dvd_of_dvd_mul_right hdvd_m
        exact hnot_dvd (dvd_mul_of_dvd_left hdvd_g (secondOrZero Rs))
      rw [hp0, realSign_zero]
    · rfl
  · -- Case B: R₀(α) = 0 -> m(α) = 0, Rs = R₀ :: R₁ :: rrest, p(α) ≠ 0, jump = sign(p(α)).
    push Not at hR0
    have hm0 : m.eval α = 0 := by
      rw [← hhead, eval_mul, hR0, mul_zero]
    rw [if_pos hm0]
    match Rs with
    | [] => exact absurd rfl hRne
    | [R₀] =>
        exfalso
        simp only [List.getLast_singleton] at hRlast
        simp only [List.head_cons] at hR0
        rw [hRlast] at hR0
        simp at hR0
    | R₀ :: R₁ :: rrest =>
        simp only [List.head_cons] at hR0 hhead
        simp only [secondOrZero] at hseed
        have hR1 : R₁.eval α ≠ 0 := by
          intro h1
          exact reduced_chain_no_common_root hRchain (by simp) hRlast α R₀ R₁ ⟨[], rrest, rfl⟩ ⟨hR0, h1⟩
        obtain ⟨e, h, G, he, hh_ne, hm_eq, hmP₁, hG_eval, hzero_dvd, _⟩ :=
          seed_pole_jump_identity hc hm hseed hm0
        have hp_ne : p.eval α ≠ 0 := by
          intro hp0
          have hdvd_P₁ : (X - C α) ^ e ∣ g * R₁ := hzero_dvd hp0
          have hdvd_P₀ : (X - C α) ^ e ∣ g * R₀ := by rw [hhead, hm_eq]; exact dvd_mul_right _ _
          have hdvd_g : (X - C α) ^ e ∣ g := hdiv_g ((X - C α) ^ e) (fun P hP => by
            simp only [List.map_cons, List.take_succ_cons, List.take_zero, List.mem_cons,
              List.not_mem_nil, or_false] at hP
            rcases hP with rfl | rfl
            · exact hdvd_P₀
            · exact hdvd_P₁)
          obtain ⟨g', rfl⟩ := hdvd_g
          have hmul : (X - C α) ^ e * h = (X - C α) ^ e * (g' * R₀) := by
            rw [← hm_eq, ← hhead]; ring
          have hheq : h = g' * R₀ :=
            mul_left_cancel₀ (pow_ne_zero e (Polynomial.X_sub_C_ne_zero α)) hmul
          have : h.eval α = 0 := by rw [hheq, eval_mul, hR0, mul_zero]
          exact hh_ne this
        -- Split off the tail `R₁ :: rrest`, whose variation is invariant across α.
        have htail_chain : PosScaledPrsChain (R₁ :: rrest) := by
          cases hRchain with
          | pair _ hP₁ _ _ _ _ => exact PosScaledPrsChain.single hP₁
          | step _ _ _ _ _ _ _ htail => exact htail
        have htail_last : (R₁ :: rrest).getLast (by simp) = 1 := by
          simpa using hRlast
        have hst_tail := reduced_chain_eval_sturmList htail_chain (by simp) htail_last α hR1
        have htail_L := signVariations_eq_of_sturm_perturbation hst_tail
          (hpert_left (fun R hR => hno_left R (List.mem_cons_of_mem R₀ hR)))
        have htail_R := signVariations_eq_of_sturm_perturbation hst_tail
          (hpert_right (fun R hR => hno_right R (List.mem_cons_of_mem R₀ hR)))
        have hR0u : R₀.eval u ≠ 0 := hno_left R₀ (by simp) u le_rfl huα
        have hR1u : R₁.eval u ≠ 0 := hno_left R₁ (by simp) u le_rfl huα
        have hR0v : R₀.eval v ≠ 0 := hno_right R₀ (by simp) v hαv le_rfl
        have hR1v : R₁.eval v ≠ 0 := hno_right R₁ (by simp) v hαv le_rfl
        simp only [List.map_cons]
        rw [signVariations_cons_cons_ne hR0u hR1u, signVariations_cons_cons_ne hR0v hR1v]
        change ((if R₀.eval u * R₁.eval u < 0 then 1 else 0) +
                signVariations ((R₁ :: rrest).map (fun R => R.eval u))) -
               ((if R₀.eval v * R₁.eval v < 0 then 1 else 0) +
                signVariations ((R₁ :: rrest).map (fun R => R.eval v))) = realSign (p.eval α)
        rw [htail_L, htail_R]
        -- Determine exact signs of R₀(u)*R₁(u) and R₀(v)*R₁(v) via G(α) = c * e * h(α)^2 * p(α).
        have hGα_ne : G.eval α ≠ 0 := by
          rw [hG_eval]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc.ne' (Nat.cast_ne_zero.mpr (by omega)))
            (pow_ne_zero 2 hh_ne)) hp_ne
        have hG_ne : G ≠ 0 := fun h0 => hGα_ne (by simp [h0])
        let S_avoid : Finset ℝ := g.roots.toFinset ∪ G.roots.toFinset
        obtain ⟨u', hu_u', hu'_α, hu'_avoid⟩ := exists_left_avoiding S_avoid huα
        obtain ⟨v', hα_v', hv'_v, hv'_avoid⟩ := exists_right_avoiding S_avoid hαv
        have hgu' : g.eval u' ≠ 0 := fun h0 =>
          hu'_avoid u' (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg).mpr h0)))
            u' le_rfl hu'_α rfl
        have hgv' : g.eval v' ≠ 0 := fun h0 =>
          hv'_avoid v' (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg).mpr h0)))
            v' hα_v' le_rfl rfl
        have hG_u' : 0 < G.eval α * G.eval u' := by
          have hnoG : ∀ t, u' < t → t < α → G.eval t ≠ 0 := fun t ht1 ht2 h0 =>
            hu'_avoid t (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG_ne).mpr h0)))
              t ht1.le ht2 rfl
          have hGu'_ne : G.eval u' ≠ 0 := fun h0 =>
            hu'_avoid u' (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG_ne).mpr h0)))
              u' le_rfl hu'_α rfl
          have hm1 : u' < (u' + α) / 2 := by linarith
          have hm2 : (u' + α) / 2 < α := by linarith
          have h1 := poly_same_sign_right_endpoint hGα_ne hnoG ((u' + α) / 2) hm1 hm2
          have h2 := poly_same_sign_left_endpoint hGu'_ne hnoG ((u' + α) / 2) hm1 hm2
          have hprod : (G.eval α * G.eval u') * (G.eval ((u' + α) / 2)) ^ 2 =
              (G.eval α * G.eval ((u' + α) / 2)) * (G.eval u' * G.eval ((u' + α) / 2)) := by ring
          exact pos_of_mul_pos_left (by rw [hprod]; exact mul_pos h1 h2) (sq_nonneg _)
        have hG_v' : 0 < G.eval α * G.eval v' := by
          have hnoG : ∀ t, α < t → t < v' → G.eval t ≠ 0 := fun t ht1 ht2 h0 =>
            hv'_avoid t (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG_ne).mpr h0)))
              t ht1 ht2.le rfl
          have hGv'_ne : G.eval v' ≠ 0 := fun h0 =>
            hv'_avoid v' (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG_ne).mpr h0)))
              v' hα_v' le_rfl rfl
          have hm1 : α < (α + v') / 2 := by linarith
          have hm2 : (α + v') / 2 < v' := by linarith
          have h1 := poly_same_sign_left_endpoint hGα_ne hnoG ((α + v') / 2) hm1 hm2
          have h2 := poly_same_sign_right_endpoint hGv'_ne hnoG ((α + v') / 2) hm1 hm2
          have hprod : (G.eval α * G.eval v') * (G.eval ((α + v') / 2)) ^ 2 =
              (G.eval α * G.eval ((α + v') / 2)) * (G.eval v' * G.eval ((α + v') / 2)) := by ring
          exact pos_of_mul_pos_left (by rw [hprod]; exact mul_pos h1 h2) (sq_nonneg _)
        have hodd : Odd (2 * e - 1) := by
          refine ⟨e - 1, ?_⟩; omega
        have hpow_u' : (u' - α) ^ (2 * e - 1) < 0 := hodd.pow_neg (by linarith)
        have hpow_v' : 0 < (v' - α) ^ (2 * e - 1) := pow_pos (by linarith) _
        have hrel : ∀ t : ℝ, (g.eval t) ^ 2 * (R₀.eval t * R₁.eval t) = (t - α) ^ (2 * e - 1) * G.eval t := by
          intro t
          have hev := congrArg (Polynomial.eval t) hmP₁
          simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hev
          rw [← hhead, eval_mul] at hev
          linarith [hev]
        have hsame_u : 0 < (R₀.eval u * R₁.eval u) * (R₀.eval u' * R₁.eval u') := by
          have h0 := poly_same_sign_left_endpoint hR0u (fun t ht1 ht2 => hno_left R₀ (by simp) t ht1.le ht2) u' hu_u' hu'_α
          have h1 := poly_same_sign_left_endpoint hR1u (fun t ht1 ht2 => hno_left R₁ (by simp) t ht1.le ht2) u' hu_u' hu'_α
          have : (R₀.eval u * R₁.eval u) * (R₀.eval u' * R₁.eval u') =
              (R₀.eval u * R₀.eval u') * (R₁.eval u * R₁.eval u') := by ring
          rw [this]; exact mul_pos h0 h1
        have hsame_v : 0 < (R₀.eval v * R₁.eval v) * (R₀.eval v' * R₁.eval v') := by
          have h0 := poly_same_sign_right_endpoint hR0v (fun t ht1 ht2 => hno_right R₀ (by simp) t ht1 ht2.le) v' hα_v' hv'_v
          have h1 := poly_same_sign_right_endpoint hR1v (fun t ht1 ht2 => hno_right R₁ (by simp) t ht1 ht2.le) v' hα_v' hv'_v
          have : (R₀.eval v * R₁.eval v) * (R₀.eval v' * R₁.eval v') =
              (R₀.eval v * R₀.eval v') * (R₁.eval v * R₁.eval v') := by ring
          rw [this]; exact mul_pos h0 h1
        have hcoeff_pos : 0 < c * (e : ℝ) * (h.eval α) ^ 2 :=
          mul_pos (mul_pos hc (Nat.cast_pos.mpr (by omega))) (sq_pos_of_ne_zero hh_ne)
        rcases lt_or_gt_of_ne hp_ne with hp_neg | hp_pos
        · have hGα_neg : G.eval α < 0 := by rw [hG_eval]; exact mul_neg_of_pos_of_neg hcoeff_pos hp_neg
          have hGu'_neg : G.eval u' < 0 := neg_of_mul_pos_right hG_u' hGα_neg.le
          have hGv'_neg : G.eval v' < 0 := neg_of_mul_pos_right hG_v' hGα_neg.le
          have hprod_u' : 0 < R₀.eval u' * R₁.eval u' :=
            pos_of_mul_pos_right (by rw [hrel u']; exact mul_pos_of_neg_of_neg hpow_u' hGu'_neg) (sq_nonneg _)
          have hprod_v' : R₀.eval v' * R₁.eval v' < 0 :=
            neg_of_mul_neg_right (by rw [hrel v']; exact mul_neg_of_pos_of_neg hpow_v' hGv'_neg) (sq_nonneg _)
          have hprod_u : 0 < R₀.eval u * R₁.eval u := pos_of_mul_pos_left hsame_u hprod_u'.le
          have hprod_v : R₀.eval v * R₁.eval v < 0 := neg_of_mul_pos_left hsame_v hprod_v'.le
          rw [realSign_neg hp_neg, if_neg (not_lt.mpr hprod_u.le), if_pos hprod_v]
          ring
        · have hGα_pos : 0 < G.eval α := by rw [hG_eval]; exact mul_pos hcoeff_pos hp_pos
          have hGu'_pos : 0 < G.eval u' := pos_of_mul_pos_right hG_u' hGα_pos.le
          have hGv'_pos : 0 < G.eval v' := pos_of_mul_pos_right hG_v' hGα_pos.le
          have hprod_u' : R₀.eval u' * R₁.eval u' < 0 :=
            neg_of_mul_neg_right (by rw [hrel u']; exact mul_neg_of_neg_of_pos hpow_u' hGu'_pos) (sq_nonneg _)
          have hprod_v' : 0 < R₀.eval v' * R₁.eval v' :=
            pos_of_mul_pos_right (by rw [hrel v']; exact mul_pos hpow_v' hGv'_pos) (sq_nonneg _)
          have hprod_u : R₀.eval u * R₁.eval u < 0 := neg_of_mul_pos_left hsame_u hprod_u'.le
          have hprod_v : 0 < R₀.eval v * R₁.eval v := pos_of_mul_pos_left hsame_v hprod_v'.le
          rw [realSign_pos hp_pos, if_pos hprod_u, if_neg (not_lt.mpr hprod_v.le)]
          ring

/-- Distinct real roots of a nonzero real polynomial `m` strictly inside `(a, b)`. -/
noncomputable def distinctRealRootsIn (m : ℝ[X]) (a b : ℝ) : Finset ℝ :=
  m.roots.toFinset.filter (fun α => a < α ∧ α < b)

/-- Local Tarski sign sum `LocalSignSum(m, p, a, b) = ∑_{α ∈ (a, b), m(α) = 0} sign(p(α))`
over distinct real roots ( `(S1)`). -/
noncomputable def localSignSum (m p : ℝ[X]) (a b : ℝ) : ℤ :=
  ∑ α ∈ distinctRealRootsIn m a b, realSign (p.eval α)

/-- Telescoping induction over a sorted list of critical points `xs` in `(a, b)`:
relates `V(Rs, a) - V(Rs, b)` to the sum of single-point jumps across `xs`. -/
private lemma reduced_chain_telescope
    {m p Q₀ g : ℝ[X]} {c : ℝ} (hc : 0 < c) (hm : m ≠ 0) (hg : g ≠ 0)
    {Rs : List ℝ[X]} (hRchain : PosScaledPrsChain Rs) (hRne : Rs ≠ [])
    (hRlast : Rs.getLast hRne = 1)
    (hdiv_g : ∀ D : ℝ[X], (∀ P ∈ (Rs.map (g * ·)).take 2, D ∣ P) → D ∣ g)
    (hhead : g * Rs.head hRne = m)
    (hseed : C c * m.derivative * p = Q₀ * m + g * secondOrZero Rs) :
    ∀ (xs : List ℝ) (a b : ℝ),
      a < b →
      (Rs.head hRne).eval a ≠ 0 →
      (Rs.head hRne).eval b ≠ 0 →
      xs.Pairwise (· < ·) →
      (∀ x ∈ xs, a < x ∧ x < b) →
      (∀ R ∈ Rs, ∀ t, a < t → t < b → R.eval t = 0 → t ∈ xs) →
      signVariations (Rs.map (fun R => R.eval a)) - signVariations (Rs.map (fun R => R.eval b)) =
        (xs.map (fun α => if m.eval α = 0 then realSign (p.eval α) else 0)).sum
  | [], a, b, hab, ha, hb, _, _, hcover => by
      simp only [List.map_nil, List.sum_nil]
      have hno : ∀ R ∈ Rs, ∀ t, a < t → t < b → R.eval t ≠ 0 := by
        intro R hR t ht1 ht2 h0
        exact List.not_mem_nil (hcover R hR t ht1 ht2 h0)
      have hm1 : a < (a + b) / 2 := by linarith
      have hm2 : (a + b) / 2 < b := by linarith
      have hst_a := reduced_chain_eval_sturmList hRchain hRne hRlast a ha
      have hst_b := reduced_chain_eval_sturmList hRchain hRne hRlast b hb
      have hL : signVariations (Rs.map (fun R => R.eval ((a + b) / 2))) =
          signVariations (Rs.map (fun R => R.eval a)) := by
        refine signVariations_eq_of_sturm_perturbation hst_a ?_
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        refine List.forall₂_iff_get.mpr ⟨rfl, fun i hi _ => fun hne => ?_⟩
        exact poly_same_sign_left_endpoint hne (hno Rs[i] (List.getElem_mem hi)) ((a + b) / 2) hm1 hm2
      have hR : signVariations (Rs.map (fun R => R.eval ((a + b) / 2))) =
          signVariations (Rs.map (fun R => R.eval b)) := by
        refine signVariations_eq_of_sturm_perturbation hst_b ?_
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        refine List.forall₂_iff_get.mpr ⟨rfl, fun i hi _ => fun hne => ?_⟩
        exact poly_same_sign_right_endpoint hne (hno Rs[i] (List.getElem_mem hi)) ((a + b) / 2) hm1 hm2
      linarith
  | x :: rest, a, b, hab, ha, hb, hpair, hin, hcover => by
      simp only [List.pairwise_cons] at hpair
      rcases hpair with ⟨hx_lt_rest, hpair_rest⟩
      have hx_in := hin x (by simp)
      have hau : a < (a + x) / 2 := by linarith [hx_in.1]
      have hux : (a + x) / 2 < x := by linarith [hx_in.1]
      have hno_ax : ∀ R ∈ Rs, ∀ t, a < t → t < x → R.eval t ≠ 0 := by
        intro R hR t ht1 ht2 h0
        have hmem := hcover R hR t ht1 (lt_trans ht2 hx_in.2) h0
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hrest
        · linarith
        · linarith [hx_lt_rest t hrest]
      have hst_a := reduced_chain_eval_sturmList hRchain hRne hRlast a ha
      have hVa_Vu : signVariations (Rs.map (fun R => R.eval ((a + x) / 2))) =
          signVariations (Rs.map (fun R => R.eval a)) := by
        refine signVariations_eq_of_sturm_perturbation hst_a ?_
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        refine List.forall₂_iff_get.mpr ⟨rfl, fun i hi _ => fun hne => ?_⟩
        exact poly_same_sign_left_endpoint hne (hno_ax Rs[i] (List.getElem_mem hi)) ((a + x) / 2) hau hux
      match rest with
      | [] =>
          have hxv : x < (x + b) / 2 := by linarith [hx_in.2]
          have hvb : (x + b) / 2 < b := by linarith [hx_in.2]
          have hno_xb : ∀ R ∈ Rs, ∀ t, x < t → t < b → R.eval t ≠ 0 := by
            intro R hR t ht1 ht2 h0
            have hmem := hcover R hR t (lt_trans hx_in.1 ht1) ht2 h0
            simp only [List.mem_singleton] at hmem
            linarith
          have hst_b := reduced_chain_eval_sturmList hRchain hRne hRlast b hb
          have hVb_Vv : signVariations (Rs.map (fun R => R.eval ((x + b) / 2))) =
              signVariations (Rs.map (fun R => R.eval b)) := by
            refine signVariations_eq_of_sturm_perturbation hst_b ?_
            rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
            refine List.forall₂_iff_get.mpr ⟨rfl, fun i hi _ => fun hne => ?_⟩
            exact poly_same_sign_right_endpoint hne (hno_xb Rs[i] (List.getElem_mem hi)) ((x + b) / 2) hxv hvb
          have hjump := reduced_chain_single_jump hc hm hg hRchain hRne hRlast hdiv_g hhead hseed
            hux hxv
            (fun R hR t ht1 ht2 => hno_ax R hR t (lt_of_lt_of_le hau ht1) ht2)
            (fun R hR t ht1 ht2 => hno_xb R hR t ht1 (lt_of_le_of_lt ht2 hvb))
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          linarith
      | y :: rrest =>
          have hxy : x < y := hx_lt_rest y (by simp)
          have hy_in := hin y (by simp)
          have hxv : x < (x + y) / 2 := by linarith
          have hvy : (x + y) / 2 < y := by linarith
          have hvb : (x + y) / 2 < b := lt_trans hvy hy_in.2
          have hno_xy : ∀ R ∈ Rs, ∀ t, x < t → t < y → R.eval t ≠ 0 := by
            intro R hR t ht1 ht2 h0
            have hmem := hcover R hR t (lt_trans hx_in.1 ht1) (lt_trans ht2 hy_in.2) h0
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | rfl | hrr
            · linarith
            · linarith
            · have hy_lt := (List.pairwise_cons.mp hpair_rest).1 t hrr
              linarith
          have hjump := reduced_chain_single_jump hc hm hg hRchain hRne hRlast hdiv_g hhead hseed
            hux hxv
            (fun R hR t ht1 ht2 => hno_ax R hR t (lt_of_lt_of_le hau ht1) ht2)
            (fun R hR t ht1 ht2 => hno_xy R hR t ht1 (lt_of_le_of_lt ht2 hvy))
          have hR0v : (Rs.head hRne).eval ((x + y) / 2) ≠ 0 :=
            hno_xy (Rs.head hRne) (List.head_mem hRne) ((x + y) / 2) hxv hvy
          have hih := reduced_chain_telescope hc hm hg hRchain hRne hRlast hdiv_g hhead hseed
            (y :: rrest) ((x + y) / 2) b hvb hR0v hb hpair_rest
            (fun z hz => by
              simp only [List.mem_cons] at hz
              rcases hz with rfl | hrr
              · exact ⟨hvy, hy_in.2⟩
              · have hyz := (List.pairwise_cons.mp hpair_rest).1 z hrr
                exact ⟨lt_trans hvy hyz, (hin z (by simp [hrr])).2⟩)
            (fun R hR t ht1 ht2 h0 => by
              have hmem := hcover R hR t (lt_trans (lt_trans hx_in.1 hxv) ht1) ht2 h0
              simp only [List.mem_cons] at hmem
              rcases hmem with rfl | hrest
              · linarith
              · exact List.mem_cons.mpr hrest)
          simp only [List.map_cons, List.sum_cons] at hih ⊢
          linarith

/-- **Main Theorem: `Complex`-Free Positive-Scaled Signed-PRS Sturm-Tarski Soundness over `ℝ` ( H3b `(S1)-(S4)`):**
For ANY nonzero polynomial `m : ℝ[X]`, ANY `p : ℝ[X]`, rational/real bracket `a < b`
with `m.eval a ≠ 0` and `m.eval b ≠ 0`, positive seed scale `c > 0`, quotient `Q₀`,
and ANY positive-scaled signed PRS `Ps` (`PosScaledPrsChain Ps`) headed by `m`
and satisfying the seed identity `C c * m' * p = Q₀ * m + secondOrZero Ps`:
```
signVariations (Ps.map (eval a)) - signVariations (Ps.map (eval b))
  = ∑ α ∈ distinctRealRootsIn m a b, realSign (p.eval α).
```
Handles non-squarefree moduli, even-multiplicity roots, nonconstant terminal common
factors `P_k`, zero seeds, and interior endpoint zeros with ZERO `Complex` imports. -/
theorem signed_prs_tarski_sound
    {m p Q₀ : ℝ[X]} {c : ℝ} (hc : 0 < c) (hm : m ≠ 0)
    {Ps : List ℝ[X]} (hchain : PosScaledPrsChain Ps) (hne : Ps ≠ [])
    (hhead : Ps.head hne = m)
    (hseed : C c * m.derivative * p = Q₀ * m + secondOrZero Ps)
    {a b : ℝ} (hab : a < b) (ha : m.eval a ≠ 0) (hb : m.eval b ≠ 0) :
    signVariations (Ps.map (fun P => P.eval a)) - signVariations (Ps.map (fun P => P.eval b)) =
      localSignSum m p a b := by
  obtain ⟨g, Rs, hg, hmap, hRchain, ⟨hRne, hRlast⟩, hdiv_g⟩ := posScaledPrsChain_factor_last hchain
  have hhead_R : g * Rs.head hRne = m := by
    have h1 : (Rs.map (g * ·)).head (by simp [hRne]) = g * Rs.head hRne := by
      cases Rs with
      | nil => exact absurd rfl hRne
      | cons R _ => rfl
    rw [← h1]
    have h2 : (Rs.map (g * ·)).head (by simp [hRne]) = Ps.head hne := by
      cases hmap; rfl
    rw [h2, hhead]
  have hga : g.eval a ≠ 0 := by
    intro h0; apply ha; rw [← hhead_R, eval_mul, h0, zero_mul]
  have hgb : g.eval b ≠ 0 := by
    intro h0; apply hb; rw [← hhead_R, eval_mul, h0, zero_mul]
  have hR0a : (Rs.head hRne).eval a ≠ 0 := by
    intro h0; apply ha; rw [← hhead_R, eval_mul, h0, mul_zero]
  have hR0b : (Rs.head hRne).eval b ≠ 0 := by
    intro h0; apply hb; rw [← hhead_R, eval_mul, h0, mul_zero]
  have hVa : signVariations (Ps.map (fun P => P.eval a)) =
      signVariations (Rs.map (fun R => R.eval a)) := by
    have heq_list : Ps.map (fun P => P.eval a) = (Rs.map (fun R => R.eval a)).map (g.eval a * ·) := by
      rw [hmap, List.map_map, List.map_map]
      refine List.map_congr_left fun R _ => ?_
      simp
    rw [heq_list]
    exact signVariations_scale hga _
  have hVb : signVariations (Ps.map (fun P => P.eval b)) =
      signVariations (Rs.map (fun R => R.eval b)) := by
    have heq_list : Ps.map (fun P => P.eval b) = (Rs.map (fun R => R.eval b)).map (g.eval b * ·) := by
      rw [hmap, List.map_map, List.map_map]
      refine List.map_congr_left fun R _ => ?_
      simp
    rw [heq_list]
    exact signVariations_scale hgb _
  have hsecond : secondOrZero Ps = g * secondOrZero Rs := by
    rw [hmap]
    cases Rs with
    | nil => simp [secondOrZero]
    | cons R₀ rest =>
        cases rest with
        | nil => simp [secondOrZero]
        | cons R₁ rrest => rfl
  have hseed_R : C c * m.derivative * p = Q₀ * m + g * secondOrZero Rs := by
    rw [← hsecond]; exact hseed
  -- Collect all critical points in `(a, b)`: union of roots of `m` and every `R ∈ Rs`.
  let S : Finset ℝ :=
    (m.roots.toFinset ∪ Rs.foldr (fun R acc => R.roots.toFinset ∪ acc) ∅).filter (fun t => a < t ∧ t < b)
  let xs : List ℝ := S.sort (· ≤ ·)
  have hmem_xs : ∀ t : ℝ, t ∈ xs ↔ t ∈ S := fun t => Finset.mem_sort (· ≤ ·)
  have hnd : xs.Nodup := S.sort_nodup (· ≤ ·)
  have hpair : xs.Pairwise (· < ·) := by
    have hle : xs.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
    have hcomb : ∀ {l : List ℝ}, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·) := by
      intro l
      induction l with
      | nil => intro _ _; exact List.Pairwise.nil
      | cons z zs ih =>
          intro h1 h2
          rw [List.pairwise_cons] at h1 ⊢
          rw [List.nodup_cons] at h2
          refine ⟨fun w hw => lt_of_le_of_ne (h1.1 w hw) (fun heq => h2.1 (heq ▸ hw)), ih h1.2 h2.2⟩
    exact hcomb hle hnd
  have hmem_fold : ∀ {Ls : List ℝ[X]} {R : ℝ[X]} {t : ℝ},
      R ∈ Ls → t ∈ R.roots.toFinset → t ∈ Ls.foldr (fun P acc => P.roots.toFinset ∪ acc) ∅ := by
    intro Ls
    induction Ls with
    | nil => intro _ _ h; simp at h
    | cons P rest ih =>
        intro R t hR ht
        simp only [List.mem_cons] at hR
        simp only [List.foldr_cons, Finset.mem_union]
        rcases hR with rfl | hmem
        · left; exact ht
        · right; exact ih hmem ht
  have htele := reduced_chain_telescope hc hm hg hRchain hRne hRlast
    (fun D hD => hdiv_g D (by rwa [← hmap] at hD)) hhead_R hseed_R
    xs a b hab hR0a hR0b hpair
    (fun t ht => (Finset.mem_filter.mp ((hmem_xs t).mp ht)).2)
    (fun R hR t ht1 ht2 h0 => by
      rw [hmem_xs]
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ?_, ht1, ht2⟩
      have hR_ne := posScaledPrsChain_all_ne_zero hRchain R hR
      exact hmem_fold hR (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR_ne).mpr h0)))
  rw [hVa, hVb, htele]
  -- Convert the sorted list sum over `S` to `localSignSum m p a b`.
  have hsum_S :
      (xs.map (fun α => if m.eval α = 0 then realSign (p.eval α) else 0)).sum =
        ∑ α ∈ S, (if m.eval α = 0 then realSign (p.eval α) else 0) := by
    rw [← List.sum_toFinset _ hnd]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext t
    simp [List.mem_toFinset, hmem_xs]
  rw [hsum_S]
  unfold localSignSum distinctRealRootsIn
  have hsub : m.roots.toFinset.filter (fun α => a < α ∧ α < b) ⊆ S := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨hm_r, hlt⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hm_r, hlt⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun α hα => ?_
    have hm_r := (Finset.mem_filter.mp hα).1
    have h0 : m.eval α = 0 := (Polynomial.mem_roots hm).mp (Multiset.mem_toFinset.mp hm_r)
    rw [if_pos h0]
  · intro α hαS hαnot
    split_ifs with hm0
    · exfalso
      apply hαnot
      exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hm).mpr hm0),
        (Finset.mem_filter.mp hαS).2⟩
    · rfl

/-- **Isolated Real-Root Sign Certification Corollary:**
When the root-count signed PRS returns `1` (`localSignSum m 1 a b = 1`), `m` has a
UNIQUE distinct real root `α ∈ (a, b)` (regardless of multiplicity), and the sign-query
signed PRS returns `1`, `0`, or `-1` iff `p.eval α > 0`, `= 0`, or `< 0`, respectively. -/
theorem isolated_root_sign_of_signed_prs
    {m p : ℝ[X]} (hm : m ≠ 0) {a b : ℝ}
    (hcount : localSignSum m 1 a b = 1) :
    ∃! α : ℝ, a < α ∧ α < b ∧ m.eval α = 0 ∧
      (localSignSum m p a b = realSign (p.eval α)) := by
  have hcard : (distinctRealRootsIn m a b).card = 1 := by
    have hsum1 : localSignSum m 1 a b = ((distinctRealRootsIn m a b).card : ℤ) := by
      unfold localSignSum
      have h1 : ∀ α ∈ distinctRealRootsIn m a b, realSign ((1 : ℝ[X]).eval α) = 1 := by
        intro α _
        simp [realSign_pos (zero_lt_one' ℝ)]
      rw [Finset.sum_congr rfl h1]
      simp
    omega
  obtain ⟨α, hα_eq⟩ := Finset.card_eq_one.mp hcard
  have hα_mem : α ∈ distinctRealRootsIn m a b := by rw [hα_eq]; simp
  rcases Finset.mem_filter.mp hα_mem with ⟨hroot_fin, ha_α, hα_b⟩
  have hroot : m.eval α = 0 := (Polynomial.mem_roots hm).mp (Multiset.mem_toFinset.mp hroot_fin)
  have hsign : localSignSum m p a b = realSign (p.eval α) := by
    unfold localSignSum
    rw [hα_eq, Finset.sum_singleton]
  refine ⟨α, ⟨ha_α, hα_b, hroot, hsign⟩, ?_⟩
  intro β ⟨ha_β, hβ_b, hβ_root, _⟩
  have hβ_mem : β ∈ distinctRealRootsIn m a b :=
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hm).mpr hβ_root), ha_β, hβ_b⟩
  rw [hα_eq, Finset.mem_singleton] at hβ_mem
  exact hβ_mem

/-! ## Section 5: Root-Sign-Sum Localization Identity `(H7)` -/

/-- Global distinct-real-root sign sum `∑_{α ∈ ℝ, m(α) = 0} sign(p(α))`. -/
noncomputable def globalSignSum (m p : ℝ[X]) : ℤ :=
  ∑ α ∈ m.roots.toFinset, realSign (p.eval α)

/-- Rational-bracket localization polynomial `κ(T) = (q T - a)(b - q T)` ( `(H7)`). -/
noncomputable def bracketSelector (a b q : ℝ) : ℝ[X] :=
  (C q * X - C a) * (C b - C q * X)

/-- ** `(H7)` Root-Sign-Sum Localization Identity:**
For `q > 0`, `a < b`, `m ≠ 0`, and `m(a/q) ≠ 0`, `m(b/q) ≠ 0`,
`2 * localSignSum m p (a/q) (b/q) = globalSignSum m p + globalSignSum m (p * κ)`
where `κ(T) = (q T - a)(b - q T)` is strictly positive on `(a/q, b/q)` and
strictly negative outside `[a/q, b/q]`.
(Pairing this identity with `verify_hermite_localized_sign_4x4` additionally
requires the Hermite-Sylvester theorem `sig(H_m(g)) = globalSignSum m g`.) -/
theorem localized_sign_sum_identity
    {m p : ℝ[X]} (hm : m ≠ 0) {a b q : ℝ} (hq : 0 < q) (hab : a < b)
    (ha : m.eval (a / q) ≠ 0) (hb : m.eval (b / q) ≠ 0) :
    2 * localSignSum m p (a / q) (b / q) =
      globalSignSum m p + globalSignSum m (p * bracketSelector a b q) := by
  unfold globalSignSum localSignSum distinctRealRootsIn
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ α ∈ m.roots.toFinset,
      realSign (p.eval α) + realSign ((p * bracketSelector a b q).eval α) =
        if a / q < α ∧ α < b / q then 2 * realSign (p.eval α) else 0 := by
    intro α hα
    have hmα : m.eval α = 0 := (Polynomial.mem_roots hm).mp (Multiset.mem_toFinset.mp hα)
    have hα_ne_a : α ≠ a / q := fun heq => ha (heq ▸ hmα)
    have hα_ne_b : α ≠ b / q := fun heq => hb (heq ▸ hmα)
    have hκ : (bracketSelector a b q).eval α = (q * α - a) * (b - q * α) := by
      simp [bracketSelector]
    rw [eval_mul, hκ]
    by_cases hin : a / q < α ∧ α < b / q
    · rw [if_pos hin]
      have h1 : 0 < q * α - a := by
        have := mul_lt_mul_of_pos_left hin.1 hq
        rw [mul_div_cancel₀ a hq.ne'] at this; linarith
      have h2 : 0 < b - q * α := by
        have := mul_lt_mul_of_pos_left hin.2 hq
        rw [mul_div_cancel₀ b hq.ne'] at this; linarith
      have hpos : 0 < (q * α - a) * (b - q * α) := mul_pos h1 h2
      by_cases hp0 : p.eval α = 0
      · simp [hp0, realSign_zero]
      · rcases lt_or_gt_of_ne hp0 with hp_neg | hp_pos
        · rw [realSign_neg hp_neg, realSign_neg (mul_neg_of_neg_of_pos hp_neg hpos)]; ring
        · rw [realSign_pos hp_pos, realSign_pos (mul_pos hp_pos hpos)]; ring
    · rw [if_neg hin]
      have hout : α < a / q ∨ b / q < α := by
        by_contra hnot
        push Not at hnot
        have hlt1 : a / q < α := lt_of_le_of_ne hnot.1 hα_ne_a.symm
        have hlt2 : α < b / q := lt_of_le_of_ne hnot.2 hα_ne_b
        exact hin ⟨hlt1, hlt2⟩
      have hneg : (q * α - a) * (b - q * α) < 0 := by
        rcases hout with hlt | hgt
        · have h1 : q * α - a < 0 := by
            have := mul_lt_mul_of_pos_left hlt hq
            rw [mul_div_cancel₀ a hq.ne'] at this; linarith
          have h2 : 0 < b - q * α := by linarith
          exact mul_neg_of_neg_of_pos h1 h2
        · have h1 : 0 < q * α - a := by
            have := mul_lt_mul_of_pos_left hgt hq
            rw [mul_div_cancel₀ b hq.ne'] at this; linarith
          have h2 : b - q * α < 0 := by
            have := mul_lt_mul_of_pos_left hgt hq
            rw [mul_div_cancel₀ b hq.ne'] at this; linarith
          exact mul_neg_of_pos_of_neg h1 h2
      by_cases hp0 : p.eval α = 0
      · simp [hp0, realSign_zero]
      · rcases lt_or_gt_of_ne hp0 with hp_neg | hp_pos
        · rw [realSign_neg hp_neg, realSign_pos (mul_pos_of_neg_of_neg hp_neg hneg)]; ring
        · rw [realSign_pos hp_pos, realSign_neg (mul_neg_of_pos_of_neg hp_pos hneg)]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum]

end Max.Arithmetic.BernsteinAndSignedPrsSoundness
