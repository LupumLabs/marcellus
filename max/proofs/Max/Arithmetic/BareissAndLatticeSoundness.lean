import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of Tight Bareiss Clearing, Horner Interval Positivity, 3x3 Modular-Lattice Exclusion, and Handelman Certificates

This module provides completely `Complex`-free, spectral-free, `ZLattice`-free
soundness theorems backing the `#![no_std]` Tier-1 verifier kernels in
`crates/max-arith`:

1. `bareiss_tight_clearing_eq` and `scaled_gram_psd_of_bareiss_tight`:
   tight division-free, GCD-free Bareiss clearing using `c = ∏ p_j` and
   `w_t = ∏_{j ∉ {t - 1, t}} p_j` (cutting clearing degree from `r^2` to
   `r(r + 1) / 2`), certifying symmetric PSD over every linearly ordered field.
2. `horner_interval_pos_sound`, `scaled_gram_psd_of_nonneg_weights`, and
   `quotient_ldl_psd_sound`: exact cleared Horner interval enclosure over any
   closed bracket `[lo / den, hi / den]` (`den > 0`, `lo ≤ hi`, permitting exact
   rational point roots `lo = hi`), plus quotient-ring factorization evaluation
   and PSD soundness for arbitrary nonnegative diagonal weights (`d_t = 0` or
   `d_t(α) > 0`), backing `eval_horner_interval_pos` and `verify_domain_ldl_psd_4x4`.
3. `modular_lattice_box_3x3_sound`: pure-integer `Matrix (Fin 3) (Fin 3) ℤ`
   soundness of `verify_modular_lattice_box_3x3` via `Matrix.det`
   and `Matrix.mul_adjugate`, proving `L(q, r_1, r_2) ∩ Box(H) = {0}` with zero
   `ZLattice`, `Real`, or `Complex` imports.
4. `bernstein_sum_eq_forward_diff`, `handelman_forward_diff_sound`,
   `handelman_forward_diff_pos_sound`, `bernstein_coeffs_unique`, and
   `bernstein_elevate`: exact algebraic equivalence between the forward-difference
   coefficient checks performed by `verify_handelman_unit_interval` and the
   Bernstein representation identity, plus uniqueness and nonnegative degree
   elevation over any linearly ordered field of characteristic zero.
5. `e_power_bound_sound`: exact integer soundness of the non-strict `<=`
   fifth-exponent size reduction `verify_e_power_bound` ( H3a, proving
   the non-strict `<=` fix for `fixed_lattice_check.cpp:375`).
-/

namespace Max.Arithmetic.BareissAndLatticeSoundness

open scoped BigOperators Matrix

set_option autoImplicit false

/-! ## Section 1: Tight Division-Free Bareiss Clearing over Ordered Fields -/

/-- Previous pivot `p_{t - 1}` with the Bareiss convention `p_0 = 1`. -/
def prevPivot {K : Type*} [One K] {r : ℕ} (p : Fin r → K) (t : Fin r) : K :=
  if h : t.val = 0 then 1 else p ⟨t.val - 1, by omega⟩

/-- Bareiss rank-one step denominator `δ_t = p_{t - 1} * p_t`. -/
def bareissDelta {K : Type*} [Mul K] [One K] {r : ℕ} (p : Fin r → K) (t : Fin r) : K :=
  prevPivot p t * p t

/-- Tight division-free clearing scale `c_tight = ∏_{j < r} p_j` (degree `r(r+1)/2`
instead of `r^2`). -/
def bareissTightScale {K : Type*} [CommMonoid K] {r : ℕ} (p : Fin r → K) : K :=
  ∏ j : Fin r, p j

/-- Tight division-free weight `w_t = ∏_{j ∉ {t - 1, t}} p_j` for rank-one step `t`. -/
def bareissTightWeight {K : Type*} [CommMonoid K] {r : ℕ} (p : Fin r → K) (t : Fin r) : K :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin r => j ≠ t ∧ j.val + 1 ≠ t.val), p j

/-- Exact division-free identity `w_t * (p_{t - 1} * p_t) = ∏_{j < r} p_j` over any
commutative monoid (zero division, zero GCD). -/
theorem bareiss_tight_clearing_eq {K : Type*} [CommMonoid K] {r : ℕ}
    (p : Fin r → K) (t : Fin r) :
    bareissTightWeight p t * bareissDelta p t = bareissTightScale p := by
  unfold bareissTightWeight bareissDelta bareissTightScale prevPivot
  by_cases ht0 : t.val = 0
  · simp only [ht0, dite_true, one_mul]
    have hfilt :
        Finset.univ.filter (fun j : Fin r => j ≠ t ∧ j.val + 1 ≠ 0) =
          Finset.univ.erase t := by
      ext j
      simp [Finset.mem_erase]
    rw [hfilt, mul_comm]
    exact Finset.mul_prod_erase Finset.univ p (Finset.mem_univ t)
  · simp only [ht0, dite_false]
    let tprev : Fin r := ⟨t.val - 1, by omega⟩
    have hne : tprev ≠ t := by
      intro heq
      have := congrArg Fin.val heq
      simp only [tprev] at this
      omega
    have hfilt :
        Finset.univ.filter (fun j : Fin r => j ≠ t ∧ j.val + 1 ≠ t.val) =
          (Finset.univ.erase t).erase tprev := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun heq => h2 ?_, h1⟩
        have hv : j.val = t.val - 1 := congrArg Fin.val heq
        omega
      · rintro ⟨h1, h2⟩
        refine ⟨h2, fun hsucc => h1 ?_⟩
        exact Fin.ext (by dsimp [tprev]; omega)
    rw [hfilt]
    have hmem_prev : tprev ∈ Finset.univ.erase t :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ tprev⟩
    calc
      (∏ j ∈ (Finset.univ.erase t).erase tprev, p j) * (p tprev * p t)
          = (p tprev * ∏ j ∈ (Finset.univ.erase t).erase tprev, p j) * p t := by ac_rfl
      _ = (∏ j ∈ Finset.univ.erase t, p j) * p t := by
            rw [Finset.mul_prod_erase _ p hmem_prev]
      _ = p t * ∏ j ∈ Finset.univ.erase t, p j := mul_comm _ _
      _ = ∏ j : Fin r, p j := Finset.mul_prod_erase Finset.univ p (Finset.mem_univ t)

/-- Positive pivots imply positive tight clearing scale and positive tight weights
over any linearly ordered field. -/
lemma bareiss_tight_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {r : ℕ} {p : Fin r → K} (hp : ∀ j, 0 < p j) :
    0 < bareissTightScale p ∧ ∀ t, 0 < bareissTightWeight p t := by
  refine ⟨Finset.prod_pos fun j _ => hp j, fun t => Finset.prod_pos fun j _ => hp j⟩

/-- **General Scaled Gram PSD Soundness (Arbitrary Nonnegative Diagonal Weights):**
Over any linearly ordered field `K`, if `0 < scale`, `0 ≤ d t` for all `t`, and
`scale * B i j = ∑ t, L i t * d t * L j t`, then `B` is positive semidefinite. -/
theorem scaled_gram_psd_of_nonneg_weights
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n r : ℕ} (scale : K) (hscale : 0 < scale)
    (B : Matrix (Fin n) (Fin n) K) (L : Fin n → Fin r → K) (d : Fin r → K)
    (hd : ∀ t, 0 ≤ d t)
    (hrep : ∀ i j, scale * B i j = ∑ t : Fin r, L i t * d t * L j t)
    (x : Fin n → K) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, x i * B i j * x j := by
  have hscaled :
      scale * (∑ i : Fin n, ∑ j : Fin n, x i * B i j * x j) =
        ∑ t : Fin r, d t * (∑ i : Fin n, x i * L i t) ^ 2 := by
    calc
      scale * (∑ i : Fin n, ∑ j : Fin n, x i * B i j * x j)
          = ∑ i : Fin n, ∑ j : Fin n, x i * (scale * B i j) * x j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin n, ∑ j : Fin n,
            ∑ t : Fin r, d t * ((x i * L i t) * (x j * L j t)) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [hrep i j, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ t : Fin r, d t *
            (∑ i : Fin n, ∑ j : Fin n, (x i * L i t) * (x j * L j t)) := by
              rw [Finset.sum_comm]
              trans ∑ j : Fin n, ∑ t : Fin r, ∑ i : Fin n,
                d t * ((x i * L i t) * (x j * L j t))
              · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [Finset.mul_sum]
                trans ∑ i : Fin n, ∑ j : Fin n,
                  d t * ((x i * L i t) * (x j * L j t))
                · exact Finset.sum_comm
                · refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum]
      _ = ∑ t : Fin r, d t * (∑ i : Fin n, x i * L i t) ^ 2 := by
              refine Finset.sum_congr rfl fun t _ => ?_
              congr 1
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
  have hnonneg :
      0 ≤ scale * (∑ i : Fin n, ∑ j : Fin n, x i * B i j * x j) := by
    rw [hscaled]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (hd t) (sq_nonneg _)
  exact nonneg_of_mul_nonneg_right hnonneg hscale

/-- If `c_tight • B = ∑ t, w_tight t • (v_t v_t^T)` with positive pivots `p_j > 0`,
then `B` is positive semidefinite over any linearly ordered field `K`. -/
theorem scaled_gram_psd_of_bareiss_tight
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n r : ℕ} (p : Fin r → K) (hp : ∀ j, 0 < p j)
    (B : Matrix (Fin n) (Fin n) K) (L : Fin r → Fin n → K)
    (hrep : ∀ i j, bareissTightScale p * B i j =
      ∑ t : Fin r, bareissTightWeight p t * (L t i * L t j))
    (x : Fin n → K) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, x i * B i j * x j := by
  have ⟨hc_pos, hw_pos⟩ := bareiss_tight_pos hp
  refine scaled_gram_psd_of_nonneg_weights (bareissTightScale p) hc_pos B
    (fun i t => L t i) (bareissTightWeight p) (fun t => le_of_lt (hw_pos t))
    (fun i j => ?_) x
  rw [hrep i j]
  refine Finset.sum_congr rfl fun t _ => by ring

/-! ## Section 2: Cleared Horner Interval Positivity Soundness -/

/-- Horner polynomial evaluation of a coefficient list in descending-degree order
`[c_d, c_{d-1}, ..., c_0]`, matching `eval_horner_interval_pos`. -/
def hornerDesc {K : Type*} [Ring K] (α : K) : List K → K
  | [] => 0
  | c :: cs => cs.foldl (fun acc a => acc * α + a) c

/-- Exact cleared interval multiplication step: given `[iv_lo, iv_hi]` enclosing
`den^m * val`, returns `[next_lo, next_hi]` enclosing `den^(m+1) * (val * α + coeff)`
for all `α ∈ [lo / den, hi / den]`. -/
def hornerIntervalStep {K : Type*} [Ring K] [LinearOrder K]
    (lo hi den : K) (state : K × K × K) (coeff : K) : K × K × K :=
  let (ivLo, ivHi, denPow) := state
  let p00 := ivLo * lo
  let p01 := ivLo * hi
  let p10 := ivHi * lo
  let p11 := ivHi * hi
  let nextLo := min (min p00 p01) (min p10 p11)
  let nextHi := max (max p00 p01) (max p10 p11)
  let nextDen := denPow * den
  let term := coeff * nextDen
  (nextLo + term, nextHi + term, nextDen)

/-- Cleared Horner interval evaluator over a descending coefficient list. -/
def hornerIntervalDesc {K : Type*} [Ring K] [LinearOrder K]
    (lo hi den : K) : List K → K × K × K
  | [] => (0, 0, 1)
  | c :: cs => cs.foldl (hornerIntervalStep lo hi den) (c, c, 1)

private lemma interval_mul_mem {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b x y t u : K} (hax : a ≤ x) (hxb : x ≤ b) (hyt : y ≤ t) (htu : t ≤ u) :
    min (min (a * y) (a * u)) (min (b * y) (b * u)) ≤ x * t ∧
      x * t ≤ max (max (a * y) (a * u)) (max (b * y) (b * u)) := by
  have hlow : min (a * t) (b * t) ≤ x * t ∧ x * t ≤ max (a * t) (b * t) := by
    by_cases ht : 0 ≤ t
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hax ht),
        le_trans (mul_le_mul_of_nonneg_right hxb ht) (le_max_right _ _)⟩
    · have ht' : t ≤ 0 := le_of_not_ge ht
      exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hxb ht'),
        le_trans (mul_le_mul_of_nonpos_right hax ht') (le_max_left _ _)⟩
  have ha : min (a * y) (a * u) ≤ a * t ∧ a * t ≤ max (a * y) (a * u) := by
    by_cases ha0 : 0 ≤ a
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hyt ha0),
        le_trans (mul_le_mul_of_nonneg_left htu ha0) (le_max_right _ _)⟩
    · have ha0' : a ≤ 0 := le_of_not_ge ha0
      exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left htu ha0'),
        le_trans (mul_le_mul_of_nonpos_left hyt ha0') (le_max_left _ _)⟩
  have hb : min (b * y) (b * u) ≤ b * t ∧ b * t ≤ max (b * y) (b * u) := by
    by_cases hb0 : 0 ≤ b
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hyt hb0),
        le_trans (mul_le_mul_of_nonneg_left htu hb0) (le_max_right _ _)⟩
    · have hb0' : b ≤ 0 := le_of_not_ge hb0
      exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left htu hb0'),
        le_trans (mul_le_mul_of_nonpos_left hyt hb0') (le_max_left _ _)⟩
  constructor
  · exact le_trans (le_min (le_trans (min_le_left _ _) ha.1) (le_trans (min_le_right _ _) hb.1))
      hlow.1
  · exact le_trans hlow.2
      (max_le (le_trans ha.2 (le_max_left _ _)) (le_trans hb.2 (le_max_right _ _)))

private lemma hornerIntervalStep_invariant
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {lo hi den α : K} (hden : 0 < den)
    (hlo : lo ≤ α * den) (hhi : α * den ≤ hi)
    (cs : List K) (acc ivLo ivHi denPow : K)
    (hdp_pos : 0 < denPow)
    (hmem_lo : ivLo ≤ denPow * acc) (hmem_hi : denPow * acc ≤ ivHi) :
    let res := cs.foldl (hornerIntervalStep lo hi den) (ivLo, ivHi, denPow)
    let val := cs.foldl (fun a c => a * α + c) acc
    0 < res.2.2 ∧ res.1 ≤ res.2.2 * val ∧ res.2.2 * val ≤ res.2.1 := by
  induction cs generalizing acc ivLo ivHi denPow with
  | nil =>
      exact ⟨hdp_pos, hmem_lo, hmem_hi⟩
  | cons c cs ih =>
      simp only [List.foldl_cons]
      have hmul := interval_mul_mem hmem_lo hmem_hi hlo hhi
      have hnext_dp : 0 < denPow * den := mul_pos hdp_pos hden
      have hscaled :
          (denPow * den) * (acc * α + c) = (denPow * acc) * (α * den) + c * (denPow * den) := by
        ring
      have h1 :
          (hornerIntervalStep lo hi den (ivLo, ivHi, denPow) c).1 ≤
            (denPow * den) * (acc * α + c) := by
        dsimp [hornerIntervalStep]
        rw [hscaled]
        exact add_le_add hmul.1 le_rfl
      have h2 :
          (denPow * den) * (acc * α + c) ≤
            (hornerIntervalStep lo hi den (ivLo, ivHi, denPow) c).2.1 := by
        dsimp [hornerIntervalStep]
        rw [hscaled]
        exact add_le_add hmul.2 le_rfl
      exact ih (acc * α + c)
        (hornerIntervalStep lo hi den (ivLo, ivHi, denPow) c).1
        (hornerIntervalStep lo hi den (ivLo, ivHi, denPow) c).2.1
        (denPow * den) hnext_dp h1 h2

/-- **Horner Interval Positivity Soundness:**
If `den > 0`, `α ∈ [lo / den, hi / den]` (expressed denominator-free as
`lo ≤ α * den ∧ α * den ≤ hi`, explicitly permitting point roots `lo = hi`),
and the cleared Horner lower bound is strictly positive, then `0 < hornerDesc α cs`. -/
theorem horner_interval_pos_sound
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {lo hi den α : K} (hden : 0 < den)
    (hlo : lo ≤ α * den) (hhi : α * den ≤ hi)
    (cs : List K)
    (hpos : 0 < (hornerIntervalDesc lo hi den cs).1) :
    0 < hornerDesc α cs := by
  cases cs with
  | nil =>
      simp [hornerIntervalDesc] at hpos
  | cons c cs =>
      have hinv := hornerIntervalStep_invariant hden hlo hhi cs c c c 1
        one_pos (by simp) (by simp)
      have hdp : 0 < (hornerIntervalDesc lo hi den (c :: cs)).2.2 := hinv.1
      have hle : (hornerIntervalDesc lo hi den (c :: cs)).1 ≤
          (hornerIntervalDesc lo hi den (c :: cs)).2.2 * hornerDesc α (c :: cs) := hinv.2.1
      have hprod : 0 < (hornerIntervalDesc lo hi den (c :: cs)).2.2 * hornerDesc α (c :: cs) :=
        lt_of_lt_of_le hpos hle
      exact pos_of_mul_pos_right hprod (le_of_lt hdp)

/-- **Quotient-Ring `L D L^T` Evaluation & PSD Soundness (`verify_domain_ldl_psd_4x4`):**
At any root `α` of the modulus polynomial `m` (`m.eval α = 0`), if the quotient
factorization `scale * B_{ij} ≡ ∑_t L_{it} d_t L_{jt} (mod m)` holds, `scale(α) > 0`,
and every diagonal polynomial satisfies either `d_t = 0` or `d_t(α) > 0` (matching the
exact checks of `verify_domain_ldl_psd_4x4` with `horner_interval_pos_sound`), then
the evaluated matrix `B(α)_{ij} = (B i j).eval α` is positive semidefinite over `K`. -/
theorem quotient_ldl_psd_sound
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n r : ℕ} (m : Polynomial K) {α : K} (hroot : m.eval α = 0)
    (scale : Polynomial K) (hscale : 0 < scale.eval α)
    (B : Matrix (Fin n) (Fin n) (Polynomial K))
    (L : Fin n → Fin r → Polynomial K)
    (d : Fin r → Polynomial K)
    (hd : ∀ t : Fin r, d t = 0 ∨ 0 < (d t).eval α)
    (hmod : ∀ i j : Fin n, ∃ q : Polynomial K,
      scale * B i j - ∑ t : Fin r, L i t * d t * L j t = m * q)
    (x : Fin n → K) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, x i * (B i j).eval α * x j := by
  have hd_nonneg : ∀ t : Fin r, 0 ≤ (d t).eval α := fun t => by
    rcases hd t with h0 | hpos
    · rw [h0, Polynomial.eval_zero]
    · exact le_of_lt hpos
  refine scaled_gram_psd_of_nonneg_weights (scale.eval α) hscale
    (Matrix.of fun i j => (B i j).eval α)
    (fun i t => (L i t).eval α)
    (fun t => (d t).eval α)
    hd_nonneg
    (fun i j => ?_) x
  obtain ⟨q, hq⟩ := hmod i j
  have hev := congrArg (Polynomial.eval α) hq
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_finsetSum,
    hroot, zero_mul] at hev
  exact sub_eq_zero.mp hev

/-! ## Section 3: Pure-Integer 3x3 Modular-Lattice Box-Exclusion Soundness -/

/-- Homogeneous 3D modular lattice kernel
`L(q, r1, r2) = { x ∈ ℤ^3 : q ∣ r1 * x 0 + r2 * x 1 - x 2 }`. -/
def modKernel3 (q r1 r2 : ℤ) (x : Fin 3 → ℤ) : Prop :=
  q ∣ (r1 * x 0 + r2 * x 1 - x 2)

/-- Canonical basis matrix `C0` for `L(q, r1, r2)` with `C0.det = q`. -/
def canonicalKernelBasis (q r1 r2 : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, r1; 0, 1, r2; 0, 0, q]

lemma canonicalKernelBasis_det (q r1 r2 : ℤ) :
    (canonicalKernelBasis q r1 r2).det = q := by
  simp [canonicalKernelBasis, Matrix.det_fin_three]

/-- Every vector in `L(q, r1, r2)` is an integer row combination of `C0`. -/
lemma mem_modKernel3_eq_vecMul_canonical {q r1 r2 : ℤ} {x : Fin 3 → ℤ}
    (hx : modKernel3 q r1 r2 x) :
    ∃ u : Fin 3 → ℤ, x = u ᵥ* canonicalKernelBasis q r1 r2 := by
  rcases hx with ⟨k, hk⟩
  refine ⟨![x 0, x 1, -k], ?_⟩
  ext j
  fin_cases j
  · simp [canonicalKernelBasis, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  · simp [canonicalKernelBasis, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  · simp only [canonicalKernelBasis, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    change x 2 = x 0 * r1 + x 1 * r2 + -k * q
    linarith

/-- If every row of `B` lies in `L(q, r1, r2)`, then `B = T * C0` for an integer matrix `T`. -/
lemma basis_eq_mul_canonical {q r1 r2 : ℤ} (B : Matrix (Fin 3) (Fin 3) ℤ)
    (hrows : ∀ i : Fin 3, modKernel3 q r1 r2 (B i)) :
    ∃ T : Matrix (Fin 3) (Fin 3) ℤ, B = T * canonicalKernelBasis q r1 r2 := by
  choose u hu using fun i => mem_modKernel3_eq_vecMul_canonical (hrows i)
  refine ⟨Matrix.of u, ?_⟩
  ext i j
  have hi := congrFun (hu i) j
  simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using hi

/-- **Lattice-Basis Completeness (Zero `ZLattice`):**
If every row of `B ∈ ℤ^{3×3}` lies in `L(q, r1, r2)` and `|det(B)| = q > 0`,
then `ℤ^3 * B = L(q, r1, r2)` (every kernel vector is an integer row combination of `B`). -/
theorem modKernel3_eq_row_span {q r1 r2 : ℤ} (hq : 0 < q)
    (B : Matrix (Fin 3) (Fin 3) ℤ)
    (hrows : ∀ i : Fin 3, modKernel3 q r1 r2 (B i))
    (hdet : |B.det| = q)
    {x : Fin 3 → ℤ} (hx : modKernel3 q r1 r2 x) :
    ∃ z : Fin 3 → ℤ, x = z ᵥ* B := by
  obtain ⟨T, hBT⟩ := basis_eq_mul_canonical B hrows
  have hdet_eq : B.det = T.det * q := by
    rw [hBT, Matrix.det_mul, canonicalKernelBasis_det]
  have hTdet_abs : |T.det| = 1 := by
    rw [hdet_eq, abs_mul, abs_of_pos hq] at hdet
    nlinarith
  have hTdet_sq : T.det * T.det = 1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hTdet_abs with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  have hC0 : (T.det • T.adjugate) * B = canonicalKernelBasis q r1 r2 := by
    rw [hBT, ← Matrix.mul_assoc, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul,
      hTdet_sq, one_smul, Matrix.one_mul]
  obtain ⟨u, hu⟩ := mem_modKernel3_eq_vecMul_canonical hx
  refine ⟨u ᵥ* (T.det • T.adjugate), ?_⟩
  rw [hu, ← hC0, Matrix.vecMul_vecMul]

/-- **Pure-Integer Dual `L^1` Box Bound (Zero `Real`, Zero `ZLattice`):**
If `x = z ᵥ* B`, `|det(B)| = q > 0`, and `|x i| ≤ H i` for all `i`, then
`|z j| ≤ (∑ i, H i * |adj(B)_{ij}|) / q` for each `j : Fin 3`. -/
theorem dual_box_coord_bound {q : ℤ} (hq : 0 < q)
    (B : Matrix (Fin 3) (Fin 3) ℤ) (hdet : |B.det| = q)
    (H : Fin 3 → ℤ) (z : Fin 3 → ℤ)
    (hbox : ∀ i : Fin 3, |(z ᵥ* B) i| ≤ H i) (j : Fin 3) :
    |z j| ≤ (∑ i : Fin 3, H i * |B.adjugate i j|) / q := by
  have hmul : (z ᵥ* B) ᵥ* B.adjugate = B.det • z := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  have hj := congrFun hmul j
  simp only [Pi.smul_apply, smul_eq_mul] at hj
  have habs : q * |z j| ≤ ∑ i : Fin 3, H i * |B.adjugate i j| := by
    calc
      q * |z j| = |B.det| * |z j| := by rw [hdet]
      _ = |B.det * z j| := (abs_mul _ _).symm
      _ = |((z ᵥ* B) ᵥ* B.adjugate) j| := by rw [hj]
      _ = |∑ i : Fin 3, (z ᵥ* B) i * B.adjugate i j| := by
            simp [Matrix.vecMul, dotProduct]
      _ ≤ ∑ i : Fin 3, |(z ᵥ* B) i * B.adjugate i j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin 3, |(z ᵥ* B) i| * |B.adjugate i j| := by
            refine Finset.sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ∑ i : Fin 3, H i * |B.adjugate i j| := by
            refine Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (hbox i) (abs_nonneg _)
  exact (Int.le_ediv_iff_mul_le hq).mpr (by rw [mul_comm]; exact habs)

/-- **Mathematical Soundness Implication for 3x3 Modular-Lattice Box Exclusion:**
Proves the pure-integer mathematical consequence of the four checks performed by
`max_arith::diophantine_reduce::verify_modular_lattice_box_3x3`: if every row of `B`
lies in `L(q, r1, r2)`, `|det(B)| = q > 0`, and every nonzero `z` inside the finite
dual box `|z j| ≤ (∑ i, H i * |adj(B)_{ij}|) / q` escapes
`[-H_0, H_0] × [-H_1, H_1] × [-H_2, H_2]`, then `L(q, r1, r2) ∩ Box(H) = {0}`.
(Connecting the Charon/Aeneas-captured scan loop to `hescape` is the downstream
capture-bridge obligation.) -/
theorem modular_lattice_box_3x3_sound {q r1 r2 : ℤ} (hq : 0 < q)
    (B : Matrix (Fin 3) (Fin 3) ℤ) (H : Fin 3 → ℤ)
    (hrows : ∀ i : Fin 3, modKernel3 q r1 r2 (B i))
    (hdet : |B.det| = q)
    (hescape : ∀ z : Fin 3 → ℤ, z ≠ 0 →
      (∀ j : Fin 3, |z j| ≤ (∑ i : Fin 3, H i * |B.adjugate i j|) / q) →
      ∃ i : Fin 3, H i < |(z ᵥ* B) i|)
    {x : Fin 3 → ℤ} (hx : modKernel3 q r1 r2 x)
    (hbox : ∀ i : Fin 3, |x i| ≤ H i) :
    x = 0 := by
  obtain ⟨z, rfl⟩ := modKernel3_eq_row_span hq B hrows hdet hx
  by_cases hz : z = 0
  · subst hz
    ext j
    simp [Matrix.vecMul, dotProduct]
  · have hdual := fun j => dual_box_coord_bound hq B hdet H z hbox j
    obtain ⟨i, hi⟩ := hescape z hz hdual
    exact False.elim ((not_lt_of_ge (hbox i)) hi)

/-! ## Section 4: Denominator-Cleared Handelman/Bernstein Soundness -/

/-- **Handelman / Bernstein Unit-Interval Nonnegativity Soundness:**
Over any linearly ordered field `K`, if `0 < D`, `0 ≤ w j` for all `j ≤ d`, and
`D * f x = ∑_{j=0}^d w j * binom(d, j) * x^j * (1 - x)^(d - j)`, then
`0 ≤ f x` for every `x ∈ [0, 1]`. -/
theorem handelman_unit_interval_sound
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : ℕ} {D : K} (hD : 0 < D) (w : ℕ → K) (hw : ∀ j ≤ d, 0 ≤ w j)
    (f : K → K)
    (hrep : ∀ x : K, D * f x =
      ∑ j ∈ Finset.range (d + 1), w j * (Nat.choose d j : K) * x ^ j * (1 - x) ^ (d - j))
    {x : K} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ f x := by
  have h1mx : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hsum : 0 ≤ D * f x := by
    rw [hrep x]
    refine Finset.sum_nonneg fun j hj => ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : 0 ≤ w j * (Nat.choose d j : K) := mul_nonneg (hw j hjd) (Nat.cast_nonneg _)
    have h2 : 0 ≤ w j * (Nat.choose d j : K) * x ^ j := mul_nonneg h1 (pow_nonneg hx0 j)
    exact mul_nonneg h2 (pow_nonneg h1mx (d - j))
  exact nonneg_of_mul_nonneg_right hsum hD

/-- **Quantitative Handelman / Bernstein Lower Bound Soundness:**
If every Bernstein weight satisfies `m ≤ w j` and `0 < D`, then `m / D ≤ f x`
for every `x ∈ [0, 1]` via the partition of unity `∑_{j=0}^d binom(d, j) x^j (1 - x)^(d - j) = 1`. -/
theorem handelman_unit_interval_lower_bound
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : ℕ} {D m : K} (hD : 0 < D)
    (w : ℕ → K) (hw : ∀ j ≤ d, m ≤ w j)
    (f : K → K)
    (hrep : ∀ x : K, D * f x =
      ∑ j ∈ Finset.range (d + 1), w j * (Nat.choose d j : K) * x ^ j * (1 - x) ^ (d - j))
    {x : K} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    m / D ≤ f x := by
  have h1mx : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hpou :
      ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : K) * x ^ j * (1 - x) ^ (d - j) = 1 := by
    calc
      ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : K) * x ^ j * (1 - x) ^ (d - j)
          = ∑ j ∈ Finset.range (d + 1), x ^ j * (1 - x) ^ (d - j) * (Nat.choose d j : K) :=
            Finset.sum_congr rfl fun j _ => by ring
      _ = (x + (1 - x)) ^ d := (add_pow x (1 - x) d).symm
      _ = 1 := by rw [add_sub_cancel, one_pow]
  have hge : m ≤ D * f x := by
    calc
      m = m * 1 := (mul_one m).symm
      _ = m * ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : K) * x ^ j * (1 - x) ^ (d - j) := by
            rw [hpou]
      _ = ∑ j ∈ Finset.range (d + 1), m * (Nat.choose d j : K) * x ^ j * (1 - x) ^ (d - j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j ∈ Finset.range (d + 1), w j * (Nat.choose d j : K) * x ^ j * (1 - x) ^ (d - j) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hnonneg : 0 ≤ (Nat.choose d j : K) * x ^ j * (1 - x) ^ (d - j) :=
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 j))
                (pow_nonneg h1mx (d - j))
            have hstep := mul_le_mul_of_nonneg_right (hw j hjd) hnonneg
            linarith [show m * ((Nat.choose d j : K) * x ^ j * (1 - x) ^ (d - j)) =
              m * (Nat.choose d j : K) * x ^ j * (1 - x) ^ (d - j) by ring,
              show w j * ((Nat.choose d j : K) * x ^ j * (1 - x) ^ (d - j)) =
              w j * (Nat.choose d j : K) * x ^ j * (1 - x) ^ (d - j) by ring]
      _ = D * f x := (hrep x).symm
  rw [div_le_iff₀ hD]
  linarith

/-- **Strict Handelman / Bernstein Positivity Corollary:**
If `0 < m ≤ w j` for all `j ≤ d` and `0 < D`, then `0 < f x` on `[0, 1]`. -/
theorem handelman_unit_interval_pos_sound
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : ℕ} {D m : K} (hD : 0 < D) (hm : 0 < m)
    (w : ℕ → K) (hw : ∀ j ≤ d, m ≤ w j)
    (f : K → K)
    (hrep : ∀ x : K, D * f x =
      ∑ j ∈ Finset.range (d + 1), w j * (Nat.choose d j : K) * x ^ j * (1 - x) ^ (d - j))
    {x : K} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < f x :=
  lt_of_lt_of_le (div_pos hm hD) (handelman_unit_interval_lower_bound hD w hw f hrep hx0 hx1)

/-- **Exact Forward-Difference Monomial Expansion of a Bernstein Sum:**
Over any commutative ring `R`, expanding `(1 - x)^(d - j)` and applying the binomial
absorption identity `choose d j * choose (d - j) (m - j) = choose d m * choose m j`
identifies the Bernstein representation directly with the forward-difference
monomial coefficients checked by `verify_handelman_unit_interval`. -/
theorem bernstein_sum_eq_forward_diff
    {R : Type*} [CommRing R] (d : ℕ) (w : ℕ → R) (x : R) :
    ∑ j ∈ Finset.range (d + 1),
      w j * (Nat.choose d j : R) * x ^ j * (1 - x) ^ (d - j) =
    ∑ m ∈ Finset.range (d + 1),
      ((Nat.choose d m : R) *
        ∑ j ∈ Finset.range (m + 1),
          ((-1 : R) ^ (m - j) * (Nat.choose m j : R) * w j)) * x ^ m := by
  have hexpand :
      ∀ j ∈ Finset.range (d + 1),
        w j * (Nat.choose d j : R) * x ^ j * (1 - x) ^ (d - j) =
        ∑ k ∈ Finset.range (d - j + 1),
          w j * (Nat.choose d j : R) * (Nat.choose (d - j) k : R) * (-1 : R) ^ k * x ^ (j + k) := by
    intro j _
    have hpow : (1 - x) ^ (d - j) =
        ∑ k ∈ Finset.range (d - j + 1), (-x) ^ k * (1 : R) ^ (d - j - k) * (Nat.choose (d - j) k : R) := by
      simpa [sub_eq_add_neg, add_comm] using add_pow (-x) (1 : R) (d - j)
    rw [hpow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hneg : (-x) ^ k = (-1 : R) ^ k * x ^ k := by
      rw [neg_eq_neg_one_mul, mul_pow]
    rw [hneg, one_pow, mul_one, pow_add]
    ring
  rw [Finset.sum_congr rfl hexpand]
  -- Reindex `(j, k)` with `j ≤ d, k ≤ d - j` to `(m, j)` with `m = j + k ≤ d, j ≤ m`
  let f : ℕ → ℕ → R := fun m j =>
    w j * (Nat.choose d j : R) * (Nat.choose (d - j) (m - j) : R) * (-1 : R) ^ (m - j) * x ^ m
  have hreidx :
      ∑ j ∈ Finset.range (d + 1),
        ∑ k ∈ Finset.range (d - j + 1),
          w j * (Nat.choose d j : R) * (Nat.choose (d - j) k : R) * (-1 : R) ^ k * x ^ (j + k) =
      ∑ j ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 1),
        if j ≤ m then f m j else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    symm
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun m _ => m - j) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      exact Finset.mem_range.mpr (by omega)
    · intro m1 hm1 m2 hm2 hsub
      simp only [Finset.mem_filter, Finset.mem_range] at hm1 hm2
      omega
    · intro k hk
      have hk' : k < d - j + 1 := Finset.mem_range.mp hk
      refine ⟨j + k, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      have hjk : j + (m - j) = m := Nat.add_sub_of_le hm.2
      simp [f, hjk]
  rw [hreidx, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hfilter :
      (∑ j ∈ Finset.range (d + 1), if j ≤ m then f m j else 0) =
      ∑ j ∈ Finset.range (m + 1), f m j := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hbinom : Nat.choose d j * Nat.choose (d - j) (m - j) = Nat.choose d m * Nat.choose m j :=
    (Nat.choose_mul (n := d) (k := m) (s := j) hjm).symm
  have hbinomR : (Nat.choose d j : R) * (Nat.choose (d - j) (m - j) : R) =
      (Nat.choose d m : R) * (Nat.choose m j : R) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, hbinom]
  dsimp only [f]
  calc
    w j * (Nat.choose d j : R) * (Nat.choose (d - j) (m - j) : R) * (-1 : R) ^ (m - j) * x ^ m
        = w j * ((Nat.choose d j : R) * (Nat.choose (d - j) (m - j) : R)) * (-1 : R) ^ (m - j) * x ^ m := by
          ring
    _ = w j * ((Nat.choose d m : R) * (Nat.choose m j : R)) * (-1 : R) ^ (m - j) * x ^ m := by
          rw [hbinomR]
    _ = (Nat.choose d m : R) * ((-1 : R) ^ (m - j) * (Nat.choose m j : R) * w j) * x ^ m := by
          ring

/-- **Direct Soundness of `verify_handelman_unit_interval` Forward-Difference Checks:**
Derives the Bernstein polynomial identity directly from the exact forward-difference
coefficient equalities checked by `verify_handelman_unit_interval`, certifying
`0 ≤ ∑_{m ≤ d} a_m x^m` for every `x ∈ [0, 1]` over any linearly ordered field `K`. -/
theorem handelman_forward_diff_sound
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : ℕ} {D : K} (hD : 0 < D) (a w : ℕ → K) (hw : ∀ j ≤ d, 0 ≤ w j)
    (hcheck : ∀ m ≤ d,
      D * a m =
        (Nat.choose d m : K) *
          ∑ j ∈ Finset.range (m + 1), ((-1 : K) ^ (m - j) * (Nat.choose m j : K) * w j))
    {x : K} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ ∑ m ∈ Finset.range (d + 1), a m * x ^ m := by
  refine handelman_unit_interval_sound hD w hw (fun y => ∑ m ∈ Finset.range (d + 1), a m * y ^ m)
    (fun y => ?_) hx0 hx1
  rw [bernstein_sum_eq_forward_diff d w y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [← mul_assoc, hcheck m hmd]

/-- **Strict Positivity Soundness from Forward-Difference Checks:** -/
theorem handelman_forward_diff_pos_sound
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : ℕ} {D lb : K} (hD : 0 < D) (hlb : 0 < lb)
    (a w : ℕ → K) (hw : ∀ j ≤ d, lb ≤ w j)
    (hcheck : ∀ m ≤ d,
      D * a m =
        (Nat.choose d m : K) *
          ∑ j ∈ Finset.range (m + 1), ((-1 : K) ^ (m - j) * (Nat.choose m j : K) * w j))
    {x : K} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < ∑ m ∈ Finset.range (d + 1), a m * x ^ m := by
  refine handelman_unit_interval_pos_sound hD hlb w hw
    (fun y => ∑ m ∈ Finset.range (d + 1), a m * y ^ m) (fun y => ?_) hx0 hx1
  rw [bernstein_sum_eq_forward_diff d w y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [← mul_assoc, hcheck m hmd]

/-- **Uniqueness of Degree-`d` Bernstein Coefficients (`Polynomial K`, `CharZero K`):**
If two weight sequences `w, w'` yield the same polynomial of degree at most `d` in
the Bernstein basis `{choose d j * X^j * (1 - X)^(d - j)}`, then `w j = w' j` for
all `j ≤ d`. Proved via `bernstein_sum_eq_forward_diff` and strong induction on `j`. -/
theorem bernstein_coeffs_unique
    {K : Type*} [Field K] [CharZero K] {d : ℕ} (w w' : ℕ → K)
    (heq :
      ∑ j ∈ Finset.range (d + 1),
        Polynomial.C (w j) * Polynomial.C (Nat.choose d j : K) *
          Polynomial.X ^ j * (1 - Polynomial.X) ^ (d - j) =
      ∑ j ∈ Finset.range (d + 1),
        Polynomial.C (w' j) * Polynomial.C (Nat.choose d j : K) *
          Polynomial.X ^ j * (1 - Polynomial.X) ^ (d - j)) :
    ∀ j ≤ d, w j = w' j := by
  have hconv : ∀ u : ℕ → K,
      ∑ j ∈ Finset.range (d + 1),
        Polynomial.C (u j) * Polynomial.C (Nat.choose d j : K) *
          Polynomial.X ^ j * (1 - Polynomial.X) ^ (d - j) =
      ∑ m ∈ Finset.range (d + 1),
        Polynomial.C ((Nat.choose d m : K) *
          ∑ j ∈ Finset.range (m + 1), ((-1 : K) ^ (m - j) * (Nat.choose m j : K) * u j)) *
          Polynomial.X ^ m := by
    intro u
    have h := bernstein_sum_eq_forward_diff (R := Polynomial K) d (fun j => Polynomial.C (u j)) Polynomial.X
    simpa only [map_natCast, map_neg, map_one, map_pow, map_mul, map_sum] using h
  rw [hconv w, hconv w'] at heq
  have hdiff : ∀ m ≤ d,
      ∑ j ∈ Finset.range (m + 1), ((-1 : K) ^ (m - j) * (Nat.choose m j : K) * w j) =
      ∑ j ∈ Finset.range (m + 1), ((-1 : K) ^ (m - j) * (Nat.choose m j : K) * w' j) := by
    intro m hmd
    have hcm := congrArg (fun p : Polynomial K => p.coeff m) heq
    have hcoeff_sum : ∀ c : ℕ → K,
        (∑ k ∈ Finset.range (d + 1), Polynomial.C (c k) * Polynomial.X ^ k).coeff m = c m := by
      intro c
      rw [Polynomial.finsetSum_coeff]
      simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hmd)]
    rw [hcoeff_sum, hcoeff_sum] at hcm
    have hpos : (Nat.choose d m : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hmd))
    exact mul_left_cancel₀ hpos hcm
  intro j hjd
  induction j using Nat.strong_induction_on with
  | h m ih =>
    have hm := hdiff m hjd
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at hm
    have hprev :
        ∑ k ∈ Finset.range m, ((-1 : K) ^ (m - k) * (Nat.choose m k : K) * w k) =
        ∑ k ∈ Finset.range m, ((-1 : K) ^ (m - k) * (Nat.choose m k : K) * w' k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k < m := Finset.mem_range.mp hk
      rw [ih k hkm (le_trans (le_of_lt hkm) hjd)]
    rw [hprev] at hm
    have hlast := add_left_cancel hm
    simpa [Nat.sub_self, Nat.choose_self] using hlast

/-- **One-Step Nonnegative Bernstein Degree Elevation:**
Multiplying a degree-`d` Bernstein representation by `1 = X + (1 - X)` elevates it
to an exact degree-`(d + 1)` Bernstein representation whose weights are convex
combinations `(k * w (k - 1) + (d + 1 - k) * w k) / (d + 1)`, preserving nonnegativity. -/
theorem bernstein_elevate_one
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : ℕ} (w : ℕ → K) (hw : ∀ j ≤ d, 0 ≤ w j) :
    ∃ w' : ℕ → K, (∀ k ≤ d + 1, 0 ≤ w' k) ∧
      ∑ k ∈ Finset.range (d + 2),
        Polynomial.C (w' k) * Polynomial.C (Nat.choose (d + 1) k : K) *
          Polynomial.X ^ k * (1 - Polynomial.X) ^ (d + 1 - k) =
      ∑ j ∈ Finset.range (d + 1),
        Polynomial.C (w j) * Polynomial.C (Nat.choose d j : K) *
          Polynomial.X ^ j * (1 - Polynomial.X) ^ (d - j) := by
  let w' : ℕ → K := fun k =>
    if k = 0 then w 0
    else if k = d + 1 then w d
    else ((k : K) * w (k - 1) + ((d + 1 - k : ℕ) : K) * w k) / ((d + 1 : ℕ) : K)
  refine ⟨w', ?_, ?_⟩
  · intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp [w', hw 0 (Nat.zero_le d)]
    · by_cases hkd : k = d + 1
      · subst hkd; simp [w', hw d le_rfl]
      · simp only [w', hk0, hkd, ↓reduceIte]
        have hkm1 : k - 1 ≤ d := by omega
        have hkd' : k ≤ d := by omega
        have hnum : 0 ≤ (k : K) * w (k - 1) + ((d + 1 - k : ℕ) : K) * w k :=
          add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw (k - 1) hkm1))
            (mul_nonneg (Nat.cast_nonneg _) (hw k hkd'))
        have hden : (0 : K) ≤ ((d + 1 : ℕ) : K) := Nat.cast_nonneg _
        exact div_nonneg hnum hden
  · have hscale : ∀ k ≤ d + 1,
        w' k * (Nat.choose (d + 1) k : K) =
          (if k = 0 then 0 else w (k - 1) * (Nat.choose d (k - 1) : K)) +
          (if k = d + 1 then 0 else w k * (Nat.choose d k : K)) := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0; simp [w']
      · by_cases hkd : k = d + 1
        · subst hkd; simp [w']
        · simp only [w', hk0, hkd, ↓reduceIte]
          have hpos : ((d + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
          have h1 : k * Nat.choose (d + 1) k = (d + 1) * Nat.choose d (k - 1) := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
            have h := Nat.add_one_mul_choose_eq d m
            simpa [Nat.succ_eq_add_one, Nat.mul_comm] using h.symm
          have h2 : (d + 1 - k) * Nat.choose (d + 1) k = (d + 1) * Nat.choose d k := by
            have hk_le : k ≤ d := by omega
            have h := Nat.choose_mul_succ_eq d k
            -- `(d + 1) * choose d k = (d + 1 - k) * choose (d + 1) k`
            have hsub : d + 1 - k = d - k + 1 := by omega
            have hsym := Nat.choose_symm hk_le
            have hsym2 := Nat.choose_symm hk
            have hstep := Nat.add_one_mul_choose_eq d (d - k)
            have hsub2 : d + 1 - (d - k + 1) = k := by omega
            rw [hsub]
            calc
              (d - k + 1) * Nat.choose (d + 1) k
                  = (d - k + 1) * Nat.choose (d + 1) (d + 1 - k) := by rw [hsym2]
              _ = (d - k + 1) * Nat.choose (d + 1) (d - k + 1) := by rw [hsub]
              _ = (d + 1) * Nat.choose d (d - k) := by
                    simpa [Nat.mul_comm] using hstep.symm
              _ = (d + 1) * Nat.choose d k := by rw [hsym]
          have h1K : (k : K) * (Nat.choose (d + 1) k : K) =
              ((d + 1 : ℕ) : K) * (Nat.choose d (k - 1) : K) := by exact_mod_cast h1
          have h2K : ((d + 1 - k : ℕ) : K) * (Nat.choose (d + 1) k : K) =
              ((d + 1 : ℕ) : K) * (Nat.choose d k : K) := by exact_mod_cast h2
          field_simp [hpos]
          calc
            ((k : K) * w (k - 1) + ((d + 1 - k : ℕ) : K) * w k) * (Nat.choose (d + 1) k : K)
                = w (k - 1) * ((k : K) * (Nat.choose (d + 1) k : K)) +
                  w k * (((d + 1 - k : ℕ) : K) * (Nat.choose (d + 1) k : K)) := by ring
            _ = w (k - 1) * (((d + 1 : ℕ) : K) * (Nat.choose d (k - 1) : K)) +
                w k * (((d + 1 : ℕ) : K) * (Nat.choose d k : K)) := by rw [h1K, h2K]
            _ = ((d + 1 : ℕ) : K) *
                (w (k - 1) * (Nat.choose d (k - 1) : K) + w k * (Nat.choose d k : K)) := by ring
    have hlhs :
        ∑ k ∈ Finset.range (d + 2),
          Polynomial.C (w' k) * Polynomial.C (Nat.choose (d + 1) k : K) *
            Polynomial.X ^ k * (1 - Polynomial.X) ^ (d + 1 - k) =
        ∑ k ∈ Finset.range (d + 2),
          Polynomial.C (if k = 0 then 0 else w (k - 1) * (Nat.choose d (k - 1) : K)) *
            Polynomial.X ^ k * (1 - Polynomial.X) ^ (d + 1 - k) +
        ∑ k ∈ Finset.range (d + 2),
          Polynomial.C (if k = d + 1 then 0 else w k * (Nat.choose d k : K)) *
            Polynomial.X ^ k * (1 - Polynomial.X) ^ (d + 1 - k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkd : k ≤ d + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← map_mul, hscale k hkd, map_add]
      ring
    rw [hlhs]
    have hsum1 :
        ∑ k ∈ Finset.range (d + 2),
          Polynomial.C (if k = 0 then 0 else w (k - 1) * (Nat.choose d (k - 1) : K)) *
            Polynomial.X ^ k * (1 - Polynomial.X) ^ (d + 1 - k) =
        Polynomial.X * ∑ j ∈ Finset.range (d + 1),
          Polynomial.C (w j) * Polynomial.C (Nat.choose d j : K) *
            Polynomial.X ^ j * (1 - Polynomial.X) ^ (d - j) := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [↓reduceIte, map_zero, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, pow_succ]
      ring
    have hsum2 :
        ∑ k ∈ Finset.range (d + 2),
          Polynomial.C (if k = d + 1 then 0 else w k * (Nat.choose d k : K)) *
            Polynomial.X ^ k * (1 - Polynomial.X) ^ (d + 1 - k) =
        (1 - Polynomial.X) * ∑ j ∈ Finset.range (d + 1),
          Polynomial.C (w j) * Polynomial.C (Nat.choose d j : K) *
            Polynomial.X ^ j * (1 - Polynomial.X) ^ (d - j) := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      simp only [↓reduceIte, map_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne : j ≠ d + 1 := by omega
      have hsub : d + 1 - j = (d - j) + 1 := by omega
      simp only [hne, ↓reduceIte, hsub, map_mul, pow_succ]
      ring
    rw [hsum1, hsum2]
    ring

/-- **Arbitrary Nonnegative Bernstein Degree Elevation (`d ≤ M`):**
Any nonnegative degree-`d` Bernstein representation elevates to an exact
nonnegative degree-`M` Bernstein representation for every `M ≥ d`. -/
theorem bernstein_elevate
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d M : ℕ} (hdM : d ≤ M) (w : ℕ → K) (hw : ∀ j ≤ d, 0 ≤ w j) :
    ∃ w' : ℕ → K, (∀ k ≤ M, 0 ≤ w' k) ∧
      ∑ k ∈ Finset.range (M + 1),
        Polynomial.C (w' k) * Polynomial.C (Nat.choose M k : K) *
          Polynomial.X ^ k * (1 - Polynomial.X) ^ (M - k) =
      ∑ j ∈ Finset.range (d + 1),
        Polynomial.C (w j) * Polynomial.C (Nat.choose d j : K) *
          Polynomial.X ^ j * (1 - Polynomial.X) ^ (d - j) := by
  induction hdM with
  | refl => exact ⟨w, hw, rfl⟩
  | @step m hdm ih =>
    obtain ⟨wm, hwm, heqm⟩ := ih
    obtain ⟨wm1, hwm1, heqm1⟩ := bernstein_elevate_one wm hwm
    exact ⟨wm1, hwm1, heqm1.trans heqm⟩

/-! ## Section 5: Fifth-Exponent Size Reduction Soundness (Fixed `<=`) -/

private lemma pow_lt_pow_of_base_lt {a b k : ℕ} (hab : a < b) (hk : 0 < k) :
    a ^ k < b ^ k :=
  Nat.pow_lt_pow_left hab (Nat.ne_of_gt hk)

/-- **Exact Soundness of `verify_e_power_bound`:**
Proves that the non-strict inequalities `216 * (a_cap + 1) + 341 * b_cap ≤ 744 * (e_cap + 1)`
and `8784 + 20336 * c_cap + 24583 * d_cap ≤ 30256 * (e_cap + 1)` strictly enforce
`e ≤ e_cap` for every solution with `11 ^ e ≤ 2 * max (2 ^ a * 3 ^ b) (5 ^ c * 7 ^ d)`. -/
theorem e_power_bound_sound
    {a b c d e a_cap b_cap c_cap d_cap e_cap : ℕ}
    (ha : a ≤ a_cap) (hb : b ≤ b_cap) (hc : c ≤ c_cap) (hd : d ≤ d_cap)
    (hsize : 11 ^ e ≤ 2 * (2 ^ a * 3 ^ b) ∨ 11 ^ e ≤ 2 * (5 ^ c * 7 ^ d))
    (hfa : 216 * (a_cap + 1) + 341 * b_cap ≤ 744 * (e_cap + 1))
    (hfb : 8784 + 20336 * c_cap + 24583 * d_cap ≤ 30256 * (e_cap + 1)) :
    e ≤ e_cap := by
  have h2 : (2 : ℕ) ^ 31 < 11 ^ 9 := by norm_num
  have h3 : (3 : ℕ) ^ 24 < 11 ^ 11 := by norm_num
  have h5 : (5 : ℕ) ^ 61 < 11 ^ 41 := by norm_num
  have h7 : (7 : ℕ) ^ 16 < 11 ^ 13 := by norm_num
  have h11_lt : ∀ m n : ℕ, 11 ^ m < 11 ^ n → m < n := fun m n h => by
    by_contra hge
    have hle : n ≤ m := Nat.le_of_not_lt hge
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by norm_num) hle)) h
  rcases hsize with hA | hB
  · have hA_cap : 11 ^ e ≤ 2 ^ (a_cap + 1) * 3 ^ b_cap := by
      have h1 : 2 * (2 ^ a * 3 ^ b) = 2 ^ (a + 1) * 3 ^ b := by ring
      rw [h1] at hA
      exact le_trans hA (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right ha 1))
        (Nat.pow_le_pow_right (by norm_num) hb))
    let M : ℕ := 744
    have hM : M = 744 := rfl
    have hpow : (11 ^ e) ^ M < 11 ^ (M * (e_cap + 1)) := by
      have h_lhs : (11 ^ e) ^ M ≤ (2 ^ (a_cap + 1) * 3 ^ b_cap) ^ M :=
        Nat.pow_le_pow_left hA_cap M
      have h2pow : (2 ^ 31) ^ (24 * (a_cap + 1)) < (11 ^ 9) ^ (24 * (a_cap + 1)) :=
        pow_lt_pow_of_base_lt h2 (Nat.mul_pos (by decide) (Nat.succ_pos a_cap))
      have h3pow : (3 ^ 24) ^ (31 * b_cap) ≤ (11 ^ 11) ^ (31 * b_cap) :=
        Nat.pow_le_pow_left (le_of_lt h3) _
      have hrew_l : (2 ^ (a_cap + 1) * 3 ^ b_cap) ^ M =
          (2 ^ 31) ^ (24 * (a_cap + 1)) * (3 ^ 24) ^ (31 * b_cap) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
        have e1 : (a_cap + 1) * M = 31 * (24 * (a_cap + 1)) := by rw [hM]; ring
        have e2 : b_cap * M = 24 * (31 * b_cap) := by rw [hM]; ring
        rw [e1, e2]
      have hrew_r : (11 ^ 9) ^ (24 * (a_cap + 1)) * (11 ^ 11) ^ (31 * b_cap) =
          11 ^ (216 * (a_cap + 1) + 341 * b_cap) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        have e3 : 9 * (24 * (a_cap + 1)) + 11 * (31 * b_cap) = 216 * (a_cap + 1) + 341 * b_cap := by
          ring
        rw [e3]
      have hmul_lt : (2 ^ 31) ^ (24 * (a_cap + 1)) * (3 ^ 24) ^ (31 * b_cap) <
          (11 ^ 9) ^ (24 * (a_cap + 1)) * (11 ^ 11) ^ (31 * b_cap) := by
        have hpos3 : 0 < (3 ^ 24) ^ (31 * b_cap) := by positivity
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2pow hpos3)
          (Nat.mul_le_mul_left _ h3pow)
      have hmono : 11 ^ (216 * (a_cap + 1) + 341 * b_cap) ≤ 11 ^ (M * (e_cap + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by rw [hM]; exact hfa)
      rw [hrew_l] at h_lhs
      rw [hrew_r] at hmul_lt
      exact lt_of_le_of_lt h_lhs (lt_of_lt_of_le hmul_lt hmono)
    rw [← pow_mul] at hpow
    have hlt := h11_lt (e * M) (M * (e_cap + 1)) hpow
    have hlt' : e * M < (e_cap + 1) * M := by rw [mul_comm (e_cap + 1) M]; exact hlt
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hlt')
  · have hB_cap : 11 ^ e ≤ 2 * 5 ^ c_cap * 7 ^ d_cap := by
      have h1 : 2 * (5 ^ c * 7 ^ d) = 2 * 5 ^ c * 7 ^ d := by ring
      rw [h1] at hB
      exact le_trans hB (Nat.mul_le_mul
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hc))
        (Nat.pow_le_pow_right (by norm_num) hd))
    let M2 : ℕ := 30256
    let K976 : ℕ := 976
    have hM2 : M2 = 30256 := rfl
    have hK976 : K976 = 976 := rfl
    have hpow : (11 ^ e) ^ M2 < 11 ^ (M2 * (e_cap + 1)) := by
      have h_lhs : (11 ^ e) ^ M2 ≤ (2 * 5 ^ c_cap * 7 ^ d_cap) ^ M2 :=
        Nat.pow_le_pow_left hB_cap M2
      have h2pow : (2 ^ 31) ^ K976 < (11 ^ 9) ^ K976 :=
        pow_lt_pow_of_base_lt h2 (by rw [hK976]; norm_num)
      have h5pow : (5 ^ 61) ^ (496 * c_cap) ≤ (11 ^ 41) ^ (496 * c_cap) :=
        Nat.pow_le_pow_left (le_of_lt h5) _
      have h7pow : (7 ^ 16) ^ (1891 * d_cap) ≤ (11 ^ 13) ^ (1891 * d_cap) :=
        Nat.pow_le_pow_left (le_of_lt h7) _
      have hrew_l : (2 * 5 ^ c_cap * 7 ^ d_cap) ^ M2 =
          (2 ^ 31) ^ K976 * ((5 ^ 61) ^ (496 * c_cap) * (7 ^ 16) ^ (1891 * d_cap)) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_assoc]
        have e1 : M2 = 31 * K976 := rfl
        have e2 : c_cap * M2 = 61 * (496 * c_cap) := by rw [hM2]; ring
        have e3 : d_cap * M2 = 16 * (1891 * d_cap) := by rw [hM2]; ring
        rw [e2, e3, e1]
      have hrew_r :
          (11 ^ 9) ^ K976 * ((11 ^ 41) ^ (496 * c_cap) * (11 ^ 13) ^ (1891 * d_cap)) =
          11 ^ (8784 + 20336 * c_cap + 24583 * d_cap) := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        have e4 : 9 * K976 + (41 * (496 * c_cap) + 13 * (1891 * d_cap)) =
            8784 + 20336 * c_cap + 24583 * d_cap := by rw [hK976]; ring
        rw [e4]
      have h57 : (5 ^ 61) ^ (496 * c_cap) * (7 ^ 16) ^ (1891 * d_cap) ≤
          (11 ^ 41) ^ (496 * c_cap) * (11 ^ 13) ^ (1891 * d_cap) :=
        Nat.mul_le_mul h5pow h7pow
      have hpos57 : 0 < (5 ^ 61) ^ (496 * c_cap) * (7 ^ 16) ^ (1891 * d_cap) := by positivity
      have hmul_lt := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2pow hpos57)
        (Nat.mul_le_mul_left _ h57)
      have hmono : 11 ^ (8784 + 20336 * c_cap + 24583 * d_cap) ≤
          11 ^ (M2 * (e_cap + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by rw [hM2]; exact hfb)
      rw [hrew_l] at h_lhs
      rw [hrew_r] at hmul_lt
      exact lt_of_le_of_lt h_lhs (lt_of_lt_of_le hmul_lt hmono)
    rw [← pow_mul] at hpow
    have hlt := h11_lt (e * M2) (M2 * (e_cap + 1)) hpow
    have hlt' : e * M2 < (e_cap + 1) * M2 := by rw [mul_comm (e_cap + 1) M2]; exact hlt
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hlt')

end Max.Arithmetic.BareissAndLatticeSoundness
