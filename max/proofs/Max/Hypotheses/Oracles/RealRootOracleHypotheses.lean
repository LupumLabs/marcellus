import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Max.Arithmetic.BernsteinAndSignedPrsSoundness
import Max.Hypotheses.Lmi.SizeThreeMminSeparation
import Max.Hypotheses.NonSos.RankTwoChoiAndPositiveLift

/-!
# Multi-Hypothesis Counterexample Suite for `Complex`-Free Real-Root Oracles and Algebraic Positivity Mechanization

Mechanizing sound, division-free, `Complex`-free real-root sign oracles and algebraic
positivity certificates across Max's Rust/Aeneas/Lean boundary is subtle: many natural
shortcuts look locally plausible yet fail catastrophically on sharp algebraic witnesses.

This module formulates **8 explicit mechanization hypotheses** and **refutes every one
with a machine-checked counterexample** (plus the sharp certified repair theorem),
with zero `Complex`, zero `sorry`, and zero `native_decide`:

1. `O1` (`NativeBernsteinCompleteness` & `FixedDegreeElevationCompleteness`):
   - Refuted natively by `p(T) = 8 T^2 - 8 T + 3 ≥ 1` (`C = (3, -2, 3)`).
   - Refuted at EVERY fixed even elevation degree `N = 2k` (`k ≥ 1`) by
     `p_k(T) = (2 T - 1)^2 + 1 / (4 k) ≥ 1 / (4 k) > 0`, whose degree-`2k` unnormalized
     Bernstein middle coefficient is `C(2k, k) * (1/(4k) - 1/(2k - 1)) < 0`!
   - Contrasted with `T^2 - 3 T + 3` on `[1, 2]` (interval Horner `-1`, native Bernstein `(1, 1, 1)`).
2. `O2` (`OpenBernsteinImpliesClosedPositivity`):
   - Refuted by `p(T) = T` on `[0, 1]` (`C = (0, 1)`, strictly positive on `(0, 1)`, yet `p(0) = 0`).
3. `O3a` (`NonzeroPrsScaleSuffices`):
   - Refuted by `m(T) = T^2 - 2`, `p = 1`, `(0, 2)` with negative scale `b_1 = -2`
     (`[T^2 - 2, 2 T, -2]` gives `V(0) - V(2) = -1 ≠ +1`).
4. `O3b` (`PrsPrefixWithoutTerminalDivisibility`):
   - Refuted by truncating `[T^2 - 2, 2 T]` on `(0, 2)` (`V(0) - V(2) = 0 ≠ +1`).
5. `O3c` (`DerivativeProductDeterminesRepeatedRootSign`):
   - Refuted by non-squarefree `m(T) = (T^2 - 2)^2` on `(1, 2)`: `(m' * T)(√2) = 0`,
     while `signed_prs_tarski_sound` certifies `localSignSum m 1 1 2 = 1`,
     `localSignSum m T 1 2 = 1`, `localSignSum m (T^2 - 2) 1 2 = 0`, and
     `localSignSum m (-T) 1 2 = -1`.
6. `O4` (`GlobalSignSumMatchesLocalSign`):
   - Refuted at the root-sign-sum level by `m(T) = T^4 - 10 T^2 + 1`, `p(T) = T - 3`, bracket `(3, 4)`:
     `p(α) > 0` at the unique root `α ∈ (3, 4)`, yet `globalSignSum m p = -2`
     (opposite sign!), repaired by `localized_sign_sum_identity` via
     `globalSignSum m (p * κ) = +4`. (As documented in `BernsteinAndSignedPrsSoundness.lean`,
     the general Hermite matrix inertia equality `sig(H(m, p)) = globalSignSum m p` is outside
     the scope of this module.)
7. `O5` (`LocalSymmetricSliceInteriorJetsImplyGlobalNonneg`):
   - Refuted by the barycentric quartic `h_*` (`q_0` lies strictly in the relative interior
     of the 2D symmetric slice `{A(x^2 + y^2 + z^2) + D w^2}` of `M_2(C_4)` at all 5 bad points,
     yet `h_*(-2, -4, -20, -224) = -11173280 < 0`).
8. `O6` & `O7` (`VIndependentPositiveLiftExists` & `SizeThreeInfeasiblePencilInMmin`):
   - Refuted unconditionally at all degrees by `jPoly7_no_v_independent_pos_multiplier`
     and at size `3` by `size3_small_not_in_mmin`.
-/

namespace Max.Hypotheses.Oracles.RealRootOracleHypotheses

open Polynomial Finset
open Max.Arithmetic.BernsteinAndSignedPrsSoundness
open Max.Hypotheses.Lmi.SizeThreeMminSeparation
open Max.Hypotheses.NonSos.RankTwoChoiAndPositiveLift
open Max.Hypotheses.NonSos.FatPointMultiplierObstructions

/-! ## Helper Lemmas for Exact Bernstein Evaluation and Polynomial Signs -/

/-- Exact value of `bernsteinRow` on `[0, 1]` (`a = 0, b = 1, q = 1`) for a quadratic
`c_0 + c_1 T + c_2 T^2` at degree `2`: `(c_0, 2 c_0 + c_1, c_0 + c_1 + c_2)`. -/
private lemma bernsteinRow_deg2_unit {R : Type*} [CommRing R] (c : ℕ → R) :
    bernsteinRow c 2 0 1 1 2 0 = c 0 ∧
    bernsteinRow c 2 0 1 1 2 1 = 2 * c 0 + c 1 ∧
    bernsteinRow c 2 0 1 1 2 2 = c 0 + c 1 + c 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [bernsteinRow, bernsteinStep, Nat.choose] <;> ring

/-- Exact uniqueness of unnormalized Bernstein coefficients on `[0, 1]` over `ℝ`:
if `∑_{j=0}^n A_j u^j (1 - u)^(n - j) = ∑_{j=0}^n B_j u^j (1 - u)^(n - j)` for all `u : ℝ`,
then `A_j = B_j` for all `j ≤ n`. -/
private lemma bernsteinHomogEval_unique (n : ℕ) (A B : ℕ → ℝ)
    (heq : ∀ u : ℝ, bernsteinHomogEval A n u (1 - u) = bernsteinHomogEval B n u (1 - u)) :
    ∀ j ≤ n, A j = B j := by
  -- Evaluate at `u = t / (1 + t)` (`t > 0`) and clear `(1 + t)^n`:
  -- `∑_{j=0}^n (A_j - B_j) t^j = 0` for all `t > 0`, hence every coefficient is `0`!
  let P : ℝ[X] := ∑ j ∈ Finset.range (n + 1), C (A j - B j) * X ^ j
  have hP_eval : ∀ t : ℝ, 0 < t → P.eval t = 0 := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith
    have h1t_ne : 1 + t ≠ 0 := h1t.ne'
    set u : ℝ := t / (1 + t)
    have h1u : 1 - u = 1 / (1 + t) := by
      dsimp only [u]; field_simp [h1t_ne]; ring
    have hu_eq := heq u
    have hclear : ∀ F : ℕ → ℝ,
        (1 + t) ^ n * bernsteinHomogEval F n u (1 - u) =
          ∑ j ∈ Finset.range (n + 1), F j * t ^ j := by
      intro F
      unfold bernsteinHomogEval
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [h1u]
      dsimp only [u]
      rw [div_pow, div_pow, one_pow]
      have hpow : (1 + t) ^ n = (1 + t) ^ j * (1 + t) ^ (n - j) := by
        rw [← pow_add, Nat.add_sub_of_le hjn]
      rw [hpow]
      have h1 : (1 + t) ^ j ≠ 0 := pow_ne_zero j h1t_ne
      have h2 : (1 + t) ^ (n - j) ≠ 0 := pow_ne_zero (n - j) h1t_ne
      field_simp [h1, h2]
    have hA := hclear A
    have hB := hclear B
    have hsum_eq : ∑ j ∈ Finset.range (n + 1), A j * t ^ j =
        ∑ j ∈ Finset.range (n + 1), B j * t ^ j := by
      rw [← hA, ← hB, hu_eq]
    have hPe : P.eval t = (∑ j ∈ Finset.range (n + 1), A j * t ^ j) -
        (∑ j ∈ Finset.range (n + 1), B j * t ^ j) := by
      dsimp only [P]
      rw [Polynomial.eval_finsetSum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [sub_mul]
    rw [hPe, hsum_eq, sub_self]
  have hP0 : P = 0 := by
    by_contra hne
    let S : Finset ℝ := (Finset.range (P.natDegree + 1)).image (fun k : ℕ => (k : ℝ) + 1)
    have hinj : Set.InjOn (fun k : ℕ => (k : ℝ) + 1) (Finset.range (P.natDegree + 1) : Set ℕ) := by
      intro a _ b _ hab
      exact Nat.cast_injective (by linarith : (a : ℝ) = (b : ℝ))
    have hcard : S.card = P.natDegree + 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hsub : S ⊆ P.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact hP_eval ((k : ℝ) + 1) (by positivity)
    have hle := Finset.card_le_card hsub
    have hroot_le : P.roots.toFinset.card ≤ P.natDegree :=
      le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' P)
    omega
  intro j hjn
  have hc := congrArg (fun q : ℝ[X] => q.coeff j) hP0
  rw [Polynomial.coeff_zero] at hc
  dsimp only [P] at hc
  rw [Polynomial.finsetSum_coeff] at hc
  have hsingle : (∑ i ∈ Finset.range (n + 1), (C (A i - B i) * X ^ i).coeff j) = A j - B j := by
    rw [Finset.sum_eq_single j]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
    · intro i _ hij
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hij), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn)) hnot
  rw [hsingle] at hc
  linarith

/-! ## Hypothesis O1: Native Bernstein Completeness & Fixed-Degree Elevation Barrier -/

/-- **Hypothesis O1a (FALSE):** Every quadratic polynomial strictly positive on `[0, 1]`
has all-nonnegative native degree-2 Bernstein coefficients on `[0, 1]`. -/
def Hypothesis_O1a_NativeBernsteinComplete : Prop :=
  ∀ p : ℝ[X], p.natDegree ≤ 2 → (∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 < p.eval x) →
    ∀ j < 3, 0 ≤ bernsteinRow p.coeff 2 0 1 1 2 j

/-- **Counterexample to O1a ( exact vector `p(T) = 8 T^2 - 8 T + 3`):**
`p(x) = 2 (2 x - 1)^2 + 1 ≥ 1 > 0` for all `x ∈ ℝ`, yet its native cleared Bernstein
coefficients on `[0, 1]` are `(3, -2, 3)` (`C_1 = -2 < 0`). -/
theorem refute_O1a_native_bernstein_incomplete : ¬ Hypothesis_O1a_NativeBernsteinComplete := by
  intro hO1a
  let p : ℝ[X] := C 3 - C 8 * X + C 8 * X ^ 2
  have hdeg : p.natDegree ≤ 2 := by
    dsimp only [p]; compute_degree!
  have hpos : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 < p.eval x := by
    intro x _ _
    have hev : p.eval x = 2 * (2 * x - 1) ^ 2 + 1 := by
      simp [p]; ring
    rw [hev]
    nlinarith [sq_nonneg (2 * x - 1)]
  have hc0 : p.coeff 0 = 3 := by simp [p]
  have hc1 : p.coeff 1 = -8 := by simp [p]
  have hmid := (bernsteinRow_deg2_unit p.coeff).2.1
  have hnn := hO1a p hdeg hpos 1 (by decide)
  rw [hmid, hc0, hc1] at hnn
  norm_num at hnn

/-- **Exact Degree-`2k` Middle Bernstein Coefficient of `(2 T - 1)^2 + ε` on `[0, 1]`:**
For every `k ≥ 1` and every `ε : ℝ`, elevating `p(T) = (2 T - 1)^2 + ε` to degree `2 k`
produces the exact unnormalized middle Bernstein coefficient
`C_k = choose(2k, k) * ε - choose(2k, k) / (2k - 1)` (written division-free as
`(2k - 1) * C_k = choose(2k, k) * ((2k - 1) * ε - 1)`). -/
theorem bernstein_elevated_middle_coeff_exact (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) :
    let p : ℝ[X] := (C 2 * X - 1) ^ 2 + C ε
    ((2 * k - 1 : ℕ) : ℝ) * bernsteinRow p.coeff (2 * k) 0 1 1 (2 * k) k =
      (Nat.choose (2 * k) k : ℝ) * (((2 * k - 1 : ℕ) : ℝ) * ε - 1) := by
  intro p
  -- Express `p(u)` explicitly in the degree-`2k` unnormalized Bernstein basis via
  -- `(2u - 1)^2 = (1 - u)^2 - 2 u(1 - u) + u^2` multiplied by `(u + (1 - u))^(2k - 2)`:
  let m : ℕ := 2 * k - 2
  have hm_add : m + 2 = 2 * k := by omega
  let B : ℕ → ℝ := fun j =>
    (if j ≤ m then (Nat.choose m j : ℝ) else 0) -
    2 * (if 1 ≤ j ∧ j ≤ m + 1 then (Nat.choose m (j - 1) : ℝ) else 0) +
    (if 2 ≤ j then (Nat.choose m (j - 2) : ℝ) else 0) +
    ε * (Nat.choose (2 * k) j : ℝ)
  have heq_eval : ∀ u : ℝ,
      bernsteinHomogEval (bernsteinRow p.coeff (2 * k) 0 1 1 (2 * k)) (2 * k) u (1 - u) =
        bernsteinHomogEval B (2 * k) u (1 - u) := by
    intro u
    have hdeg_p : p.natDegree ≤ 2 * k := by
      have h2 : p.natDegree ≤ 2 := by dsimp only [p]; compute_degree!
      omega
    have hlhs : bernsteinHomogEval (bernsteinRow p.coeff (2 * k) 0 1 1 (2 * k)) (2 * k) u (1 - u) =
        p.eval u := by
      rw [bernsteinRow_exact_identity]
      have hcl := cleared_sum_eq_pow_mul_eval p (2 * k) hdeg_p (0 + (1 - 0) * u) 1 one_ne_zero
      simpa using hcl
    rw [hlhs]
    -- Compute `bernsteinHomogEval B (2 * k) u (1 - u)` by splitting the 4 terms of `B`:
    have hv : u + (1 - u) = 1 := by ring
    have hpart1 : ∑ j ∈ Finset.range (2 * k + 1),
        (if j ≤ m then (Nat.choose m j : ℝ) else 0) * u ^ j * (1 - u) ^ (2 * k - j) =
        (1 - u) ^ 2 * (u + (1 - u)) ^ m := by
      rw [add_pow, Finset.mul_sum]
      have hsub : Finset.range (m + 1) ⊆ Finset.range (2 * k + 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [if_pos hjm]
        have hexp : 2 * k - j = (m - j) + 2 := by omega
        rw [hexp, pow_add]; ring
      · intro j _ hnot
        have hgt : ¬ (j ≤ m) := fun h => hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
        rw [if_neg hgt, zero_mul, zero_mul]
    have hpart2 : ∑ j ∈ Finset.range (2 * k + 1),
        (if 1 ≤ j ∧ j ≤ m + 1 then (Nat.choose m (j - 1) : ℝ) else 0) * u ^ j * (1 - u) ^ (2 * k - j) =
        u * (1 - u) * (u + (1 - u)) ^ m := by
      rw [add_pow, Finset.mul_sum]
      rw [Finset.sum_range_succ']
      simp only [show ¬ (1 ≤ 0) by decide, false_and, ↓reduceIte, zero_mul, add_zero]
      have hsub : Finset.range (m + 1) ⊆ Finset.range (2 * k) := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hcond : 1 ≤ j + 1 ∧ j + 1 ≤ m + 1 := by omega
        rw [if_pos hcond, Nat.add_sub_cancel]
        have hexp : 2 * k - (j + 1) = (m - j) + 1 := by omega
        rw [hexp, pow_succ, pow_succ]; ring
      · intro j _ hnot
        have hcond : ¬ (1 ≤ j + 1 ∧ j + 1 ≤ m + 1) := fun h =>
          hnot (Finset.mem_range.mpr (by omega))
        rw [if_neg hcond, zero_mul, zero_mul]
    have hpart3 : ∑ j ∈ Finset.range (2 * k + 1),
        (if 2 ≤ j then (Nat.choose m (j - 2) : ℝ) else 0) * u ^ j * (1 - u) ^ (2 * k - j) =
        u ^ 2 * (u + (1 - u)) ^ m := by
      rw [add_pow, Finset.mul_sum]
      rw [Finset.sum_range_succ']
      have h2k_eq : 2 * k = (m + 1) + 1 := by omega
      rw [h2k_eq, Finset.sum_range_succ']
      simp only [show ¬ (2 ≤ 0) by decide, show ¬ (2 ≤ 0 + 1) by decide, ↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [if_pos (by omega : 2 ≤ j + 1 + 1)]
      have hsub2 : j + 1 + 1 - 2 = j := by omega
      have hexp : (m + 1 + 1) - (j + 1 + 1) = m - j := by omega
      rw [hsub2, hexp, pow_succ, pow_succ]; ring
    have hpart4 : ∑ j ∈ Finset.range (2 * k + 1),
        (ε * (Nat.choose (2 * k) j : ℝ)) * u ^ j * (1 - u) ^ (2 * k - j) =
        ε * (u + (1 - u)) ^ (2 * k) := by
      rw [add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    unfold bernsteinHomogEval
    have hsplit : ∑ j ∈ Finset.range (2 * k + 1), B j * u ^ j * (1 - u) ^ (2 * k - j) =
        (∑ j ∈ Finset.range (2 * k + 1),
          (if j ≤ m then (Nat.choose m j : ℝ) else 0) * u ^ j * (1 - u) ^ (2 * k - j)) -
        2 * (∑ j ∈ Finset.range (2 * k + 1),
          (if 1 ≤ j ∧ j ≤ m + 1 then (Nat.choose m (j - 1) : ℝ) else 0) * u ^ j * (1 - u) ^ (2 * k - j)) +
        (∑ j ∈ Finset.range (2 * k + 1),
          (if 2 ≤ j then (Nat.choose m (j - 2) : ℝ) else 0) * u ^ j * (1 - u) ^ (2 * k - j)) +
        (∑ j ∈ Finset.range (2 * k + 1),
          (ε * (Nat.choose (2 * k) j : ℝ)) * u ^ j * (1 - u) ^ (2 * k - j)) := by
      simp only [B, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, hpart1, hpart2, hpart3, hpart4, hv, one_pow, one_pow]
    simp only [p, eval_add, eval_pow, eval_sub, eval_mul, eval_C, eval_X, eval_one]
    ring
  have hBk := bernsteinHomogEval_unique (2 * k)
    (bernsteinRow p.coeff (2 * k) 0 1 1 (2 * k)) B heq_eval k (by omega)
  rw [hBk]
  -- Evaluate `B k`:
  -- Case `k = 1`: `m = 0`, `B 1 = 0 - 2 * 1 + 0 + 2 * ε = 2 * ε - 2 = choose(2, 1) * (1 * ε - 1)`.
  -- Case `k ≥ 2`: `m = 2k - 2`, `B k = C(2k-2, k) - 2 C(2k-2, k-1) + C(2k-2, k-2) + ε C(2k, k)`.
  -- Exact binomial identity: `(2k - 1) * (2 C(2k-2, k-1) - C(2k-2, k) - C(2k-2, k-2)) = C(2k, k)`!
  by_cases hk1 : k = 1
  · subst hk1
    simp [B, m, Nat.choose]
    ring
  · have hk2 : 2 ≤ k := by omega
    have hcond1 : k ≤ m := by omega
    have hcond2 : 1 ≤ k ∧ k ≤ m + 1 := by omega
    have hcond3 : 2 ≤ k := hk2
    have hBk_val : B k =
        (Nat.choose m k : ℝ) - 2 * (Nat.choose m (k - 1) : ℝ) +
        (Nat.choose m (k - 2) : ℝ) + ε * (Nat.choose (2 * k) k : ℝ) := by
      simp only [B, if_pos hcond1, if_pos hcond2, if_pos hcond3]
    rw [hBk_val]
    -- Prove the exact integer binomial identity in `ℕ` via `Nat.choose_succ_right_eq` and `Nat.succ_mul_choose_eq`!
    -- Specifically, in `ℕ`:
    -- 1. `C(2k-2, k) = C(2k-2, k-2)` (symmetry `m - k = k - 2`).
    -- 2. `k * C(2k-2, k) = (k - 1) * C(2k-2, k-1)` (`choose_mul_succ_eq`!).
    -- 3. `k * C(2k, k) = 2 * (2k - 1) * C(2k-2, k-1)`!
    have hsymm : Nat.choose m k = Nat.choose m (k - 2) := by
      have hsub : m - (k - 2) = k := by omega
      conv_lhs => rw [← hsub]
      exact Nat.choose_symm (by omega : k - 2 ≤ m)
    have hrel1 : k * Nat.choose m k = (k - 1) * Nat.choose m (k - 1) := by
      -- `choose m (k - 1) * (m - (k - 1)) = choose m k * k`, and `m - (k - 1) = k - 1`!
      have h := Nat.choose_succ_right_eq m (k - 1)
      have h1 : k - 1 + 1 = k := by omega
      have h2 : m - (k - 1) = k - 1 := by omega
      rw [h1, h2] at h
      linarith
    have hrel2 : k * Nat.choose (2 * k) k = 2 * (2 * k - 1) * Nat.choose m (k - 1) := by
      -- Apply `Nat.add_one_mul_choose_eq` twice:
      -- `2k * C(2k - 1, k - 1) = C(2k, k) * k`
      -- `(2k - 1) * C(2k - 2, k - 1) = C(2k - 1, k) * k` and `C(2k - 1, k) = C(2k - 1, k - 1)`!
      have ha := Nat.add_one_mul_choose_eq (2 * k - 1) (k - 1)
      have h2k : 2 * k - 1 + 1 = 2 * k := by omega
      have hk_eq : k - 1 + 1 = k := by omega
      rw [h2k, hk_eq] at ha
      have hb := Nat.add_one_mul_choose_eq m (k - 1)
      have hm1 : m + 1 = 2 * k - 1 := by omega
      rw [hm1, hk_eq] at hb
      have hsym2 : Nat.choose (2 * k - 1) k = Nat.choose (2 * k - 1) (k - 1) := by
        have hsub : (2 * k - 1) - (k - 1) = k := by omega
        conv_lhs => arg 2; rw [← hsub]
        exact Nat.choose_symm (by omega : k - 1 ≤ 2 * k - 1)
      rw [hsym2] at hb
      nlinarith
    -- Cast `hsymm`, `hrel1`, `hrel2` to `ℝ` and cancel `k > 0`:
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hsymmR : (Nat.choose m k : ℝ) = (Nat.choose m (k - 2) : ℝ) := by exact_mod_cast hsymm
    have hrel1R : (k : ℝ) * (Nat.choose m k : ℝ) = ((k - 1 : ℕ) : ℝ) * (Nat.choose m (k - 1) : ℝ) := by
      exact_mod_cast hrel1
    have hrel2R : (k : ℝ) * (Nat.choose (2 * k) k : ℝ) =
        2 * ((2 * k - 1 : ℕ) : ℝ) * (Nat.choose m (k - 1) : ℝ) := by
      exact_mod_cast hrel2
    have hcast1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
    have hcast2 : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast; ring
    rw [hcast1] at hrel1R
    rw [hcast2] at hrel2R ⊢
    -- Multiply goal by `(k : ℝ) > 0`:
    apply mul_left_cancel₀ hk_pos.ne'
    have hlin : (k : ℝ) * ((Nat.choose m k : ℝ) - 2 * (Nat.choose m (k - 1) : ℝ) + (Nat.choose m (k - 2) : ℝ)) =
        -2 * (Nat.choose m (k - 1) : ℝ) := by
      rw [← hsymmR]
      linarith [hrel1R]
    calc (k : ℝ) * ((2 * (k : ℝ) - 1) *
            ((Nat.choose m k : ℝ) - 2 * (Nat.choose m (k - 1) : ℝ) + (Nat.choose m (k - 2) : ℝ) +
             ε * (Nat.choose (2 * k) k : ℝ)))
        = (2 * (k : ℝ) - 1) * ((k : ℝ) * ((Nat.choose m k : ℝ) - 2 * (Nat.choose m (k - 1) : ℝ) +
            (Nat.choose m (k - 2) : ℝ))) +
          (2 * (k : ℝ) - 1) * ε * ((k : ℝ) * (Nat.choose (2 * k) k : ℝ)) := by ring
      _ = (2 * (k : ℝ) - 1) * (-2 * (Nat.choose m (k - 1) : ℝ)) +
          (2 * (k : ℝ) - 1) * ε * ((k : ℝ) * (Nat.choose (2 * k) k : ℝ)) := by rw [hlin]
      _ = -(2 * (2 * (k : ℝ) - 1) * (Nat.choose m (k - 1) : ℝ)) +
          (2 * (k : ℝ) - 1) * ε * ((k : ℝ) * (Nat.choose (2 * k) k : ℝ)) := by ring
      _ = -((k : ℝ) * (Nat.choose (2 * k) k : ℝ)) +
          (2 * (k : ℝ) - 1) * ε * ((k : ℝ) * (Nat.choose (2 * k) k : ℝ)) := by rw [← hrel2R]
      _ = (k : ℝ) * ((Nat.choose (2 * k) k : ℝ) * ((2 * (k : ℝ) - 1) * ε - 1)) := by ring

/-- **Hypothesis O1b (FALSE):** Some fixed even elevation degree `N = 2k` (`k ≥ 1`) suffices
to certify all strictly positive quadratics on `[0, 1]` via Bernstein positivity. -/
def Hypothesis_O1b_FixedEvenElevationComplete : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧
    ∀ p : ℝ[X], p.natDegree ≤ 2 → (∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 < p.eval x) →
      ∀ j < 2 * k + 1, 0 ≤ bernsteinRow p.coeff (2 * k) 0 1 1 (2 * k) j

/-- **Refutation of O1b (No Fixed Even Elevation Degree Cap Can Ever Be Complete):**
For every even elevation degree `2 * k` (`k ≥ 1`), `p_k(T) = (2 T - 1)^2 + 1 / (4 k)` is
strictly positive on `ℝ` (`≥ 1 / (4 k) > 0`), yet its degree-`2k` middle Bernstein coefficient
is strictly negative. -/
theorem refute_O1b_no_fixed_elevation_degree : ¬ Hypothesis_O1b_FixedEvenElevationComplete := by
  rintro ⟨k, hk, hcomplete⟩
  let ε : ℝ := 1 / (4 * (k : ℝ))
  let p : ℝ[X] := (C 2 * X - 1) ^ 2 + C ε
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hdeg : p.natDegree ≤ 2 := by dsimp only [p]; compute_degree!
  have hpos : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 < p.eval x := by
    intro x _ _
    have hev : p.eval x = (2 * x - 1) ^ 2 + ε := by simp [p]
    rw [hev]; nlinarith [sq_nonneg (2 * x - 1)]
  have hnn := hcomplete p hdeg hpos k (by omega)
  have hmid := bernstein_elevated_middle_coeff_exact k hk ε
  have h2k1_pos : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k - 1)
  have hch_pos : (0 : ℝ) < (Nat.choose (2 * k) k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ 2 * k)
  have hlhs_nn : 0 ≤ ((2 * k - 1 : ℕ) : ℝ) * bernsteinRow p.coeff (2 * k) 0 1 1 (2 * k) k :=
    mul_nonneg h2k1_pos.le hnn
  have hfactor_neg : ((2 * k - 1 : ℕ) : ℝ) * ε - 1 < 0 := by
    have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast; ring
    rw [hcast]
    dsimp only [ε]
    have h4k : 0 < 4 * (k : ℝ) := by linarith
    have hmul : (2 * (k : ℝ) - 1) * (1 / (4 * (k : ℝ))) < 1 := by
      rw [mul_one_div, div_lt_one h4k]
      linarith
    linarith
  have hrhs_neg : (Nat.choose (2 * k) k : ℝ) * (((2 * k - 1 : ℕ) : ℝ) * ε - 1) < 0 :=
    mul_neg_of_pos_of_neg hch_pos hfactor_neg
  linarith

/-- **Contrast Witness:**
Native Bernstein certifies strict positivity on the closed bracket `[1, 2]` with row `(1, 1, 1)`,
whereas naive interval-Horner lower-bounds `x^2 - 3 x + 3` by `1^2 - 3 * 2 + 3 = -2 < 0`
(or nested Horner `(x - 3) * x + 3` by `(1 - 3) * 2 + 3 = -1 < 0`). -/
theorem bernstein_beats_interval_horner_on_t2_minus_3t_plus_3 :
    let p : ℝ[X] := C 3 - C 3 * X + X ^ 2
    bernsteinRow p.coeff 2 1 2 1 2 0 = 1 ∧
    bernsteinRow p.coeff 2 1 2 1 2 1 = 1 ∧
    bernsteinRow p.coeff 2 1 2 1 2 2 = 1 ∧
    (∀ x : ℝ, 1 ≤ x → x ≤ 2 → 0 < p.eval x) := by
  intro p
  have hc0 : p.coeff 0 = 3 := by simp [p]
  have hc1 : p.coeff 1 = -3 := by simp [p]
  have hc2 : p.coeff 2 = 1 := by simp [p]
  have h0 : bernsteinRow p.coeff 2 1 2 1 2 0 = 1 := by
    simp [bernsteinRow, bernsteinStep, Nat.choose, hc0, hc1, hc2]
  have h1 : bernsteinRow p.coeff 2 1 2 1 2 1 = 1 := by
    simp [bernsteinRow, bernsteinStep, Nat.choose, hc0, hc1, hc2]; ring
  have h2 : bernsteinRow p.coeff 2 1 2 1 2 2 = 1 := by
    simp [bernsteinRow, bernsteinStep, Nat.choose, hc0, hc1, hc2]; ring
  refine ⟨h0, h1, h2, ?_⟩
  have hdeg : p.natDegree ≤ 2 := by dsimp only [p]; compute_degree!
  have hcl := bernstein_closed_pos_sound p 2 hdeg 1 2 1 zero_lt_one (by norm_num)
    (fun j hj => by
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl <;> linarith [h0, h1, h2])
    (by linarith [h0]) (by linarith [h2])
  simpa using hcl

/-! ## Hypothesis O2: Open vs Closed Bernstein Boundary Trap -/

/-- **Hypothesis O2 (FALSE):** If all unnormalized Bernstein coefficients on `[a/q, b/q]`
are nonnegative and at least one is strictly positive, then `p(x) > 0` on the CLOSED
bracket `[a/q, b/q]`. -/
def Hypothesis_O2_OpenBernsteinSufficesClosed : Prop :=
  ∀ (p : ℝ[X]) (n : ℕ), p.natDegree ≤ n →
    ∀ (a b q : ℝ), 0 < q → a < b →
    (∀ j < n + 1, 0 ≤ bernsteinRow p.coeff n a b q n j) →
    (∃ j < n + 1, 0 < bernsteinRow p.coeff n a b q n j) →
    ∀ x : ℝ, a / q ≤ x → x ≤ b / q → 0 < p.eval x

/-- **Counterexample to O2 (`p(T) = T` on `[0, 1]`):**
`C = (0, 1)` certifies strict positivity on `(0, 1)`, yet `p(0) = 0`. -/
theorem refute_O2_open_vs_closed_bernstein_trap :
    ¬ Hypothesis_O2_OpenBernsteinSufficesClosed := by
  intro hO2
  have hdeg : (X : ℝ[X]).natDegree ≤ 1 := by simp
  have hc0 : bernsteinRow (X : ℝ[X]).coeff 1 0 1 1 1 0 = 0 := by
    simp [bernsteinRow, bernsteinStep, Nat.choose]
  have hc1 : bernsteinRow (X : ℝ[X]).coeff 1 0 1 1 1 1 = 1 := by
    simp [bernsteinRow, bernsteinStep, Nat.choose]
  have hpos0 := hO2 X 1 hdeg 0 1 1 zero_lt_one zero_lt_one
    (fun j hj => by
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> linarith [hc0, hc1])
    ⟨1, by decide, by linarith [hc1]⟩
    0 (by norm_num) (by norm_num)
  simp at hpos0

/-! ## Hypotheses O3a, O3b, O3c: Signed-PRS Sign-Scale, Terminal Divisibility, and Multiplicity Traps -/

/-- Exact distinct real root count of `T^2 - 2` on `(0, 2)` is `1` (certified via valid PRS). -/
private lemma t2_minus_2_localSignSum_0_2 :
    localSignSum (X ^ 2 - C 2 : ℝ[X]) 1 0 2 = 1 := by
  let m : ℝ[X] := X ^ 2 - C 2
  let P₁ : ℝ[X] := C 2 * X
  let P₂ : ℝ[X] := C 2
  have hm_ne : m ≠ 0 := by
    intro h0; have := congrArg (eval 0) h0; simp [m] at this
  have hP1_ne : P₁ ≠ 0 := by
    intro h0; have := congrArg (eval 1) h0; simp [P₁] at this
  have hP2_ne : P₂ ≠ 0 := by
    intro h0; have := congrArg (eval 0) h0; simp [P₂] at this
  have hchain : PosScaledPrsChain [m, P₁, P₂] := by
    refine PosScaledPrsChain.step hm_ne 2 2 (by norm_num) (by norm_num) X ?_ ?_
    · dsimp only [m, P₁, P₂]; simp only [map_ofNat]; ring
    · refine PosScaledPrsChain.pair hP1_ne hP2_ne 1 (by norm_num) X ?_
      dsimp only [P₁, P₂]; simp only [map_one, map_ofNat]; ring
  have hseed : C (1 : ℝ) * m.derivative * 1 = 0 * m + secondOrZero [m, P₁, P₂] := by
    have hder : m.derivative = C 2 * X := by
      dsimp only [m]; simp [derivative_sub, derivative_pow, derivative_C, derivative_X]
    rw [hder]; dsimp only [secondOrZero, P₁]; simp only [map_one, map_ofNat]; ring
  have hst := signed_prs_tarski_sound (by norm_num : (0 : ℝ) < 1) hm_ne hchain
    (by simp) rfl hseed (by norm_num : (0 : ℝ) < 2)
    (by simp [m] : m.eval 0 ≠ 0) (by simp [m]; norm_num : m.eval 2 ≠ 0)
  have hVa : signVariations ([m, P₁, P₂].map (eval 0)) = 1 := by
    have hev : [m, P₁, P₂].map (eval 0) = [-2, 0, 2] := by simp [m, P₁, P₂]
    rw [hev]
    simp [signVariations, nonzeroSigns, realSign, countSignChanges]
  have hVb : signVariations ([m, P₁, P₂].map (eval 2)) = 0 := by
    have hev : [m, P₁, P₂].map (eval 2) = [2, 4, 2] := by simp [m, P₁, P₂]; norm_num
    rw [hev]
    simp [signVariations, nonzeroSigns, realSign, countSignChanges]
  linarith

/-- **Hypothesis O3a (FALSE):** Any nonzero scales `a_i ≠ 0, b_i ≠ 0` in the signed-PRS
recurrence `a_i P_{i-1} = Q_i P_i - b_i P_{i+1}` (dropping strict positivity `a_i > 0, b_i > 0`)
still yield `V(a) - V(b) = localSignSum m p a b`. -/
def Hypothesis_O3a_NonzeroPrsScaleSuffices : Prop :=
  ∀ (m P₁ P₂ Q₁ Q₂ : ℝ[X]) (a₁ b₁ a₂ : ℝ),
    m ≠ 0 → P₁ ≠ 0 → P₂ ≠ 0 → a₁ ≠ 0 → b₁ ≠ 0 → a₂ ≠ 0 →
    C a₁ * m = Q₁ * P₁ - C b₁ * P₂ →
    C a₂ * P₁ = Q₂ * P₂ →
    P₁ = m.derivative →
    ∀ a b : ℝ, a < b → m.eval a ≠ 0 → m.eval b ≠ 0 →
      signVariations ([m, P₁, P₂].map (eval a)) - signVariations ([m, P₁, P₂].map (eval b)) =
        localSignSum m 1 a b

/-- **Counterexample to O3a (Negative Remainder Scale `b_1 = -2` on `T^2 - 2`, `(0, 2)`):**
`[T^2 - 2, 2 T, -2]` satisfies `2 (T^2 - 2) = T (2 T) - (-2) (-2)` and `2 T = (-T) (-2)`
with all nonzero scales, yet yields `V(0) - V(2) = 0 - 1 = -1 ≠ +1 = localSignSum m 1 0 2`. -/
theorem refute_O3a_negative_prs_scale_fails : ¬ Hypothesis_O3a_NonzeroPrsScaleSuffices := by
  intro hO3a
  let m : ℝ[X] := X ^ 2 - C 2
  let P₁ : ℝ[X] := C 2 * X
  let P₂ : ℝ[X] := C (-2)
  have hm_ne : m ≠ 0 := by intro h0; have := congrArg (eval 0) h0; simp [m] at this
  have hP1_ne : P₁ ≠ 0 := by intro h0; have := congrArg (eval 1) h0; simp [P₁] at this
  have hP2_ne : P₂ ≠ 0 := by intro h0; have := congrArg (eval 0) h0; simp [P₂] at this
  have hrec : C (2 : ℝ) * m = X * P₁ - C (-2 : ℝ) * P₂ := by
    dsimp only [m, P₁, P₂]; simp only [map_neg, map_ofNat]; ring
  have hterm : C (1 : ℝ) * P₁ = (-X) * P₂ := by
    dsimp only [P₁, P₂]; simp only [map_one, map_neg, map_ofNat]; ring
  have hder : P₁ = m.derivative := by
    dsimp only [m, P₁]; simp [derivative_sub, derivative_pow, derivative_C, derivative_X]
  have heq := hO3a m P₁ P₂ X (-X) 2 (-2) 1 hm_ne hP1_ne hP2_ne (by norm_num) (by norm_num)
    (by norm_num) hrec hterm hder 0 2 (by norm_num) (by simp [m]) (by simp [m]; norm_num)
  have hVa : signVariations ([m, P₁, P₂].map (eval 0)) = 0 := by
    have hev : [m, P₁, P₂].map (eval 0) = [-2, 0, -2] := by simp [m, P₁, P₂]
    rw [hev]; simp [signVariations, nonzeroSigns, realSign, countSignChanges]
  have hVb : signVariations ([m, P₁, P₂].map (eval 2)) = 1 := by
    have hev : [m, P₁, P₂].map (eval 2) = [2, 4, -2] := by simp [m, P₁, P₂]; norm_num
    rw [hev]; simp [signVariations, nonzeroSigns, realSign, countSignChanges]
  rw [hVa, hVb, t2_minus_2_localSignSum_0_2] at heq
  omega

/-- **Hypothesis O3b (FALSE):** Truncating a positive-scaled signed PRS before reaching a
common divisor (omitting terminal divisibility `(S4)`) still gives `V(a) - V(b) = localSignSum m 1 a b`. -/
def Hypothesis_O3b_TruncatedPrsPrefixSuffices : Prop :=
  ∀ (m : ℝ[X]) (a b : ℝ), m ≠ 0 → m.derivative ≠ 0 → a < b →
    m.eval a ≠ 0 → m.eval b ≠ 0 →
    signVariations ([m, m.derivative].map (eval a)) -
      signVariations ([m, m.derivative].map (eval b)) = localSignSum m 1 a b

/-- **Counterexample to O3b (`[T^2 - 2, 2 T]` on `(0, 2)`):**
Omitting the remainder `P_2 = 2` yields `V(0) - V(2) = 0 - 0 = 0 ≠ 1`. -/
theorem refute_O3b_truncated_prs_prefix_fails : ¬ Hypothesis_O3b_TruncatedPrsPrefixSuffices := by
  intro hO3b
  let m : ℝ[X] := X ^ 2 - C 2
  have hder : m.derivative = C 2 * X := by
    dsimp only [m]; simp [derivative_sub, derivative_pow, derivative_C, derivative_X]
  have hm_ne : m ≠ 0 := by intro h0; have := congrArg (eval 0) h0; simp [m] at this
  have hd_ne : m.derivative ≠ 0 := by rw [hder]; intro h0; have := congrArg (eval 1) h0; simp at this
  have heq := hO3b m 0 2 hm_ne hd_ne (by norm_num) (by simp [m]) (by simp [m]; norm_num)
  rw [hder] at heq
  have hVa : signVariations ([m, C 2 * X].map (eval 0)) = 0 := by
    have hev : [m, C 2 * X].map (eval 0) = [-2, 0] := by simp [m]
    rw [hev]; simp [signVariations, nonzeroSigns, realSign, countSignChanges]
  have hVb : signVariations ([m, C 2 * X].map (eval 2)) = 0 := by
    have hev : [m, C 2 * X].map (eval 2) = [2, 4] := by simp [m]; norm_num
    rw [hev]; simp [signVariations, nonzeroSigns, realSign, countSignChanges]
  rw [hVa, hVb, t2_minus_2_localSignSum_0_2] at heq
  omega

/-- **Hypothesis O3c (FALSE):** At any isolated real root `α` of a monic polynomial `m`
(possibly non-squarefree), `(m' * p)(α)` has the same nonzero/zero status as `p(α)`. -/
def Hypothesis_O3c_DerivativeProductMatchesRootSign : Prop :=
  ∀ (m p : ℝ[X]) (α : ℝ), m.Monic → m.eval α = 0 → p.eval α ≠ 0 →
    (m.derivative * p).eval α ≠ 0

/-- **Counterexample to O3c & Multiplicity-Safe PRS Certification ( `m = (T^2 - 2)^2` on `(1, 2)`):**
1. At the unique real root `α ∈ (1, 2)` of `m(T) = (T^2 - 2)^2`, `p(T) = T` satisfies
   `p(α) > 0` yet `(m' * p)(α) = 0`, refuting `O3c`.
2. Simultaneously, our `Complex`-free `signed_prs_tarski_sound` on explicit positive-scaled
   signed-PRS chains (ending in the nonconstant GCD `T^2 - 2` or `T^2 - 2` times a scalar)
   certifies:
   - `localSignSum m 1 1 2 = 1` (unique distinct root `α ∈ (1, 2)`!),
   - `localSignSum m T 1 2 = 1` (`p(α) > 0`!),
   - `localSignSum m (T^2 - 2) 1 2 = 0` (`p(α) = 0`!),
   - `localSignSum m (-T) 1 2 = -1` (`p(α) < 0`!). -/
theorem refute_O3c_and_certify_nonsquarefree_prs :
    ¬ Hypothesis_O3c_DerivativeProductMatchesRootSign ∧
    let m : ℝ[X] := (X ^ 2 - C 2) ^ 2
    localSignSum m 1 1 2 = 1 ∧
    localSignSum m X 1 2 = 1 ∧
    localSignSum m (X ^ 2 - C 2) 1 2 = 0 ∧
    localSignSum m (-X) 1 2 = -1 := by
  let m : ℝ[X] := (X ^ 2 - C 2) ^ 2
  have hm_ne : m ≠ 0 := by intro h0; have := congrArg (eval 1) h0; simp [m] at this; norm_num at this
  have hma : m.eval 1 ≠ 0 := by simp [m]; norm_num
  have hmb : m.eval 2 ≠ 0 := by simp [m]; norm_num
  have hm_der : m.derivative = C 4 * X * (X ^ 2 - C 2) := by
    dsimp only [m]
    simp only [derivative_pow, derivative_sub, derivative_C, derivative_X, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one, sub_zero]
    simp only [map_ofNat]
    ring
  -- 1. Certify `localSignSum m 1 1 2 = 1` with chain `[m, 4 X (X^2 - 2), 2 (X^2 - 2)]`!
  have hcount : localSignSum m 1 1 2 = 1 := by
    let P₁ : ℝ[X] := C 4 * X * (X ^ 2 - C 2)
    let P₂ : ℝ[X] := C 2 * (X ^ 2 - C 2)
    have hP1_ne : P₁ ≠ 0 := by intro h0; have := congrArg (eval 1) h0; simp [P₁] at this; norm_num at this
    have hP2_ne : P₂ ≠ 0 := by intro h0; have := congrArg (eval 1) h0; simp [P₂] at this; norm_num at this
    have hchain : PosScaledPrsChain [m, P₁, P₂] := by
      refine PosScaledPrsChain.step hm_ne 4 4 (by norm_num) (by norm_num) X ?_ ?_
      · dsimp only [m, P₁, P₂]; simp only [map_ofNat]; ring
      · refine PosScaledPrsChain.pair hP1_ne hP2_ne 1 (by norm_num) (C 2 * X) ?_
        dsimp only [P₁, P₂]; simp only [map_one, map_ofNat]; ring
    have hseed : C (1 : ℝ) * m.derivative * 1 = 0 * m + secondOrZero [m, P₁, P₂] := by
      rw [hm_der]; dsimp only [secondOrZero, P₁]; simp only [map_one, map_ofNat]; ring
    have hst := signed_prs_tarski_sound (by norm_num : (0 : ℝ) < 1) hm_ne hchain
      (by simp) rfl hseed (by norm_num : (1 : ℝ) < 2) hma hmb
    have hVa : signVariations ([m, P₁, P₂].map (eval 1)) = 1 := by
      have hev : [m, P₁, P₂].map (eval 1) = [1, -4, -2] := by simp [m, P₁, P₂]; norm_num
      rw [hev]; simp [signVariations, nonzeroSigns, realSign, countSignChanges]; norm_num
    have hVb : signVariations ([m, P₁, P₂].map (eval 2)) = 0 := by
      have hev : [m, P₁, P₂].map (eval 2) = [4, 16, 4] := by simp [m, P₁, P₂]; norm_num
      rw [hev]; simp [signVariations, nonzeroSigns, realSign, countSignChanges]
    linarith
  -- 2. Certify `localSignSum m X 1 2 = 1`: `m' * X = 4 X^2 (X^2 - 2) = 4 m + 8 (X^2 - 2)`!
  -- Wait: `P_1 = 8 (X^2 - 2)` divides `m = (X^2 - 2)^2` in ONE terminal step (`[m, P_1]`)!!
  have hposX : localSignSum m X 1 2 = 1 := by
    let P₁ : ℝ[X] := C 8 * (X ^ 2 - C 2)
    have hP1_ne : P₁ ≠ 0 := by intro h0; have := congrArg (eval 1) h0; simp [P₁] at this; norm_num at this
    have hchain : PosScaledPrsChain [m, P₁] := by
      refine PosScaledPrsChain.pair hm_ne hP1_ne 8 (by norm_num) (X ^ 2 - C 2) ?_
      dsimp only [m, P₁]; simp only [map_ofNat]; ring
    have hseed : C (1 : ℝ) * m.derivative * X = C 4 * m + secondOrZero [m, P₁] := by
      rw [hm_der]; dsimp only [secondOrZero, m, P₁]; simp only [map_one, map_ofNat]; ring
    have hst := signed_prs_tarski_sound (by norm_num : (0 : ℝ) < 1) hm_ne hchain
      (by simp) rfl hseed (by norm_num : (1 : ℝ) < 2) hma hmb
    have hVa : signVariations ([m, P₁].map (eval 1)) = 1 := by
      have hev : [m, P₁].map (eval 1) = [1, -8] := by simp [m, P₁]; norm_num
      rw [hev]; simp [signVariations, nonzeroSigns, realSign, countSignChanges]
    have hVb : signVariations ([m, P₁].map (eval 2)) = 0 := by
      have hev : [m, P₁].map (eval 2) = [4, 16] := by simp [m, P₁]; norm_num
      rw [hev]; simp [signVariations, nonzeroSigns, realSign, countSignChanges]
    linarith
  -- 3. Certify `localSignSum m (X^2 - 2) 1 2 = 0` via the zero-seed length-1 chain `[m]`!
  have hzero : localSignSum m (X ^ 2 - C 2) 1 2 = 0 := by
    have hchain : PosScaledPrsChain [m] := PosScaledPrsChain.single hm_ne
    have hseed : C (1 : ℝ) * m.derivative * (X ^ 2 - C 2) = (C 4 * X) * m + secondOrZero [m] := by
      rw [hm_der]; dsimp only [secondOrZero, m]; simp only [map_one, map_ofNat]; ring
    have hst := signed_prs_tarski_sound (by norm_num : (0 : ℝ) < 1) hm_ne hchain
      (by simp) rfl hseed (by norm_num : (1 : ℝ) < 2) hma hmb
    have hVa : signVariations ([m].map (eval 1)) = 0 := by
      simp [signVariations, nonzeroSigns, hma, countSignChanges]
    have hVb : signVariations ([m].map (eval 2)) = 0 := by
      simp [signVariations, nonzeroSigns, hmb, countSignChanges]
    linarith
  -- 4. Certify `localSignSum m (-X) 1 2 = -1` with `[m, -8 (X^2 - 2)]`!
  have hnegX : localSignSum m (-X) 1 2 = -1 := by
    let P₁ : ℝ[X] := C (-8) * (X ^ 2 - C 2)
    have hP1_ne : P₁ ≠ 0 := by intro h0; have := congrArg (eval 1) h0; simp [P₁] at this; norm_num at this
    have hchain : PosScaledPrsChain [m, P₁] := by
      refine PosScaledPrsChain.pair hm_ne hP1_ne 8 (by norm_num) (-(X ^ 2 - C 2)) ?_
      dsimp only [m, P₁]; simp only [map_neg, map_ofNat]; ring
    have hseed : C (1 : ℝ) * m.derivative * (-X) = (C (-4)) * m + secondOrZero [m, P₁] := by
      rw [hm_der]; dsimp only [secondOrZero, m, P₁]; simp only [map_one, map_neg, map_ofNat]; ring
    have hst := signed_prs_tarski_sound (by norm_num : (0 : ℝ) < 1) hm_ne hchain
      (by simp) rfl hseed (by norm_num : (1 : ℝ) < 2) hma hmb
    have hVa : signVariations ([m, P₁].map (eval 1)) = 0 := by
      have hev : [m, P₁].map (eval 1) = [1, 8] := by simp [m, P₁]; norm_num
      rw [hev]; simp [signVariations, nonzeroSigns, realSign, countSignChanges]
    have hVb : signVariations ([m, P₁].map (eval 2)) = 1 := by
      have hev : [m, P₁].map (eval 2) = [4, -16] := by simp [m, P₁]; norm_num
      rw [hev]; simp [signVariations, nonzeroSigns, realSign, countSignChanges]
    linarith
  -- 5. Refute `O3c` using the unique root `α ∈ (1, 2)` guaranteed by `isolated_root_sign_of_signed_prs`!
  refine ⟨?_, hcount, hposX, hzero, hnegX⟩
  intro hO3c
  obtain ⟨α, ⟨h1α, _, hmα, _⟩, _⟩ := isolated_root_sign_of_signed_prs (p := X) hm_ne hcount
  have hm_monic : m.Monic := by
    dsimp only [m]
    have h1 : (X ^ 2 - C 2 : ℝ[X]).Monic := by
      have hdeg2 : (C (2 : ℝ)).degree < (X ^ 2 : ℝ[X]).degree := by
        rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
      exact (Polynomial.monic_X_pow 2).sub_of_left hdeg2
    exact h1.pow 2
  have hα_sq : α ^ 2 - 2 = 0 := by
    have : (α ^ 2 - 2) ^ 2 = 0 := by simpa [m] using hmα
    exact sq_eq_zero_iff.mp this
  have hdp0 : (m.derivative * X).eval α = 0 := by
    rw [eval_mul, hm_der]
    simp [hα_sq]
  exact hO3c m X α hm_monic hmα (by simp; linarith) hdp0

/-! ## Hypothesis O4: Global Root-Sign-Sum Reversal vs Bracketed Localization `(H7)` -/

/-- **Hypothesis O4 (FALSE):** Whenever `m` has a unique real root `α ∈ (a, b)` with
`p(α) > 0`, the global distinct-real-root sign sum `globalSignSum m p` is nonnegative
(matching `sign(p(α))`).

This statement and its refutation operate directly on `globalSignSum` / `localSignSum`;
connecting Hermite matrix inertia to `globalSignSum` is tracked separately in
`BernsteinAndSignedPrsSoundness.lean`. -/
def Hypothesis_O4_GlobalSignSumMatchesLocalSign : Prop :=
  ∀ (m p : ℝ[X]) (a b : ℝ), m ≠ 0 → a < b →
    localSignSum m 1 a b = 1 →
    localSignSum m p a b = 1 →
    0 ≤ globalSignSum m p

/-- **Counterexample to O4 & Exact Root-Sign-Sum Localization Repair via `(H7)` ( quartic `m = T^4 - 10 T^2 + 1`, `p = T - 3`, `(3, 4)`):**
1. `m = T^4 - 10 T^2 + 1` has 4 distinct real roots, one in each of `(-4, -3)`, `(-1, 0)`,
   `(0, 1)`, and `(3, 4)` (the exact root `√2 + √3`).
2. For `p(T) = T - 3`, at `α ∈ (3, 4)` we have `p(α) > 0` (`localSignSum m p 3 4 = 1`),
   yet at the other 3 roots `p(β) < 0`, so `globalSignSum m p = -2 < 0` (OPPOSITE SIGN!).
3. Multiplying by `κ(T) = (T - 3)(4 - T)` yields `globalSignSum m (p * κ) = 4`, and
   `localized_sign_sum_identity` recovers `2 * localSignSum m p 3 4 = (-2) + 4 = 2`. -/
theorem refute_O4_global_sign_sum_reversal_and_repair :
    ¬ Hypothesis_O4_GlobalSignSumMatchesLocalSign ∧
    let m : ℝ[X] := X ^ 4 - C 10 * X ^ 2 + 1
    let p : ℝ[X] := X - C 3
    localSignSum m 1 3 4 = 1 ∧
    localSignSum m p 3 4 = 1 ∧
    globalSignSum m p = -2 ∧
    globalSignSum m (p * bracketSelector 3 4 1) = 4 := by
  let m : ℝ[X] := X ^ 4 - C 10 * X ^ 2 + 1
  let p : ℝ[X] := X - C 3
  have hm_ne : m ≠ 0 := by intro h0; have := congrArg (eval 0) h0; simp [m] at this
  have hdeg_m : m.natDegree ≤ 4 := by dsimp only [m]; compute_degree!
  -- Exhibit 4 distinct real roots of `m` in `(-4, -3)`, `(-1, 0)`, `(0, 1)`, `(3, 4)` via real IVT!
  have hroot_in : ∀ u v : ℝ, u < v → m.eval u * m.eval v < 0 →
      ∃ r : ℝ, u < r ∧ r < v ∧ m.eval r = 0 := by
    intro u v huv hneg
    have hcont : ContinuousOn (fun t => m.eval t) (Set.Icc u v) := m.continuous.continuousOn
    have hu_ne : m.eval u ≠ 0 := left_ne_zero_of_mul hneg.ne
    have hv_ne : m.eval v ≠ 0 := right_ne_zero_of_mul hneg.ne
    have hzero : ∃ r ∈ Set.Icc u v, m.eval r = 0 := by
      rcases lt_or_gt_of_ne hu_ne with hu | hu
      · have hv : 0 < m.eval v := by nlinarith
        exact intermediate_value_Icc huv.le hcont ⟨hu.le, hv.le⟩
      · have hv : m.eval v < 0 := by nlinarith
        exact intermediate_value_Icc' huv.le hcont ⟨hv.le, hu.le⟩
    obtain ⟨r, ⟨hur, hrv⟩, hr0⟩ := hzero
    refine ⟨r, lt_of_le_of_ne hur (fun h => hu_ne (h ▸ hr0)),
      lt_of_le_of_ne hrv (fun h => hv_ne (h.symm ▸ hr0)), hr0⟩
  obtain ⟨r1, hr1_lo, hr1_hi, hr1_0⟩ := hroot_in (-4) (-3) (by norm_num) (by simp [m]; norm_num)
  obtain ⟨r2, hr2_lo, hr2_hi, hr2_0⟩ := hroot_in (-1) 0 (by norm_num) (by simp [m]; norm_num)
  obtain ⟨r3, hr3_lo, hr3_hi, hr3_0⟩ := hroot_in 0 1 (by norm_num) (by simp [m]; norm_num)
  obtain ⟨r4, hr4_lo, hr4_hi, hr4_0⟩ := hroot_in 3 4 (by norm_num) (by simp [m]; norm_num)
  -- Since `m` has `natDegree ≤ 4`, `{r1, r2, r3, r4}` is the ENTIRE set `m.roots.toFinset`!
  have hmem : ∀ r : ℝ, m.eval r = 0 → r ∈ m.roots.toFinset := fun r hr =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hm_ne).mpr hr)
  have hsub4 : ({r1, r2, r3, r4} : Finset ℝ) ⊆ m.roots.toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hmem _ hr1_0
    · exact hmem _ hr2_0
    · exact hmem _ hr3_0
    · exact hmem _ hr4_0
  have hcard4 : ({r1, r2, r3, r4} : Finset ℝ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp; exact ⟨by linarith, by linarith, by linarith⟩),
        Finset.card_insert_of_notMem (by simp; exact ⟨by linarith, by linarith⟩),
        Finset.card_insert_of_notMem (by simp; linarith),
        Finset.card_singleton]
  have hcard_le : m.roots.toFinset.card ≤ 4 :=
    le_trans (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' m)) hdeg_m
  have hroots_eq : m.roots.toFinset = {r1, r2, r3, r4} :=
    (Finset.eq_of_subset_of_card_le hsub4 (by omega)).symm
  have hdistinct_34 : distinctRealRootsIn m 3 4 = {r4} := by
    unfold distinctRealRootsIn
    rw [hroots_eq]
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hx3, _⟩ <;> first | rfl | linarith
    · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)), hr4_lo, hr4_hi⟩
  have hcount : localSignSum m 1 3 4 = 1 := by
    unfold localSignSum
    rw [hdistinct_34, Finset.sum_singleton]
    simp [realSign_pos (zero_lt_one' ℝ)]
  have hlocal_p : localSignSum m p 3 4 = 1 := by
    unfold localSignSum
    rw [hdistinct_34, Finset.sum_singleton]
    have hp4 : 0 < p.eval r4 := by simp [p]; linarith
    exact realSign_pos hp4
  have hglobal_p : globalSignSum m p = -2 := by
    unfold globalSignSum
    rw [hroots_eq]
    rw [Finset.sum_insert (by simp; refine ⟨by linarith, by linarith, by linarith⟩),
        Finset.sum_insert (by simp; refine ⟨by linarith, by linarith⟩),
        Finset.sum_insert (by simp; linarith),
        Finset.sum_singleton]
    have h1 : realSign (p.eval r1) = -1 := realSign_neg (by simp [p]; linarith)
    have h2 : realSign (p.eval r2) = -1 := realSign_neg (by simp [p]; linarith)
    have h3 : realSign (p.eval r3) = -1 := realSign_neg (by simp [p]; linarith)
    have h4 : realSign (p.eval r4) = 1 := realSign_pos (by simp [p]; linarith)
    rw [h1, h2, h3, h4]
    norm_num
  have hglobal_pk : globalSignSum m (p * bracketSelector 3 4 1) = 4 := by
    have hloc := localized_sign_sum_identity (m := m) (p := p) hm_ne (a := 3) (b := 4) (q := 1)
      zero_lt_one (by norm_num) (by simp [m]; norm_num) (by simp [m]; norm_num)
    simp only [div_one] at hloc
    linarith
  refine ⟨?_, hcount, hlocal_p, hglobal_p, hglobal_pk⟩
  intro hO4
  have := hO4 m p 3 4 hm_ne (by norm_num) hcount hlocal_p
  linarith

/-! ## Hypotheses O5, O6, O7: Cross-Linked Positivity & LMI Mechanization Obstructions -/

/-- **Hypothesis O5 (FALSE):** Any function `f : (Fin 5 → ℝ) → ℝ` on the barycentric
hyperplane of the 5 points whose `t`-independent order-2 Taylor jet at every vertex `a_i`
equals `q_0(δ) = δ_0^2 + δ_1^2 + δ_2^2 + 3 δ_3^2` (certified strictly in the relative interior
of the 2D symmetric slice `{A(x^2 + y^2 + z^2) + D w^2}` of `M_2(C_4)`) is globally nonnegative
on `∑ λ_i = 1`. -/
def Hypothesis_O5_LocalSymmetricSliceInteriorJetsImplyGlobalNonneg : Prop :=
  ∀ (f : (Fin 5 → ℝ) → ℝ),
    (∀ A' D' : ℝ, |A' - 1| < 1 / 4 → |D' - 3| < 1 / 4 →
      ∃ fs : List (MvPolynomial (Fin 4) ℝ),
        Max.Hypotheses.NonSos.FatPointMultiplierObstructions.sos4 fs =
          (MvPolynomial.C A' * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2) +
            MvPolynomial.C D' * MvPolynomial.X 3 ^ 2) *
            Max.Hypotheses.NonSos.FatPointMultiplierObstructions.c4Poly ℝ) →
    (∀ (i : Fin 5) (δ : Fin 5 → ℝ), δ i = 0 →
      let disp : Fin 4 → ℝ := fun c => ∑ k : Fin 5, δ k * (fatPoint k c - fatPoint i c)
      ∃ (r3 r4 : ℝ), ∀ (t : ℝ),
        let lam : Fin 5 → ℝ := fun j => if j = i then 1 - t * (∑ k : Fin 5, δ k) else t * δ j
        f lam = t ^ 2 * bilQ0 disp disp + t ^ 3 * r3 + t ^ 4 * r4) →
    ∀ (lam : Fin 5 → ℝ), (∑ i : Fin 5, lam i) = 1 → 0 ≤ f lam

/-- **Refutation of O5:** `h_*` satisfies the `t`-independent local jet `q_0` (relative interior
of the 2D symmetric slice of `M_2(C_4)`) at all 5 vertices `a_0..a_4`
(`hStar_local_jets_strict_yet_globally_negative` paired with
`q0_strictly_interior_choi_symmetric_slice`), yet `h_*(3, -2, -1, 2, -1) = -11173280 < 0`. -/
theorem refute_O5_local_jets_not_global :
    ¬ Hypothesis_O5_LocalSymmetricSliceInteriorJetsImplyGlobalNonneg := by
  intro hO5
  have h := hStar_local_jets_strict_yet_globally_negative (R := ℝ)
  have h_int : ∀ A' D' : ℝ, |A' - 1| < 1 / 4 → |D' - 3| < 1 / 4 →
      ∃ fs : List (MvPolynomial (Fin 4) ℝ),
        Max.Hypotheses.NonSos.FatPointMultiplierObstructions.sos4 fs =
          (MvPolynomial.C A' * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2) +
            MvPolynomial.C D' * MvPolynomial.X 3 ^ 2) *
            Max.Hypotheses.NonSos.FatPointMultiplierObstructions.c4Poly ℝ :=
    fun A' D' hA' hD' => (q0_strictly_interior_choi_symmetric_slice A' D' hA' hD').2.2.2
  have hnn := hO5 hStarBary h_int h.2.2.2.2.2.2 ![3, -2, -1, 2, -1] h.1
  have hval : hStarBary (![3, -2, -1, 2, -1] : Fin 5 → ℝ) = -11173280 := h.2.2.2.2.2.1
  linarith

/-- **Hypothesis O6 (FALSE):** Some strictly positive polynomial `h` independent of `v`
(of arbitrarily high degree!) multiplies `J` into a sum of squares over `ℚ`. -/
def Hypothesis_O6_VIndependentPositiveLiftExists : Prop :=
  ∃ (h : MvPolynomial (Fin 7) ℚ) (fs : List (MvPolynomial (Fin 7) ℚ)),
    (∀ e ∈ h.support, e 6 = 0) ∧
    (∀ x : Fin 7 → ℚ, 0 < MvPolynomial.eval x h) ∧
    sos7 fs = h * jPoly7 ℚ

/-- **Refutation of O6 (All-Degree Obstruction):** Every `v`-independent multiplier of `J`
vanishes at all 5 bad points `(1, a_i, 0, 0)`, contradicting strict positivity. -/
theorem refute_O6_no_v_independent_positive_lift :
    ¬ Hypothesis_O6_VIndependentPositiveLiftExists := by
  rintro ⟨h, fs, hv, hpos, heq⟩
  have h0 := jPoly7_no_v_independent_pos_multiplier h fs hv heq 0
  have hgt := hpos ![1, fatPoint 0 0, fatPoint 0 1, fatPoint 0 2, fatPoint 0 3, 0, 0]
  linarith

/-- **Hypothesis O7 (FALSE):** Every symmetric 2-variable `3x3` affine linear matrix pencil `P`
(`P = Pᵀ` and every entry of total degree `≤ 1`) admitting a constant-vector matrix-module
infeasibility certificate (`u^T P u = -1`) also admits a scalar all-minor quadratic-module
refutation `-1 ∈ M_min(P)` (as holds at size `2`). -/
def Hypothesis_O7_SizeThreeInfeasiblePencilInMmin : Prop :=
  ∀ (P : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2) ℚ)),
    (∀ i j, P i j = P j i) →
    (∀ i j, (P i j).totalDegree ≤ 1) →
    (∃ u : Fin 3 → ℚ,
      ∑ i : Fin 3, ∑ j : Fin 3, MvPolynomial.C (u i) * P i j * MvPolynomial.C (u j) = -1) →
    InMmin3 P (-1)

/-- **Refutation of O7:** Pairing symmetry and entrywise total-degree `≤ 1` of `pencilAsmall ℚ`
with `pencilAsmall_matrix_module_refutation` (`u = (1, 1, 1)`) and `size3_small_not_in_mmin`. -/
theorem refute_O7_size3_lmi_not_in_mmin : ¬ Hypothesis_O7_SizeThreeInfeasiblePencilInMmin := by
  intro hO7
  have hsymm : ∀ i j : Fin 3, pencilAsmall ℚ i j = pencilAsmall ℚ j i := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have hlin : ∀ (a b c : ℚ),
      (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 +
        MvPolynomial.C c : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 1 := by
    intro a b c
    have hX0 : (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 1 :=
      le_trans (MvPolynomial.totalDegree_mul _ _) (by
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact le_of_eq (MvPolynomial.totalDegree_X (0 : Fin 2)))
    have hX1 : (MvPolynomial.C b * MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ).totalDegree ≤ 1 :=
      le_trans (MvPolynomial.totalDegree_mul _ _) (by
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact le_of_eq (MvPolynomial.totalDegree_X (1 : Fin 2)))
    have h01 : (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 :
        MvPolynomial (Fin 2) ℚ).totalDegree ≤ 1 :=
      le_trans (MvPolynomial.totalDegree_add _ _) (max_le hX0 hX1)
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le h01 (by rw [MvPolynomial.totalDegree_C]; omega))
  have hdeg : ∀ i j : Fin 3, (pencilAsmall ℚ i j).totalDegree ≤ 1 := by
    intro i j
    have h00 : (pencilAsmall ℚ 0 0).totalDegree ≤ 1 := by
      have h : pencilAsmall ℚ 0 0 =
          MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.C 2 * MvPolynomial.X 1 + MvPolynomial.C (-1) := by
        simp [pencilAsmall, map_ofNat]; ring
      rw [h]; exact hlin 2 2 (-1)
    have h01 : (pencilAsmall ℚ 0 1).totalDegree ≤ 1 := by
      have h : pencilAsmall ℚ 0 1 =
          MvPolynomial.C (-1) * MvPolynomial.X 0 + MvPolynomial.C 3 * MvPolynomial.X 1 + MvPolynomial.C 0 := by
        simp [pencilAsmall, map_ofNat]
      rw [h]; exact hlin (-1) 3 0
    have h02 : (pencilAsmall ℚ 0 2).totalDegree ≤ 1 := by
      have h : pencilAsmall ℚ 0 2 =
          MvPolynomial.C (-1) * MvPolynomial.X 0 + MvPolynomial.C (-3) * MvPolynomial.X 1 + MvPolynomial.C 0 := by
        simp [pencilAsmall, map_ofNat]; ring
      rw [h]; exact hlin (-1) (-3) 0
    have h11 : (pencilAsmall ℚ 1 1).totalDegree ≤ 1 := by
      have h : pencilAsmall ℚ 1 1 =
          MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.C 2 * MvPolynomial.X 1 + MvPolynomial.C 0 := by
        simp [pencilAsmall, map_ofNat]
      rw [h]; exact hlin 2 2 0
    have h12 : (pencilAsmall ℚ 1 2).totalDegree ≤ 1 := by
      have h : pencilAsmall ℚ 1 2 =
          MvPolynomial.C (-1) * MvPolynomial.X 0 + MvPolynomial.C (-3) * MvPolynomial.X 1 + MvPolynomial.C 0 := by
        simp [pencilAsmall, map_ofNat]; ring
      rw [h]; exact hlin (-1) (-3) 0
    have h22 : (pencilAsmall ℚ 2 2).totalDegree ≤ 1 := by
      have h : pencilAsmall ℚ 2 2 =
          MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.C 2 * MvPolynomial.X 1 + MvPolynomial.C 0 := by
        simp [pencilAsmall, map_ofNat]
      rw [h]; exact hlin 2 2 0
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact h02
    · rw [hsymm]; exact h01
    · exact h11
    · exact h12
    · rw [hsymm]; exact h02
    · rw [hsymm]; exact h12
    · exact h22
  have hmat : ∃ u : Fin 3 → ℚ,
      ∑ i : Fin 3, ∑ j : Fin 3,
        MvPolynomial.C (u i) * pencilAsmall ℚ i j * MvPolynomial.C (u j) = -1 := by
    refine ⟨fun _ => 1, ?_⟩
    simpa only [map_one, one_mul, mul_one] using pencilAsmall_matrix_module_refutation ℚ
  exact size3_small_not_in_mmin (K := ℚ) (hO7 (pencilAsmall ℚ) hsymm hdeg hmat)

end Max.Hypotheses.Oracles.RealRootOracleHypotheses
