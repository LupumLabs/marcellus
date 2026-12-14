import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LMI All-Minor Module vs. Facial-Chain Separation

Mechanizes the ordered-field and ring-level LMI separation hypotheses:
1. `lmi2_strong_infeas_module_identity` and `lmi2_strong_infeas_module_real`:
   exact ring identity for `n = 2` strong infeasibility plus the real
   sum-of-squares quadratic-module corollary over `ℝ` (`-1 ∈ M_min(A)`).
2. `a3_module_refutation_deg4`: degree-4 refutation showing `-1 ∈ M_min(A_3)`.
3. `arrow_binomial_step`: exact binomial degree-`2^k` induction step in `M_min(A^(k))`.
4. `arrow_family_weak_infeasibility` and `arrow_family_weak_infeasibility_lower_bound`:
   exact algebraic square-completion identity for the one-hub arrow family `A^(k)`
   (`k ≥ 2`) over arbitrary fields, plus the ordered-field `T > 0` approximate
   feasibility lower bound with residual `-(k / T)^(2^k - 1) v_0^2`.
5. `arrow_facial_chain_exact`: exact length-`k` Liu-Pataki active-face exposure
   chain plus `1` terminal contradiction with entries in `{0, 1, -1/2}`.
-/

namespace Max.Hypotheses.Lmi.ArrowFacialChains

open scoped BigOperators

set_option autoImplicit false

/-- **Universal `n = 2` Strong-Infeasibility Ring Identity:**
Over any commutative ring `R`, if `u a + 2 w b + v c = -1`, then `-1` equals the
weighted combination of the three principal minors `{a, c, a c - b^2}` and two
squares with scalar weights `4 u v`, `4 (u v - w^2)`, `2 u`, and `2 v`. -/
theorem lmi2_strong_infeas_module_identity {R : Type*} [CommRing R]
    (a b c u w v : R) (htr : u * a + 2 * w * b + v * c = -1) :
    (-1 : R) =
      4 * u * v * (a * c - b ^ 2) + (u * a - v * c) ^ 2 +
      4 * (u * v - w ^ 2) * b ^ 2 + 2 * u * a + 2 * v * c := by
  have h0 : (u * a + 2 * w * b + v * c + 1) * (u * a - 2 * w * b + v * c + 1) = 0 := by
    rw [htr]
    ring
  linear_combination -h0

/-- **Real Quadratic-Module Corollary for `n = 2` Strong Infeasibility (`-1 ∈ M_min(A)`):**
Over `ℝ`, whenever the dual witness `S = [[u, w], [w, v]]` is PSD (`0 ≤ u`, `0 ≤ v`,
`0 ≤ u v - w^2`) and satisfies `u a + 2 w b + v c = -1`, every scalar multiplier in
`lmi2_strong_infeas_module_identity` is an explicit real square, placing `-1` in the
real all-minors SOS quadratic module `M_min(A)`. -/
theorem lmi2_strong_infeas_module_real
    (a b c u w v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hdet : 0 ≤ u * v - w ^ 2)
    (htr : u * a + 2 * w * b + v * c = -1) :
    (-1 : ℝ) =
      (Real.sqrt (4 * u * v)) ^ 2 * (a * c - b ^ 2) + (u * a - v * c) ^ 2 +
      (Real.sqrt (4 * (u * v - w ^ 2)) * b) ^ 2 +
      (Real.sqrt (2 * u)) ^ 2 * a + (Real.sqrt (2 * v)) ^ 2 * c := by
  have h1 : 0 ≤ 4 * u * v := by positivity
  have h2 : 0 ≤ 4 * (u * v - w ^ 2) := by linarith
  have h3 : 0 ≤ 2 * u := by linarith
  have h4 : 0 ≤ 2 * v := by linarith
  rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2, Real.sq_sqrt h3, Real.sq_sqrt h4]
  exact lmi2_strong_infeas_module_identity a b c u w v htr

/-- **Degree-4 `M_min(A_3)` Refutation:**
The supplied 3x3 LMI `A_3(x, y)` is NOT a separator between `M_min` and `T_min`:
`-1` is a degree-4 member of `M_min(A_3)` using the two minors `-x^2` and `x y - 1`. -/
theorem a3_module_refutation_deg4 {R : Type*} [CommRing R] (x y : R) :
    (-1 : R) = (x * y - 1) ^ 2 + y ^ 2 * (-x ^ 2) + 2 * (x * y - 1) := by
  ring

/-- **Arrow-Family `M_min(A^(k))` Binomial Induction Step:**
For `g = x * y - u` (`u = x_{i+1}^2`), expresses `-u^(2*e)` as `y^(2*e) * (-x^(2*e))`
plus a sum of `g^j * u^(2*e - j)` with positive binomial coefficients (even `j` are
squares; odd `j` are `g` times squares), never multiplying distinct minors. -/
theorem arrow_binomial_step {R : Type*} [CommRing R] (x y u : R) (e : ℕ) :
    -(u ^ (2 * e)) =
      y ^ (2 * e) * (-(x ^ (2 * e))) +
      ∑ j ∈ Finset.Icc 1 (2 * e), (Nat.choose (2 * e) j : R) * u ^ (2 * e - j) * (x * y - u) ^ j := by
  have hbin : (x * y) ^ (2 * e) =
      ∑ j ∈ Finset.range (2 * e + 1),
        (Nat.choose (2 * e) j : R) * (x * y - u) ^ j * u ^ (2 * e - j) := by
    have h := add_pow (x * y - u) u (2 * e)
    rw [sub_add_cancel] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hsplit :
      ∑ j ∈ Finset.range (2 * e + 1),
        (Nat.choose (2 * e) j : R) * (x * y - u) ^ j * u ^ (2 * e - j) =
      u ^ (2 * e) +
      ∑ j ∈ Finset.Icc 1 (2 * e),
        (Nat.choose (2 * e) j : R) * u ^ (2 * e - j) * (x * y - u) ^ j := by
    have h0 : Finset.range (2 * e + 1) = insert 0 (Finset.Icc 1 (2 * e)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot : (0 : ℕ) ∉ Finset.Icc 1 (2 * e) := by simp
    rw [h0, Finset.sum_insert hnot]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit] at hbin
  have hxy : y ^ (2 * e) * (-(x ^ (2 * e))) = -((x * y) ^ (2 * e)) := by
    rw [mul_pow]; ring
  rw [hxy, hbin]
  ring

/-- Quadratic form of the parameterized one-hub arrow family `A^(k)` (`k ≥ 2`, size `n = k + 1`):
diagonal `(0, x_0, ..., x_{k-2}, y)` and hub edges `(x_0, ..., x_{k-1})` to hub index `k`.
Agrees with `v^T (arrowMatrix hk (fun i => x i) y) v` whenever `x ⟨k - 1, _⟩ = 1`
(as holds on `arrowRay k T`), proved explicitly in `arrowMatrix_quadForm_eq`. -/
def arrowQuadForm {K : Type*} [CommRing K] {k : ℕ} (hk : 2 ≤ k)
    (x : Fin k → K) (y : K) (v0 : K) (vLeaf : Fin (k - 1) → K) (vHub : K) : K :=
  (∑ i : Fin (k - 1), x ⟨i.val, by omega⟩ * vLeaf i ^ 2) +
  y * vHub ^ 2 +
  2 * x ⟨0, by omega⟩ * v0 * vHub +
  2 * ∑ i : Fin (k - 1), x ⟨i.val + 1, by omega⟩ * vLeaf i * vHub

/-- Exact weak-infeasibility ray for `A^(k)`: `x_i = (k / T)^(2^(k - 1 - i) - 1)`
with `x_{k - 1} = 1` and `y = T`. -/
def arrowRay {K : Type*} [Field K] (k : ℕ) (T : K) (i : Fin k) : K :=
  ((k : K) / T) ^ (2 ^ (k - 1 - i.val) - 1)

/-- **One-Hub Arrow Family Exact Square-Completion Identity:**
Over any field `K`, along the ray `y = T`, `x_i = (k / T)^(2^(k - 1 - i) - 1)`
(`T ≠ 0`, `(k : K) ≠ 0`, `k ≥ 2`), `v^T A^(k) v` decomposes algebraically into `k`
weighted squares minus `((k / T)^(2^k - 1)) * v_0^2`. -/
theorem arrow_family_weak_infeasibility {K : Type*} [Field K]
    (k : ℕ) (hk : 2 ≤ k) (T : K) (hT : T ≠ 0) (hkK : (k : K) ≠ 0)
    (v0 : K) (vLeaf : Fin (k - 1) → K) (vHub : K) :
    arrowQuadForm hk (arrowRay k T) T v0 vLeaf vHub =
      (∑ i : Fin (k - 1),
        arrowRay k T ⟨i.val, by omega⟩ *
          (vLeaf i + (arrowRay k T ⟨i.val + 1, by omega⟩ /
            arrowRay k T ⟨i.val, by omega⟩) * vHub) ^ 2) +
      (T / (k : K)) * (vHub + ((k : K) * arrowRay k T ⟨0, by omega⟩ / T) * v0) ^ 2 -
      ((k : K) / T) ^ (2 ^ k - 1) * v0 ^ 2 := by
  have hr_ne : ∀ i : Fin k, arrowRay k T i ≠ 0 := fun i =>
    pow_ne_zero _ (div_ne_zero hkK hT)
  have hstep : ∀ i : Fin (k - 1),
      arrowRay k T ⟨i.val + 1, by omega⟩ ^ 2 / arrowRay k T ⟨i.val, by omega⟩ =
        T / (k : K) := by
    intro i
    unfold arrowRay
    have hq_ne : ((k : K) / T) ≠ 0 := div_ne_zero hkK hT
    set m : ℕ := k - 1 - (i.val + 1)
    have hpow_eq : k - 1 - i.val = m + 1 := by omega
    have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    have hexp : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    rw [hpow_eq, hexp, pow_add, pow_one, ← pow_mul, mul_comm 2, pow_mul]
    field_simp [hq_ne, hT, hkK]
  have hsum_leaf :
      ∑ i : Fin (k - 1),
        arrowRay k T ⟨i.val, by omega⟩ *
          (vLeaf i + (arrowRay k T ⟨i.val + 1, by omega⟩ /
            arrowRay k T ⟨i.val, by omega⟩) * vHub) ^ 2 =
      (∑ i : Fin (k - 1), arrowRay k T ⟨i.val, by omega⟩ * vLeaf i ^ 2) +
      2 * (∑ i : Fin (k - 1), arrowRay k T ⟨i.val + 1, by omega⟩ * vLeaf i * vHub) +
      ((k - 1 : ℕ) : K) * (T / (k : K)) * vHub ^ 2 := by
    have hterm : ∀ i : Fin (k - 1),
        arrowRay k T ⟨i.val, by omega⟩ *
          (vLeaf i + (arrowRay k T ⟨i.val + 1, by omega⟩ /
            arrowRay k T ⟨i.val, by omega⟩) * vHub) ^ 2 =
        arrowRay k T ⟨i.val, by omega⟩ * vLeaf i ^ 2 +
        2 * (arrowRay k T ⟨i.val + 1, by omega⟩ * vLeaf i * vHub) +
        (T / (k : K)) * vHub ^ 2 := by
      intro i
      have hne := hr_ne ⟨i.val, by omega⟩
      have hs := hstep i
      calc
        arrowRay k T ⟨i.val, by omega⟩ *
            (vLeaf i + (arrowRay k T ⟨i.val + 1, by omega⟩ /
              arrowRay k T ⟨i.val, by omega⟩) * vHub) ^ 2
            = arrowRay k T ⟨i.val, by omega⟩ * vLeaf i ^ 2 +
              2 * (arrowRay k T ⟨i.val + 1, by omega⟩ * vLeaf i * vHub) +
              (arrowRay k T ⟨i.val + 1, by omega⟩ ^ 2 /
                arrowRay k T ⟨i.val, by omega⟩) * vHub ^ 2 := by
              field_simp [hne]
              ring
        _ = arrowRay k T ⟨i.val, by omega⟩ * vLeaf i ^ 2 +
            2 * (arrowRay k T ⟨i.val + 1, by omega⟩ * vLeaf i * vHub) +
            (T / (k : K)) * vHub ^ 2 := by rw [hs]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hhub_coeff : ((k - 1 : ℕ) : K) * (T / (k : K)) + T / (k : K) = T := by
    have hcast : ((k - 1 : ℕ) : K) + 1 = (k : K) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      ring
    calc
      ((k - 1 : ℕ) : K) * (T / (k : K)) + T / (k : K)
          = (((k - 1 : ℕ) : K) + 1) * (T / (k : K)) := by ring
      _ = (k : K) * (T / (k : K)) := by rw [hcast]
      _ = T := mul_div_cancel₀ T hkK
  have hdelta :
      (T / (k : K)) * ((k : K) * arrowRay k T ⟨0, by omega⟩ / T) ^ 2 =
        ((k : K) / T) ^ (2 ^ k - 1) := by
    unfold arrowRay
    have h2km1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow (k - 1) 2 (by norm_num)
    have hexp : 2 ^ k - 1 = 2 * (2 ^ (k - 1) - 1) + 1 := by
      have : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      omega
    simp only [Nat.sub_zero]
    rw [hexp, pow_add, pow_one, mul_comm 2, pow_mul]
    field_simp [hT, hkK]
  rw [hsum_leaf]
  unfold arrowQuadForm
  have hexpand :
      (T / (k : K)) * (vHub + ((k : K) * arrowRay k T ⟨0, by omega⟩ / T) * v0) ^ 2 =
      (T / (k : K)) * vHub ^ 2 +
      2 * arrowRay k T ⟨0, by omega⟩ * v0 * vHub +
      ((T / (k : K)) * ((k : K) * arrowRay k T ⟨0, by omega⟩ / T) ^ 2) * v0 ^ 2 := by
    field_simp [hT, hkK]
    ring
  rw [hexpand, hdelta]
  linear_combination -(hhub_coeff * vHub ^ 2)

/-- **Ordered-Field Approximate Feasibility Lower Bound for `A^(k)` (`T > 0`):**
Over any linearly ordered field `K`, for every `T > 0` and `k ≥ 2`, all `k` weights in
`arrow_family_weak_infeasibility` are strictly positive, yielding the weak-infeasibility
perturbation bound `0 ≤ v^T A^(k)(ray(T)) v + ((k / T)^(2^k - 1)) * v_0^2`. -/
theorem arrow_family_weak_infeasibility_lower_bound
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k : ℕ) (hk : 2 ≤ k) (T : K) (hT : 0 < T)
    (v0 : K) (vLeaf : Fin (k - 1) → K) (vHub : K) :
    0 ≤ arrowQuadForm hk (arrowRay k T) T v0 vLeaf vHub +
      ((k : K) / T) ^ (2 ^ k - 1) * v0 ^ 2 := by
  have hkpos : (0 : K) < (k : K) := Nat.cast_pos.mpr (by omega)
  have hTne : T ≠ 0 := ne_of_gt hT
  have hkne : (k : K) ≠ 0 := ne_of_gt hkpos
  rw [arrow_family_weak_infeasibility k hk T hTne hkne v0 vLeaf vHub, sub_add_cancel]
  have hsum :
      0 ≤ ∑ i : Fin (k - 1),
        arrowRay k T ⟨i.val, by omega⟩ *
          (vLeaf i + (arrowRay k T ⟨i.val + 1, by omega⟩ /
            arrowRay k T ⟨i.val, by omega⟩) * vHub) ^ 2 := by
    refine Finset.sum_nonneg fun i _ => ?_
    have hr : 0 ≤ arrowRay k T ⟨i.val, by omega⟩ := by
      unfold arrowRay
      exact pow_nonneg (div_nonneg (le_of_lt hkpos) (le_of_lt hT)) _
    exact mul_nonneg hr (sq_nonneg _)
  have hhub : 0 ≤ (T / (k : K)) *
      (vHub + ((k : K) * arrowRay k T ⟨0, by omega⟩ / T) * v0) ^ 2 :=
    mul_nonneg (div_nonneg (le_of_lt hT) (le_of_lt hkpos)) (sq_nonneg _)
  exact add_nonneg hsum hhub

/-- Explicit `(k + 1) × (k + 1)` symmetric matrix of the one-hub arrow pencil `A^(k)`:
diagonal `(0, x_0, ..., x_{k-2}, y)` and hub edges `(x_0, ..., x_{k-2}, 1)` connecting
every leaf `0 ≤ i < k` to hub index `k`. -/
def arrowMatrix {K : Type*} [CommRing K] {k : ℕ} (hk : 2 ≤ k)
    (x : Fin (k - 1) → K) (y : K) : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
  Matrix.of fun i j =>
    if hi : i.val = k then
      if hj : j.val = k then y
      else if hj' : j.val < k - 1 then x ⟨j.val, hj'⟩
      else 1
    else if hj : j.val = k then
      if hi' : i.val < k - 1 then x ⟨i.val, hi'⟩
      else 1
    else if i = j then
      if hpos : 0 < i.val then x ⟨i.val - 1, by omega⟩ else 0
    else 0

/-- Exact equality between the matrix quadratic form `v^T (arrowMatrix hk x' y) v`
and `arrowQuadForm hk x y` whenever the last hub edge satisfies `x ⟨k - 1, _⟩ = 1`. -/
theorem arrowMatrix_quadForm_eq {K : Type*} [CommRing K] {k : ℕ} (hk : 2 ≤ k)
    (x : Fin k → K) (hxlast : x ⟨k - 1, by omega⟩ = 1) (y : K)
    (v : Fin (k + 1) → K) :
    (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
      v i * arrowMatrix hk (fun s : Fin (k - 1) => x ⟨s.val, by omega⟩) y i j * v j) =
    arrowQuadForm hk x y (v ⟨0, by omega⟩)
      (fun s : Fin (k - 1) => v ⟨s.val + 1, by omega⟩) (v ⟨k, by omega⟩) := by
  let x' : Fin (k - 1) → K := fun s => x ⟨s.val, by omega⟩
  let A := arrowMatrix hk x' y
  let ik : Fin (k + 1) := ⟨k, by omega⟩
  have hrow : ∀ i : Fin (k + 1),
      (∑ j : Fin (k + 1), v i * A i j * v j) =
        if hi : i.val = k then
          v ik * y * v ik + ∑ j : Fin k, v ik * (if hj : j.val < k - 1 then x' ⟨j.val, hj⟩ else 1) * v ⟨j.val, by omega⟩
        else
          v i * (if hpos : 0 < i.val then x' ⟨i.val - 1, by omega⟩ else 0) * v i +
          v i * (if hi' : i.val < k - 1 then x' ⟨i.val, hi'⟩ else 1) * v ik := by
    intro i
    by_cases hi : i.val = k
    · rw [dif_pos hi]
      have hik : i = ik := Fin.ext hi
      subst hik
      rw [Fin.sum_univ_castSucc, add_comm]
      congr 1
      · have hfl : (Fin.last k : Fin (k + 1)) = ik := Fin.ext rfl
        rw [hfl]
        simp only [A, arrowMatrix, Matrix.of_apply, ik, ↓reduceDIte]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hjk : j.val ≠ k := by omega
        have hcs : j.castSucc = (⟨j.val, by omega⟩ : Fin (k + 1)) := Fin.ext rfl
        rw [hcs]
        simp only [A, arrowMatrix, Matrix.of_apply, ik, ↓reduceDIte, hjk]
    · rw [dif_neg hi]
      have hik : i ≠ ik := fun h => hi (congrArg Fin.val h)
      rw [← Finset.sum_subset (show ({i, ik} : Finset (Fin (k + 1))) ⊆ Finset.univ from Finset.subset_univ _)]
      · rw [Finset.sum_pair hik]
        congr 1
        · simp only [A, arrowMatrix, Matrix.of_apply, hi, ↓reduceDIte, ↓reduceIte]
        · simp only [A, arrowMatrix, Matrix.of_apply, hi, ik, ↓reduceDIte]
      · intro j _ hj
        have hji : j ≠ i := fun h => hj (by simp [h])
        have hjk : j.val ≠ k := fun h => hj (by simp [show j = ik from Fin.ext h])
        have hij : i ≠ j := Ne.symm hji
        have hA0 : A i j = 0 := by
          dsimp only [A, arrowMatrix, Matrix.of_apply]
          rw [dif_neg hi, dif_neg hjk, if_neg hij]
        rw [hA0, mul_zero, zero_mul]
  rw [Finset.sum_congr rfl fun i _ => hrow i]
  rw [Fin.sum_univ_castSucc]
  have hlast : (Fin.last k : Fin (k + 1)) = ik := Fin.ext rfl
  rw [hlast, dif_pos (rfl : ik.val = k)]
  have hcast_ne : ∀ j : Fin k, (j.castSucc : Fin (k + 1)).val ≠ k := fun j => by
    simp only [Fin.val_castSucc]; omega
  rw [Finset.sum_congr rfl fun j _ => dif_neg (hcast_ne j)]
  simp only [Fin.val_castSucc]
  rw [Finset.sum_add_distrib]
  have hdiag :
      (∑ j : Fin k, v j.castSucc * (if hpos : 0 < j.val then x' ⟨j.val - 1, by omega⟩ else 0) * v j.castSucc) =
      ∑ s : Fin (k - 1), x ⟨s.val, by omega⟩ * v ⟨s.val + 1, by omega⟩ ^ 2 := by
    have hk_eq : k = (k - 1) + 1 := by omega
    let g : ℕ → K := fun n =>
      if hn : n < k then
        v ⟨n, by omega⟩ * (if hpos : 0 < n then x' ⟨n - 1, by omega⟩ else 0) * v ⟨n, by omega⟩
      else 0
    have hl : (∑ j : Fin k, v j.castSucc * (if hpos : 0 < j.val then x' ⟨j.val - 1, by omega⟩ else 0) * v j.castSucc) =
        ∑ n ∈ Finset.range k, g n := by
      rw [← Fin.sum_univ_eq_sum_range g k]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcs : j.castSucc = (⟨j.val, by omega⟩ : Fin (k + 1)) := Fin.ext rfl
      rw [hcs]
      simp [g, j.isLt]
    rw [hl]
    conv_lhs => rw [hk_eq]
    rw [Finset.sum_range_succ']
    simp only [g, show 0 < k by omega, ↓reduceDIte, lt_self_iff_false, mul_zero, zero_mul, add_zero]
    rw [← Fin.sum_univ_eq_sum_range _ (k - 1)]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs1 : s.val + 1 < k := by omega
    simp only [hs1, ↓reduceDIte, Nat.succ_pos, Nat.add_sub_cancel, x']
    ring
  have hhub :
      (∑ j : Fin k, v j.castSucc * (if hj : j.val < k - 1 then x' ⟨j.val, hj⟩ else 1) * v ik) =
      x ⟨0, by omega⟩ * v ⟨0, by omega⟩ * v ik +
      ∑ s : Fin (k - 1), x ⟨s.val + 1, by omega⟩ * v ⟨s.val + 1, by omega⟩ * v ik := by
    have hcoeff : ∀ j : Fin k, (if hj : j.val < k - 1 then x' ⟨j.val, hj⟩ else 1) = x j := by
      intro j
      by_cases hj : j.val < k - 1
      · simp [hj, x']
      · rw [dif_neg hj]
        have hjlt := j.isLt
        have hjlast : j = ⟨k - 1, by omega⟩ := Fin.ext (show j.val = k - 1 by omega)
        rw [hjlast, hxlast]
    simp_rw [hcoeff]
    have hk_eq : k = (k - 1) + 1 := by omega
    let g : ℕ → K := fun n =>
      if hn : n < k then v ⟨n, by omega⟩ * x ⟨n, hn⟩ * v ik else 0
    have hl : (∑ j : Fin k, v j.castSucc * x j * v ik) = ∑ n ∈ Finset.range k, g n := by
      rw [← Fin.sum_univ_eq_sum_range g k]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcs : j.castSucc = (⟨j.val, by omega⟩ : Fin (k + 1)) := Fin.ext rfl
      rw [hcs]
      simp [g, j.isLt]
    rw [hl]
    conv_lhs => rw [hk_eq]
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    · simp only [g, show 0 < k by omega, ↓reduceDIte]
      ring
    · rw [← Fin.sum_univ_eq_sum_range _ (k - 1)]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hs1 : s.val + 1 < k := by omega
      simp only [g, hs1, ↓reduceDIte]
      ring
  have hhub2 :
      (∑ j : Fin k, v ik * (if hj : j.val < k - 1 then x' ⟨j.val, hj⟩ else 1) * v ⟨j.val, by omega⟩) =
      ∑ j : Fin k, v j.castSucc * (if hj : j.val < k - 1 then x' ⟨j.val, hj⟩ else 1) * v ik := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcs : (⟨j.val, by omega⟩ : Fin (k + 1)) = j.castSucc := Fin.ext rfl
    rw [hcs]
    ring
  rw [hhub2, hdiag, hhub]
  unfold arrowQuadForm
  ring

/-- Initial Liu-Pataki exposure matrix `Y_0 = E_{0, 0}` on `Fin (k + 1)`. -/
def arrowExposure0 {K : Type*} [Ring K] (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
  Matrix.of fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0

/-- Step-`s` (`1 ≤ s ≤ k - 1`) Liu-Pataki exposure matrix
`Y_s = E_{s, s} - (1/2) (E_{s - 1, k} + E_{k, s - 1})` on `Fin (k + 1)`. -/
def arrowExposureStep {K : Type*} [Field K] {k : ℕ} (s : Fin (k - 1)) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
  Matrix.of fun i j =>
    if i.val = s.val + 1 ∧ j.val = s.val + 1 then 1
    else if (i.val = s.val ∧ j.val = k) ∨ (i.val = k ∧ j.val = s.val) then -(1 / 2 : K)
    else 0

/-- Terminal Liu-Pataki contradiction matrix
`Y_k = -(1/2) (E_{k - 1, k} + E_{k, k - 1})` on `Fin (k + 1)`. -/
def arrowExposureTerminal {K : Type*} [Field K] (k : ℕ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
  Matrix.of fun i j =>
    if (i.val = k - 1 ∧ j.val = k) ∨ (i.val = k ∧ j.val = k - 1) then -(1 / 2 : K) else 0

/-- **Matrix-Level Liu-Pataki Active-Face Exposure Chain for `arrowMatrix`:**
Verifies directly against the actual `(k + 1) × (k + 1)` arrow pencil `A = arrowMatrix hk x y`
and actual exposure matrices `Y_0`, `Y_s` (`s : Fin (k - 1)`), and `Y_k`:
1. `tr(Y_0 * A) = 0` and `v^T Y_0 v = v_0^2` (exposing face `v_0 = 0`),
2. `tr(Y_s * A) = 0` and on the active face `v_{s-1} = 0`, `v^T Y_s v = v_s^2`
   (exposing face `v_s = 0`),
3. `tr(Y_k * A) = -1` and on the active face `v_{k-1} = 0`, `v^T Y_k v = 0`
   (terminal infeasibility contradiction). -/
theorem arrow_facial_chain_exact {K : Type*} [Field K] [CharZero K]
    {k : ℕ} (hk : 2 ≤ k) (x : Fin (k - 1) → K) (y : K) :
    (Matrix.trace (arrowExposure0 k * arrowMatrix hk x y) = 0 ∧
      ∀ v : Fin (k + 1) → K,
        (∑ i, ∑ j, v i * arrowExposure0 k i j * v j) = v ⟨0, by omega⟩ ^ 2) ∧
    (∀ s : Fin (k - 1),
      Matrix.trace (arrowExposureStep s * arrowMatrix hk x y) = 0 ∧
      ∀ v : Fin (k + 1) → K, v ⟨s.val, by omega⟩ = 0 →
        (∑ i, ∑ j, v i * arrowExposureStep s i j * v j) = v ⟨s.val + 1, by omega⟩ ^ 2) ∧
    (Matrix.trace (arrowExposureTerminal k * arrowMatrix hk x y) = -1 ∧
      ∀ v : Fin (k + 1) → K, v ⟨k - 1, by omega⟩ = 0 →
        (∑ i, ∑ j, v i * arrowExposureTerminal k i j * v j) = 0) := by
  let A := arrowMatrix hk x y
  let Y0 : Matrix (Fin (k + 1)) (Fin (k + 1)) K := arrowExposure0 k
  let Yk : Matrix (Fin (k + 1)) (Fin (k + 1)) K := arrowExposureTerminal k
  refine ⟨⟨?_, ?_⟩, fun s => ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- `tr(Y_0 * A) = A_{0,0} = 0`
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (k + 1))]
    · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (k + 1))]
      · simp [arrowExposure0, arrowMatrix, show (0 : ℕ) ≠ k by omega]
      · intro j _ hj
        have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
        simp only [arrowExposure0, Matrix.of_apply, hj0, and_false, ↓reduceIte, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro i _ hi
      have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [arrowExposure0, Matrix.of_apply, hi0, false_and, ↓reduceIte, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · -- `v^T Y_0 v = v_0^2`
    intro v
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (k + 1))]
    · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (k + 1))]
      · simp [arrowExposure0, sq]
      · intro j _ hj
        have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
        simp only [arrowExposure0, Matrix.of_apply, hj0, and_false, ↓reduceIte, mul_zero, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro i _ hi
      have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [arrowExposure0, Matrix.of_apply, hi0, false_and, ↓reduceIte, mul_zero, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · -- `tr(Y_s * A) = x_s - (1/2) x_s - (1/2) x_s = 0`
    let Ys : Matrix (Fin (k + 1)) (Fin (k + 1)) K := arrowExposureStep s
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    let i0 : Fin (k + 1) := ⟨s.val, by omega⟩
    let i1 : Fin (k + 1) := ⟨s.val + 1, by omega⟩
    let ik : Fin (k + 1) := ⟨k, by omega⟩
    have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    have h0k : i0 ≠ ik := fun h => by have := congrArg Fin.val h; dsimp [i0, ik] at this; omega
    have h1k : i1 ≠ ik := fun h => by have := congrArg Fin.val h; dsimp [i1, ik] at this; omega
    have hsub : ({i0, i1, ik} : Finset (Fin (k + 1))) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp [h01, h0k]), Finset.sum_insert (by simp [h1k]),
        Finset.sum_singleton]
      have ht0 : ∑ j : Fin (k + 1), Ys i0 j * A j i0 = -(1 / 2 : K) * x s := by
        rw [Finset.sum_eq_single ik]
        · have h1 : Ys i0 ik = -(1 / 2 : K) := by
            simp only [Ys, arrowExposureStep, Matrix.of_apply, i0, ik]
            rw [if_neg (by omega), if_pos (by simp)]
          have h2 : A ik i0 = x s := by
            simp only [A, arrowMatrix, Matrix.of_apply, ik, i0, ↓reduceDIte,
              show ¬ s.val = k by omega, s.isLt]
          rw [h1, h2]
        · intro j _ hjk
          have hjv : j.val ≠ k := fun h => hjk (Fin.ext h)
          have h1 : Ys i0 j = 0 := by
            simp only [Ys, arrowExposureStep, Matrix.of_apply, i0]
            rw [if_neg (by omega), if_neg (by omega)]
          rw [h1, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have ht1 : ∑ j : Fin (k + 1), Ys i1 j * A j i1 = x s := by
        rw [Finset.sum_eq_single i1]
        · have h1 : Ys i1 i1 = 1 := by
            simp only [Ys, arrowExposureStep, Matrix.of_apply, i1]
            rw [if_pos (by simp)]
          have h2 : A i1 i1 = x s := by
            simp only [A, arrowMatrix, Matrix.of_apply, i1, show ¬ s.val + 1 = k by omega,
              ↓reduceDIte, ↓reduceIte, show 0 < s.val + 1 by omega, Nat.add_sub_cancel]
          rw [h1, h2, one_mul]
        · intro j _ hj1
          have hjv : j.val ≠ s.val + 1 := fun h => hj1 (Fin.ext h)
          have h1 : Ys i1 j = 0 := by
            simp only [Ys, arrowExposureStep, Matrix.of_apply, i1]
            rw [if_neg (by omega), if_neg (by omega)]
          rw [h1, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have htk : ∑ j : Fin (k + 1), Ys ik j * A j ik = -(1 / 2 : K) * x s := by
        rw [Finset.sum_eq_single i0]
        · have h1 : Ys ik i0 = -(1 / 2 : K) := by
            simp only [Ys, arrowExposureStep, Matrix.of_apply, ik, i0]
            rw [if_neg (by omega), if_pos (by simp)]
          have h2 : A i0 ik = x s := by
            simp only [A, arrowMatrix, Matrix.of_apply, i0, ik, show ¬ s.val = k by omega,
              ↓reduceDIte, s.isLt]
          rw [h1, h2]
        · intro j _ hj0
          have hjv : j.val ≠ s.val := fun h => hj0 (Fin.ext h)
          have h1 : Ys ik j = 0 := by
            simp only [Ys, arrowExposureStep, Matrix.of_apply, ik]
            rw [if_neg (by omega), if_neg (by omega)]
          rw [h1, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      change (∑ j, Ys i0 j * A j i0) + ((∑ j, Ys i1 j * A j i1) + ∑ j, Ys ik j * A j ik) = 0
      rw [ht0, ht1, htk]
      ring
    · intro i _ hi
      have hi0 : i.val ≠ s.val := fun h => hi (by simp [show i = i0 from Fin.ext h])
      have hi1 : i.val ≠ s.val + 1 := fun h => hi (by simp [show i = i1 from Fin.ext h])
      have hik : i.val ≠ k := fun h => hi (by simp [show i = ik from Fin.ext h])
      refine Finset.sum_eq_zero fun j _ => ?_
      have h1 : Ys i j = 0 := by
        simp only [Ys, arrowExposureStep, Matrix.of_apply]
        rw [if_neg (by omega), if_neg (by omega)]
      change Ys i j * A j i = 0
      rw [h1, zero_mul]
  · -- `v_s = 0 → v^T Y_s v = v_{s+1}^2`
    intro v hv0
    let Ys : Matrix (Fin (k + 1)) (Fin (k + 1)) K := arrowExposureStep s
    let i0 : Fin (k + 1) := ⟨s.val, by omega⟩
    let i1 : Fin (k + 1) := ⟨s.val + 1, by omega⟩
    change (∑ i, ∑ j, v i * Ys i j * v j) = v i1 ^ 2
    rw [Finset.sum_eq_single i1]
    · rw [Finset.sum_eq_single i1]
      · have h1 : Ys i1 i1 = 1 := by
          simp only [Ys, arrowExposureStep, Matrix.of_apply, i1]
          rw [if_pos (by simp)]
        rw [h1, mul_one, sq]
      · intro j _ hj1
        have hjv : j.val ≠ s.val + 1 := fun h => hj1 (Fin.ext h)
        have h1 : Ys i1 j = 0 := by
          simp only [Ys, arrowExposureStep, Matrix.of_apply, i1]
          rw [if_neg (by omega), if_neg (by omega)]
        rw [h1, mul_zero, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro i _ hi1
      have hiv : i.val ≠ s.val + 1 := fun h => hi1 (Fin.ext h)
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h1 : i.val = s.val
      · have hvi : v i = 0 := by
          have : i = i0 := Fin.ext h1
          rw [this]; exact hv0
        rw [hvi, zero_mul, zero_mul]
      · by_cases h2 : j.val = s.val
        · have hvj : v j = 0 := by
            have : j = i0 := Fin.ext h2
            rw [this]; exact hv0
          rw [hvj, mul_zero]
        · have hz : Ys i j = 0 := by
            simp only [Ys, arrowExposureStep, Matrix.of_apply]
            rw [if_neg (by omega), if_neg (by omega)]
          rw [hz, mul_zero, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · -- `tr(Y_k * A) = -(1/2) A_{k, k-1} - (1/2) A_{k-1, k} = -1`
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    let il : Fin (k + 1) := ⟨k - 1, by omega⟩
    let ik : Fin (k + 1) := ⟨k, by omega⟩
    have hlk : il ≠ ik := fun h => by have := congrArg Fin.val h; dsimp [il, ik] at this; omega
    have hsub : ({il, ik} : Finset (Fin (k + 1))) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hlk]
      have htl : ∑ j : Fin (k + 1), Yk il j * A j il = -(1 / 2 : K) := by
        rw [Finset.sum_eq_single ik]
        · have h1 : Yk il ik = -(1 / 2 : K) := by
            simp only [Yk, arrowExposureTerminal, Matrix.of_apply, il, ik]
            rw [if_pos (by simp)]
          have h2 : A ik il = 1 := by
            simp only [A, arrowMatrix, Matrix.of_apply, ik, il, ↓reduceDIte,
              show ¬ k - 1 = k by omega, show ¬ k - 1 < k - 1 by omega]
          rw [h1, h2, mul_one]
        · intro j _ hjk
          have hjv : j.val ≠ k := fun h => hjk (Fin.ext h)
          have h1 : Yk il j = 0 := by
            simp only [Yk, arrowExposureTerminal, Matrix.of_apply, il]
            rw [if_neg (by omega)]
          rw [h1, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have htk : ∑ j : Fin (k + 1), Yk ik j * A j ik = -(1 / 2 : K) := by
        rw [Finset.sum_eq_single il]
        · have h1 : Yk ik il = -(1 / 2 : K) := by
            simp only [Yk, arrowExposureTerminal, Matrix.of_apply, ik, il]
            rw [if_pos (by simp)]
          have h2 : A il ik = 1 := by
            simp only [A, arrowMatrix, Matrix.of_apply, il, ik, show ¬ k - 1 = k by omega,
              ↓reduceDIte, show ¬ k - 1 < k - 1 by omega]
          rw [h1, h2, mul_one]
        · intro j _ hjl
          have hjv : j.val ≠ k - 1 := fun h => hjl (Fin.ext h)
          have h1 : Yk ik j = 0 := by
            simp only [Yk, arrowExposureTerminal, Matrix.of_apply, ik]
            rw [if_neg (by omega)]
          rw [h1, zero_mul]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      change (∑ j, Yk il j * A j il) + (∑ j, Yk ik j * A j ik) = -1
      rw [htl, htk]
      ring
    · intro i _ hi
      have hil : i.val ≠ k - 1 := fun h => hi (by simp [show i = il from Fin.ext h])
      have hik : i.val ≠ k := fun h => hi (by simp [show i = ik from Fin.ext h])
      refine Finset.sum_eq_zero fun j _ => ?_
      have h1 : Yk i j = 0 := by
        simp only [Yk, arrowExposureTerminal, Matrix.of_apply]
        rw [if_neg (by omega)]
      change Yk i j * A j i = 0
      rw [h1, zero_mul]
  · -- `v_{k-1} = 0 → v^T Y_k v = 0`
    intro v hvlast
    let il : Fin (k + 1) := ⟨k - 1, by omega⟩
    change (∑ i, ∑ j, v i * Yk i j * v j) = 0
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases h1 : i.val = k - 1
    · have hvi : v i = 0 := by
        have : i = il := Fin.ext h1
        rw [this]; exact hvlast
      rw [hvi, zero_mul, zero_mul]
    · by_cases h2 : j.val = k - 1
      · have hvj : v j = 0 := by
          have : j = il := Fin.ext h2
          rw [this]; exact hvlast
        rw [hvj, mul_zero]
      · have hz : Yk i j = 0 := by
          simp only [Yk, arrowExposureTerminal, Matrix.of_apply]
          rw [if_neg (by omega)]
        rw [hz, mul_zero, zero_mul]

end Max.Hypotheses.Lmi.ArrowFacialChains
