import Max.Remeshing.RemeshingProjectionOrder
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Order certificates in acute cones

Let `K` be a subset of a real inner product space `E`, closed under addition and under
multiplication by positive reals, and acute: `0 ≤ ⟪u, v⟫_ℝ` for all `u, v ∈ K`. Let `T` and `T'`
be linear maps with `⟪T x, y⟫_ℝ = ⟪x, T' y⟫_ℝ` for all `x, y`, both mapping `K` into `K`, and let
`p ∈ K` with `p - T p ∈ K` and `p - T' p ∈ K`. If `c • p - x ∈ K` and `c • p + x ∈ K` for some
positive `c`, then `⟪p, x - T x⟫_ℝ ^ 2 ≤ ⟪p, p - T p⟫_ℝ * (‖x‖ ^ 2 - ‖T x‖ ^ 2)`. If also
`‖T y‖ ≤ ‖y‖` for every `y`, the same bound holds for every `x`. Under acuteness, `T K ⊆ K`,
`p ∈ K` and `p - T p ∈ K` alone, `0 ≤ ⟪p, p - T p⟫_ℝ ≤ ‖p‖ ^ 2`. With `b = p - T' p` and
`k = ⟪p, p - T p⟫_ℝ`, the case `k = 0` forces `b = 0`. For `0 < k` the proof bounds
`‖B x‖ ≤ ‖x‖` for the symmetric map `B y = T' (T y) + (⟪b, y⟫_ℝ / k) • b`, which maps `K` into
`K` and has `p - B p ∈ K`, from a bound on `‖B ^ m x‖` that is linear in `m`.

For steps `A k` with maps `A' k` satisfying the adjoint relation, if `0 ∈ K`, `K` is closed under
addition, each step and each `A' k` map `K` into `K`, `p (k + 1) - A k (p k) ∈ K` and
`p k - A' k (p (k + 1)) ∈ K`, then the composition `T` of the first `n` steps and the reversed
composition `T'` of the maps `A' k` satisfy the adjoint relation, map `K` into `K`, and have
`p n - T (p 0) ∈ K` and `p 0 - T' (p n) ∈ K`. If moreover `K` is closed under multiplication by
positive reals and acute, every step satisfies `‖A k y‖ ≤ ‖y‖`, `p 0 ∈ K`, and `p n = p 0`, then
`T` and `p 0` satisfy the bound above for every `x`.

On `EuclideanSpace ℝ ι` with the cone of vectors with nonnegative coordinates, a real matrix `T`
with nonnegative entries and weights `p` with `0 ≤ p`, `T *ᵥ p ≤ p` and `Tᵀ *ᵥ p ≤ p` give
`(p ⬝ᵥ (x - T *ᵥ x)) ^ 2 ≤ (p ⬝ᵥ (p - T *ᵥ p)) * (∑ j, x j ^ 2 - ∑ i, (T *ᵥ x) i ^ 2)` when every
`p j` is positive or when `T` does not increase the sum of squares. With the hypotheses of
`closed_read_le_of_order` and `0 ≤ p 0`, the absolute signed read of a closed word is at most the
root of `⟪q, q - W q⟫_ℝ` times the root of twice the loss, where `W` is the word map and
`q = ∑ j, p 0 j • φ 0 j`, and `0 ≤ ⟪q, q - W q⟫_ℝ ≤ ‖q‖ ^ 2`.
-/

namespace Max.RemeshingProjectionConeOrder

open RemeshingProjectionCycle RemeshingProjectionOrder Matrix Filter Topology
open scoped InnerProductSpace

set_option autoImplicit false

section Core

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ` for all `u, v` and `‖(B ^ m) x‖ ≤ C * (m + 1)` for every `m`,
then `‖B x‖ ≤ ‖x‖`. -/
theorem norm_le_of_growth (B : Module.End ℝ E) (symmetric : ∀ u v, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ)
    (x : E) (C : ℝ) (growth : ∀ m : ℕ, ‖(B ^ m) x‖ ≤ C * (m + 1)) : ‖B x‖ ≤ ‖x‖ := by
  by_contra! large
  have x0 : 0 < ‖x‖ := by
    refine (norm_nonneg x).lt_of_ne fun h => ?_
    rw [eq_comm, norm_eq_zero] at h
    rw [h, map_zero, norm_zero] at large
    exact lt_irrefl _ large
  set r := ‖B x‖ / ‖x‖ with hr
  have r1 : 1 < r := (one_lt_div x0).mpr large
  have convex (m : ℕ) :
      ‖(B ^ (m + 1)) x‖ ^ 2 ≤ ‖(B ^ m) x‖ * ‖(B ^ (m + 1 + 1)) x‖ := by
    have s1 : (B ^ (m + 1)) x = B ((B ^ m) x) := by rw [pow_succ', Module.End.mul_apply]
    have s2 : (B ^ (m + 1 + 1)) x = B ((B ^ (m + 1)) x) := by
      rw [pow_succ' B (m + 1), Module.End.mul_apply]
    calc
      ‖(B ^ (m + 1)) x‖ ^ 2 = ⟪(B ^ (m + 1)) x, (B ^ (m + 1)) x⟫_ℝ :=
        (real_inner_self_eq_norm_sq _).symm
      _ = ⟪(B ^ m) x, (B ^ (m + 1 + 1)) x⟫_ℝ := by rw [s2, ← symmetric, ← s1]
      _ ≤ _ := real_inner_le_norm _ _
  have grow (m : ℕ) : 0 < ‖(B ^ m) x‖ ∧ r * ‖(B ^ m) x‖ ≤ ‖(B ^ (m + 1)) x‖ := by
    induction m with
    | zero =>
      simp only [pow_zero, Module.End.one_apply, zero_add, pow_one]
      exact ⟨x0, by rw [hr, div_mul_cancel₀ _ x0.ne']⟩
    | succ m ih =>
      obtain ⟨pos, step⟩ := ih
      have pos' : 0 < ‖(B ^ (m + 1)) x‖ := lt_of_lt_of_le (mul_pos (by linarith) pos) step
      refine ⟨pos', ?_⟩
      have h : r * ‖(B ^ (m + 1)) x‖ * ‖(B ^ m) x‖ ≤
          ‖(B ^ (m + 1 + 1)) x‖ * ‖(B ^ m) x‖ := by
        nlinarith [convex m, mul_le_mul_of_nonneg_right step pos'.le]
      exact le_of_mul_le_mul_right h pos
  have lower (m : ℕ) : r ^ m * ‖x‖ ≤ ‖(B ^ m) x‖ := by
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        r ^ (m + 1) * ‖x‖ = r * (r ^ m * ‖x‖) := by ring
        _ ≤ r * ‖(B ^ m) x‖ := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ _ := (grow m).2
  have C0 : ‖x‖ ≤ C := by simpa using growth 0
  have Cpos : 0 < C := x0.trans_le C0
  have bound (m : ℕ) : ‖x‖ / C ≤ (m : ℝ) ^ 1 / r ^ m + (m : ℝ) ^ 0 / r ^ m := by
    have rm : 0 < r ^ m := pow_pos (by linarith) m
    rw [← add_div, div_le_div_iff₀ Cpos rm, pow_one, pow_zero]
    nlinarith [(lower m).trans (growth m)]
  have limit := (tendsto_pow_const_div_const_pow_of_one_lt 1 r1).add
    (tendsto_pow_const_div_const_pow_of_one_lt 0 r1)
  rw [add_zero] at limit
  obtain ⟨m, hm⟩ := (limit.eventually (gt_mem_nhds (div_pos x0 Cpos))).exists
  exact absurd (bound m) (not_le.mpr hm)

/-- Let `K` be closed under addition and under multiplication by positive reals and acute, let
`B` map `K` into `K` with `p - B p ∈ K`, and let `c • p - z ∈ K` and `c • p + z ∈ K` with
`0 < c`. Then `‖(B ^ m) z‖ ≤ c * ‖p‖` for every `m`. -/
theorem norm_pow_le_of_interval (K : Set E) (B : Module.End ℝ E) (p z : E) (c : ℝ)
    (scale : 0 < c) (add : ∀ u ∈ K, ∀ v ∈ K, u + v ∈ K)
    (smul : ∀ a : ℝ, 0 < a → ∀ u ∈ K, a • u ∈ K) (acute : ∀ u ∈ K, ∀ v ∈ K, 0 ≤ ⟪u, v⟫_ℝ)
    (positive : ∀ u ∈ K, B u ∈ K) (excessive : p - B p ∈ K) (upper : c • p - z ∈ K)
    (lower : c • p + z ∈ K) (m : ℕ) : ‖(B ^ m) z‖ ≤ c * ‖p‖ := by
  have both (m : ℕ) : c • p - (B ^ m) z ∈ K ∧ c • p + (B ^ m) z ∈ K := by
    induction m with
    | zero => simpa using ⟨upper, lower⟩
    | succ m ih =>
      have d := smul c scale _ excessive
      rw [pow_succ', Module.End.mul_apply]
      constructor
      · have e : c • p - B ((B ^ m) z) = c • (p - B p) + B (c • p - (B ^ m) z) := by
          rw [map_sub, map_smul, smul_sub]
          abel
        rw [e]
        exact add _ d _ (positive _ ih.1)
      · have e : c • p + B ((B ^ m) z) = c • (p - B p) + B (c • p + (B ^ m) z) := by
          rw [map_add, map_smul, smul_sub]
          abel
        rw [e]
        exact add _ d _ (positive _ ih.2)
  obtain ⟨u, l⟩ := both m
  have h := acute _ l _ u
  have expand : ⟪c • p + (B ^ m) z, c • p - (B ^ m) z⟫_ℝ =
      (c * ‖p‖) ^ 2 - ‖(B ^ m) z‖ ^ 2 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm (c • p) ((B ^ m) z),
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      abs_of_pos scale]
    ring
  rw [expand] at h
  nlinarith [norm_nonneg ((B ^ m) z), mul_nonneg scale.le (norm_nonneg p)]

/-- The map `y ↦ T' (T y) + (⟪b, y⟫_ℝ / k) • b`. -/
private noncomputable def gram (T T' : E →ₗ[ℝ] E) (b : E) (k : ℝ) : Module.End ℝ E where
  toFun y := T' (T y) + (⟪b, y⟫_ℝ / k) • b
  map_add' y z := by
    simp only [map_add, inner_add_right, add_div, add_smul]
    abel
  map_smul' a y := by
    simp only [map_smul, real_inner_smul_right, RingHom.id_apply, smul_add, smul_smul,
      mul_div_assoc]

private theorem read_sq_le_of_growth (K : Set E) (T T' : E →ₗ[ℝ] E) (p x : E)
    (add : ∀ u ∈ K, ∀ v ∈ K, u + v ∈ K) (smul : ∀ c : ℝ, 0 < c → ∀ u ∈ K, c • u ∈ K)
    (acute : ∀ u ∈ K, ∀ v ∈ K, 0 ≤ ⟪u, v⟫_ℝ) (adjoint : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T' y⟫_ℝ)
    (positive : ∀ u ∈ K, T u ∈ K) (positiveAdjoint : ∀ u ∈ K, T' u ∈ K) (field : p ∈ K)
    (forward : p - T p ∈ K) (backward : p - T' p ∈ K)
    (growth : 0 < ⟪p, p - T p⟫_ℝ →
      (∀ u ∈ K, gram T T' (p - T' p) ⟪p, p - T p⟫_ℝ u ∈ K) →
      p - gram T T' (p - T' p) ⟪p, p - T p⟫_ℝ p ∈ K →
      ∃ C : ℝ, ∀ m : ℕ, ‖(gram T T' (p - T' p) ⟪p, p - T p⟫_ℝ ^ m) x‖ ≤ C * (m + 1)) :
    ⟪p, x - T x⟫_ℝ ^ 2 ≤ ⟪p, p - T p⟫_ℝ * (‖x‖ ^ 2 - ‖T x‖ ^ 2) := by
  have swap (u v : E) : ⟪u, T v⟫_ℝ = ⟪T' u, v⟫_ℝ := by
    rw [real_inner_comm, adjoint, real_inner_comm]
  have readEq : ⟪p, x - T x⟫_ℝ = ⟪p - T' p, x⟫_ℝ := by
    rw [inner_sub_right, inner_sub_left, swap]
  have kEq : ⟪p, p - T p⟫_ℝ = ⟪p - T' p, p⟫_ℝ := by
    rw [inner_sub_right, inner_sub_left, swap]
  have small : ‖p - T' p‖ ^ 2 ≤ ⟪p, p - T p⟫_ℝ := by
    have h := acute _ (positiveAdjoint _ field) _ backward
    have e : ⟪p - T' p, p⟫_ℝ = ⟪p - T' p, p - T' p⟫_ℝ + ⟪T' p, p - T' p⟫_ℝ := by
      rw [real_inner_comm (p - T' p) (T' p), ← inner_add_right, sub_add_cancel]
    rw [kEq, ← real_inner_self_eq_norm_sq]
    linarith
  rcases ((sq_nonneg _).trans small).eq_or_lt with k0 | kpos
  · have b0 : p - T' p = 0 := by
      have h : ‖p - T' p‖ ^ 2 = 0 := le_antisymm (k0 ▸ small) (sq_nonneg _)
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
    rw [readEq, b0, inner_zero_left, ← k0]
    simp
  set b := p - T' p with hb
  set k := ⟪p, p - T p⟫_ℝ with hk
  set B := gram T T' b k with hB
  have apply (y : E) : B y = T' (T y) + (⟪b, y⟫_ℝ / k) • b := rfl
  have self (u v : E) : ⟪T' (T u), v⟫_ℝ = ⟪T u, T v⟫_ℝ := by
    rw [real_inner_comm, ← adjoint, real_inner_comm]
  have symm (u v : E) : ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ := by
    rw [apply, apply, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, self, ← adjoint, real_inner_comm b u]
    ring
  have quad : ⟪B x, x⟫_ℝ = ‖T x‖ ^ 2 + ⟪b, x⟫_ℝ ^ 2 / k := by
    rw [apply, inner_add_left, real_inner_smul_left, self, real_inner_self_eq_norm_sq,
      real_inner_comm x b]
    ring
  have pos : ∀ u ∈ K, B u ∈ K := by
    intro u hu
    rw [apply]
    have image := positiveAdjoint _ (positive _ hu)
    rcases (acute _ backward _ hu).eq_or_lt with h | h
    · rw [← h, zero_div, zero_smul, add_zero]
      exact image
    · exact add _ image _ (smul _ (div_pos h kpos) _ backward)
  have excess : p - B p ∈ K := by
    have e : p - B p = T' (p - T p) := by
      rw [apply, ← kEq, div_self kpos.ne', one_smul, map_sub, hb]
      abel
    rw [e]
    exact positiveAdjoint _ forward
  obtain ⟨C, hC⟩ := growth kpos pos excess
  have contract := norm_le_of_growth B symm x C hC
  have le : ⟪B x, x⟫_ℝ ≤ ‖x‖ ^ 2 :=
    (real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg x, norm_nonneg (B x)])
  rw [quad] at le
  have h : ⟪b, x⟫_ℝ ^ 2 / k ≤ ‖x‖ ^ 2 - ‖T x‖ ^ 2 := by linarith
  rw [div_le_iff₀ kpos, mul_comm] at h
  rw [readEq]
  exact h

/-- Let `K` be closed under addition and under multiplication by positive reals and acute, let
`⟪T x, y⟫_ℝ = ⟪x, T' y⟫_ℝ` for all `x, y`, let `T` and `T'` map `K` into `K`, and let `p ∈ K` with
`p - T p ∈ K` and `p - T' p ∈ K`. If `c • p - x ∈ K` and `c • p + x ∈ K` for some `0 < c`, then
`⟪p, x - T x⟫_ℝ ^ 2 ≤ ⟪p, p - T p⟫_ℝ * (‖x‖ ^ 2 - ‖T x‖ ^ 2)`. -/
theorem cone_read_sq_le_of_interval (K : Set E) (T T' : E →ₗ[ℝ] E) (p x : E) (c : ℝ)
    (add : ∀ u ∈ K, ∀ v ∈ K, u + v ∈ K) (smul : ∀ a : ℝ, 0 < a → ∀ u ∈ K, a • u ∈ K)
    (acute : ∀ u ∈ K, ∀ v ∈ K, 0 ≤ ⟪u, v⟫_ℝ) (adjoint : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T' y⟫_ℝ)
    (positive : ∀ u ∈ K, T u ∈ K) (positiveAdjoint : ∀ u ∈ K, T' u ∈ K) (field : p ∈ K)
    (forward : p - T p ∈ K) (backward : p - T' p ∈ K) (scale : 0 < c)
    (upper : c • p - x ∈ K) (lower : c • p + x ∈ K) :
    ⟪p, x - T x⟫_ℝ ^ 2 ≤ ⟪p, p - T p⟫_ℝ * (‖x‖ ^ 2 - ‖T x‖ ^ 2) :=
  read_sq_le_of_growth K T T' p x add smul acute adjoint positive positiveAdjoint field forward
    backward fun _ pos excess => ⟨c * ‖p‖, fun m =>
      (norm_pow_le_of_interval K _ p x c scale add smul acute pos excess upper lower m).trans
        (le_mul_of_one_le_right (by positivity) (by linarith [m.cast_nonneg (α := ℝ)]))⟩

/-- Let `K` be closed under addition and under multiplication by positive reals and acute, let
`⟪T x, y⟫_ℝ = ⟪x, T' y⟫_ℝ` for all `x, y`, let `T` and `T'` map `K` into `K`, let `p ∈ K` with
`p - T p ∈ K` and `p - T' p ∈ K`, and let `‖T y‖ ≤ ‖y‖` for every `y`. Then for every `x`,
`⟪p, x - T x⟫_ℝ ^ 2 ≤ ⟪p, p - T p⟫_ℝ * (‖x‖ ^ 2 - ‖T x‖ ^ 2)`. -/
theorem cone_read_sq_le (K : Set E) (T T' : E →ₗ[ℝ] E) (p x : E)
    (add : ∀ u ∈ K, ∀ v ∈ K, u + v ∈ K) (smul : ∀ c : ℝ, 0 < c → ∀ u ∈ K, c • u ∈ K)
    (acute : ∀ u ∈ K, ∀ v ∈ K, 0 ≤ ⟪u, v⟫_ℝ) (adjoint : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T' y⟫_ℝ)
    (positive : ∀ u ∈ K, T u ∈ K) (positiveAdjoint : ∀ u ∈ K, T' u ∈ K) (field : p ∈ K)
    (forward : p - T p ∈ K) (backward : p - T' p ∈ K) (contraction : ∀ y, ‖T y‖ ≤ ‖y‖) :
    ⟪p, x - T x⟫_ℝ ^ 2 ≤ ⟪p, p - T p⟫_ℝ * (‖x‖ ^ 2 - ‖T x‖ ^ 2) := by
  refine read_sq_le_of_growth K T T' p x add smul acute adjoint positive positiveAdjoint field
    forward backward fun kpos pos excess => ?_
  set b := p - T' p with hb
  set k := ⟪p, p - T p⟫_ℝ with hk
  set B := gram T T' b k with hB
  have bBound (m : ℕ) : ‖(B ^ m) b‖ ≤ ‖p‖ := by
    have h := norm_pow_le_of_interval K B p b 1 one_pos add smul acute pos excess
      (by rw [one_smul, hb, sub_sub_cancel]; exact positiveAdjoint _ field)
      (by rw [one_smul]; exact add _ field _ backward) m
    rwa [one_mul] at h
  have adjointContraction (y : E) : ‖T' y‖ ≤ ‖y‖ := by
    have h : ‖T' y‖ ^ 2 ≤ ‖T' y‖ * ‖y‖ := by
      rw [← real_inner_self_eq_norm_sq, ← adjoint]
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (contraction _) (norm_nonneg _))
    nlinarith [norm_nonneg (T' y), norm_nonneg y]
  set c₀ := ‖b‖ * ‖p‖ / k with hc₀
  have c₀nn : 0 ≤ c₀ := by positivity
  have linear (m : ℕ) : ∀ y, ‖(B ^ m) y‖ ≤ (1 + m * c₀) * ‖y‖ := by
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      rw [pow_succ, Module.End.mul_apply]
      change ‖(B ^ m) (T' (T y) + (⟪b, y⟫_ℝ / k) • b)‖ ≤ _
      rw [map_add, map_smul]
      have first : ‖(B ^ m) (T' (T y))‖ ≤ (1 + m * c₀) * ‖y‖ :=
        (ih _).trans (mul_le_mul_of_nonneg_left ((adjointContraction _).trans (contraction y))
          (by positivity))
      have second : ‖(⟪b, y⟫_ℝ / k) • (B ^ m) b‖ ≤ ‖b‖ * ‖y‖ / k * ‖p‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos kpos]
        exact mul_le_mul (div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) kpos.le)
          (bBound m) (norm_nonneg _) (by positivity)
      calc
        _ ≤ _ := norm_add_le _ _
        _ ≤ (1 + m * c₀) * ‖y‖ + ‖b‖ * ‖y‖ / k * ‖p‖ := add_le_add first second
        _ = (1 + ((m + 1 : ℕ) : ℝ) * c₀) * ‖y‖ := by
          rw [hc₀]
          push_cast
          ring
  refine ⟨(1 + c₀) * ‖x‖, fun m => (linear m x).trans ?_⟩
  have h : 0 ≤ ((m : ℝ) + c₀) * ‖x‖ := by positivity
  nlinarith

/-- If `K` is acute, `T` maps `K` into `K`, `p ∈ K`, and `p - T p ∈ K`, then
`0 ≤ ⟪p, p - T p⟫_ℝ` and `⟪p, p - T p⟫_ℝ ≤ ‖p‖ ^ 2`. -/
theorem cone_coefficient (K : Set E) (T : E →ₗ[ℝ] E) (p : E)
    (acute : ∀ u ∈ K, ∀ v ∈ K, 0 ≤ ⟪u, v⟫_ℝ) (positive : ∀ u ∈ K, T u ∈ K) (field : p ∈ K)
    (forward : p - T p ∈ K) : 0 ≤ ⟪p, p - T p⟫_ℝ ∧ ⟪p, p - T p⟫_ℝ ≤ ‖p‖ ^ 2 := by
  refine ⟨acute _ field _ forward, ?_⟩
  have h := acute _ field _ (positive _ field)
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

end Core

section Steps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The composition of the first `n` maps, the latest on the left. -/
def mapProduct (A : ℕ → Module.End ℝ E) : ℕ → Module.End ℝ E
  | 0 => 1
  | n + 1 => A n * mapProduct A n

/-- The composition of the first `n` maps, the earliest on the left. -/
def adjointProduct (A' : ℕ → Module.End ℝ E) : ℕ → Module.End ℝ E
  | 0 => 1
  | n + 1 => adjointProduct A' n * A' n

/-- Let `0 ∈ K` and `K` be closed under addition. If for every `k < n` the maps `A k` and `A' k`
satisfy `⟪A k x, y⟫_ℝ = ⟪x, A' k y⟫_ℝ`, both map `K` into `K`, `p (k + 1) - A k (p k) ∈ K`, and
`p k - A' k (p (k + 1)) ∈ K`, then `T = mapProduct A n` and `T' = adjointProduct A' n` satisfy
`⟪T x, y⟫_ℝ = ⟪x, T' y⟫_ℝ`, both map `K` into `K`, `p n - T (p 0) ∈ K`, and
`p 0 - T' (p n) ∈ K`. -/
theorem cone_order_of_steps (K : Set E) (A A' : ℕ → Module.End ℝ E) (p : ℕ → E) (n : ℕ)
    (zero : (0 : E) ∈ K) (add : ∀ u ∈ K, ∀ v ∈ K, u + v ∈ K)
    (adjoint : ∀ k < n, ∀ x y, ⟪A k x, y⟫_ℝ = ⟪x, A' k y⟫_ℝ)
    (positive : ∀ k < n, ∀ u ∈ K, A k u ∈ K) (positiveAdjoint : ∀ k < n, ∀ u ∈ K, A' k u ∈ K)
    (forward : ∀ k < n, p (k + 1) - A k (p k) ∈ K)
    (backward : ∀ k < n, p k - A' k (p (k + 1)) ∈ K) :
    (∀ x y, ⟪mapProduct A n x, y⟫_ℝ = ⟪x, adjointProduct A' n y⟫_ℝ) ∧
      (∀ u ∈ K, mapProduct A n u ∈ K) ∧ (∀ u ∈ K, adjointProduct A' n u ∈ K) ∧
      p n - mapProduct A n (p 0) ∈ K ∧ p 0 - adjointProduct A' n (p n) ∈ K := by
  induction n with
  | zero =>
    have e (y : E) : mapProduct A 0 y = y ∧ adjointProduct A' 0 y = y := ⟨rfl, rfl⟩
    refine ⟨fun _ _ => rfl, fun _ hu => hu, fun _ hu => hu, ?_, ?_⟩
    · rw [(e _).1, sub_self]
      exact zero
    · rw [(e _).2, sub_self]
      exact zero
  | succ n ih =>
    obtain ⟨Sa, Sp, Sq, Sf, Sb⟩ := ih (fun k hk => adjoint k (by omega))
      (fun k hk => positive k (by omega)) (fun k hk => positiveAdjoint k (by omega))
      (fun k hk => forward k (by omega)) (fun k hk => backward k (by omega))
    have apply (x : E) : mapProduct A (n + 1) x = A n (mapProduct A n x) := rfl
    have applyAdjoint (y : E) :
        adjointProduct A' (n + 1) y = adjointProduct A' n (A' n y) := rfl
    refine ⟨fun x y => ?_, fun u hu => ?_, fun u hu => ?_, ?_, ?_⟩
    · rw [apply, applyAdjoint, adjoint n (by omega), Sa]
    · rw [apply]
      exact positive n (by omega) _ (Sp u hu)
    · rw [applyAdjoint]
      exact Sq _ (positiveAdjoint n (by omega) u hu)
    · have e : p (n + 1) - mapProduct A (n + 1) (p 0) =
          (p (n + 1) - A n (p n)) + A n (p n - mapProduct A n (p 0)) := by
        rw [apply, map_sub]
        abel
      rw [e]
      exact add _ (forward n (by omega)) _ (positive n (by omega) _ Sf)
    · have e : p 0 - adjointProduct A' (n + 1) (p (n + 1)) =
          (p 0 - adjointProduct A' n (p n)) + adjointProduct A' n (p n - A' n (p (n + 1))) := by
        rw [applyAdjoint, map_sub]
        abel
      rw [e]
      exact add _ Sb _ (Sq _ (backward n (by omega)))

/-- Let `K` contain `0`, be closed under addition and under multiplication by positive reals,
and be acute. Let the first `n` steps satisfy the hypotheses of `cone_order_of_steps` and
`‖A k y‖ ≤ ‖y‖` for every `y` and every `k < n`, let `p 0 ∈ K`, and let `p n = p 0`. Then the
composition `T` of the steps satisfies
`⟪p 0, x - T x⟫_ℝ ^ 2 ≤ ⟪p 0, p 0 - T (p 0)⟫_ℝ * (‖x‖ ^ 2 - ‖T x‖ ^ 2)` for every `x`. -/
theorem cone_read_sq_le_of_steps (K : Set E) (A A' : ℕ → Module.End ℝ E) (p : ℕ → E) (n : ℕ)
    (x : E) (zero : (0 : E) ∈ K) (add : ∀ u ∈ K, ∀ v ∈ K, u + v ∈ K)
    (smul : ∀ c : ℝ, 0 < c → ∀ u ∈ K, c • u ∈ K) (acute : ∀ u ∈ K, ∀ v ∈ K, 0 ≤ ⟪u, v⟫_ℝ)
    (adjoint : ∀ k < n, ∀ x y, ⟪A k x, y⟫_ℝ = ⟪x, A' k y⟫_ℝ)
    (positive : ∀ k < n, ∀ u ∈ K, A k u ∈ K) (positiveAdjoint : ∀ k < n, ∀ u ∈ K, A' k u ∈ K)
    (forward : ∀ k < n, p (k + 1) - A k (p k) ∈ K)
    (backward : ∀ k < n, p k - A' k (p (k + 1)) ∈ K)
    (contraction : ∀ k < n, ∀ y, ‖A k y‖ ≤ ‖y‖) (field : p 0 ∈ K) (periodic : p n = p 0) :
    ⟪p 0, x - mapProduct A n x⟫_ℝ ^ 2 ≤
      ⟪p 0, p 0 - mapProduct A n (p 0)⟫_ℝ * (‖x‖ ^ 2 - ‖mapProduct A n x‖ ^ 2) := by
  obtain ⟨Ta, Tp, Tq, Tf, Tb⟩ :=
    cone_order_of_steps K A A' p n zero add adjoint positive positiveAdjoint forward backward
  rw [periodic] at Tf Tb
  have shrink : ∀ m ≤ n, ∀ y, ‖mapProduct A m y‖ ≤ ‖y‖ := by
    intro m
    induction m with
    | zero => intro _ y; rfl
    | succ m ih =>
      intro hm y
      exact (contraction m (by omega) _).trans (ih (by omega) y)
  exact cone_read_sq_le K _ _ (p 0) x add smul acute Ta Tp Tq field Tf Tb (shrink n le_rfl)

end Steps

section Orthant

variable {ι : Type*}

/-- The vectors with nonnegative coordinates. -/
def orthant : Set (EuclideanSpace ℝ ι) := {v | 0 ≤ WithLp.ofLp v}

theorem toLp_mem_orthant (v : ι → ℝ) : WithLp.toLp 2 v ∈ (orthant : Set (EuclideanSpace ℝ ι)) ↔
    0 ≤ v := Iff.rfl

/-- `orthant` is closed under addition. -/
theorem orthant_add : ∀ u ∈ (orthant : Set (EuclideanSpace ℝ ι)), ∀ v ∈ orthant,
    u + v ∈ orthant := fun u hu v hv => by
  change 0 ≤ WithLp.ofLp (u + v)
  rw [WithLp.ofLp_add]
  exact add_nonneg hu hv

/-- `orthant` is closed under multiplication by positive reals. -/
theorem orthant_smul : ∀ c : ℝ, 0 < c → ∀ u ∈ (orthant : Set (EuclideanSpace ℝ ι)),
    c • u ∈ orthant := fun c hc u hu => by
  change 0 ≤ WithLp.ofLp (c • u)
  rw [WithLp.ofLp_smul]
  exact smul_nonneg hc.le hu

variable [Fintype ι]

theorem inner_toLp (u v : ι → ℝ) :
    ⟪(WithLp.toLp 2 u : EuclideanSpace ℝ ι), WithLp.toLp 2 v⟫_ℝ = u ⬝ᵥ v := by
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]

theorem norm_toLp_sq (v : ι → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ ^ 2 = ∑ i, v i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp]
  simp [dotProduct, sq]

/-- `orthant` is acute. -/
theorem orthant_acute : ∀ u ∈ (orthant : Set (EuclideanSpace ℝ ι)), ∀ v ∈ orthant,
    0 ≤ ⟪u, v⟫_ℝ := fun u hu v hv => by
  rw [← WithLp.toLp_ofLp (x := u), ← WithLp.toLp_ofLp (x := v), inner_toLp]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hu i) (hv i)

variable [DecidableEq ι]

/-- The matrix `M` acting on `EuclideanSpace ℝ ι`. -/
noncomputable def matrixMap (M : Matrix ι ι ℝ) : Module.End ℝ (EuclideanSpace ℝ ι) :=
  Matrix.toLpLin 2 2 M

theorem matrixMap_apply (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    matrixMap M v = WithLp.toLp 2 (M *ᵥ WithLp.ofLp v) := rfl

/-- `⟪matrixMap M x, y⟫_ℝ = ⟪x, matrixMap Mᵀ y⟫_ℝ`. -/
theorem matrixMap_adjoint (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪matrixMap M x, y⟫_ℝ = ⟪x, matrixMap Mᵀ y⟫_ℝ := by
  simp only [matrixMap_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_mulVec, mulVec_transpose]

/-- A matrix with nonnegative entries maps `orthant` into `orthant`. -/
theorem orthant_positive {M : Matrix ι ι ℝ} (nonneg : ∀ i j, 0 ≤ M i j) :
    ∀ u ∈ (orthant : Set (EuclideanSpace ℝ ι)), matrixMap M u ∈ orthant := fun u hu => by
  rw [matrixMap_apply, toLp_mem_orthant]
  exact mulVec_nonneg nonneg hu

private theorem orthant_defect (M : Matrix ι ι ℝ) (p : ι → ℝ) (le : M *ᵥ p ≤ p) :
    WithLp.toLp 2 p - matrixMap M (WithLp.toLp 2 p) ∈ (orthant : Set (EuclideanSpace ℝ ι)) := by
  rw [matrixMap_apply, WithLp.ofLp_toLp, ← WithLp.toLp_sub, toLp_mem_orthant]
  exact sub_nonneg.mpr le

private theorem orthant_translate (T : Matrix ι ι ℝ) (p x : ι → ℝ) :
    ⟪(WithLp.toLp 2 p : EuclideanSpace ℝ ι), WithLp.toLp 2 x - matrixMap T (WithLp.toLp 2 x)⟫_ℝ =
        p ⬝ᵥ (x - T *ᵥ x) ∧
      ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ ^ 2 -
          ‖matrixMap T (WithLp.toLp 2 x)‖ ^ 2 = ∑ j, x j ^ 2 - ∑ i, (T *ᵥ x) i ^ 2 := by
  rw [matrixMap_apply, WithLp.ofLp_toLp, ← WithLp.toLp_sub, inner_toLp, norm_toLp_sq,
    norm_toLp_sq]
  exact ⟨rfl, rfl⟩

/-- If `T` has nonnegative entries, `0 ≤ p`, and `T *ᵥ p ≤ p`, then
`0 ≤ p ⬝ᵥ (p - T *ᵥ p)` and `p ⬝ᵥ (p - T *ᵥ p) ≤ ∑ j, p j ^ 2`. -/
theorem orthant_coefficient (T : Matrix ι ι ℝ) (p : ι → ℝ) (nonneg : ∀ i j, 0 ≤ T i j)
    (weights : 0 ≤ p) (forward : T *ᵥ p ≤ p) :
    0 ≤ p ⬝ᵥ (p - T *ᵥ p) ∧ p ⬝ᵥ (p - T *ᵥ p) ≤ ∑ j, p j ^ 2 := by
  have h := cone_coefficient orthant (matrixMap T) (WithLp.toLp 2 p) orthant_acute
    (orthant_positive nonneg) weights (orthant_defect T p forward)
  rwa [matrixMap_apply, WithLp.ofLp_toLp, ← WithLp.toLp_sub, inner_toLp, norm_toLp_sq] at h

/-- If `T` has nonnegative entries, every `p j` is positive, `T *ᵥ p ≤ p`, and `Tᵀ *ᵥ p ≤ p`,
then `(p ⬝ᵥ (x - T *ᵥ x)) ^ 2 ≤ (p ⬝ᵥ (p - T *ᵥ p)) * (∑ j, x j ^ 2 - ∑ i, (T *ᵥ x) i ^ 2)`. -/
theorem read_sq_le_of_positive (T : Matrix ι ι ℝ) (p x : ι → ℝ) (nonneg : ∀ i j, 0 ≤ T i j)
    (positive : ∀ j, 0 < p j) (forward : T *ᵥ p ≤ p) (backward : Tᵀ *ᵥ p ≤ p) :
    (p ⬝ᵥ (x - T *ᵥ x)) ^ 2 ≤ (p ⬝ᵥ (p - T *ᵥ p)) * (∑ j, x j ^ 2 - ∑ i, (T *ᵥ x) i ^ 2) := by
  set c : ℝ := 1 + ∑ j, |x j| / p j with hc
  have large (i : ι) : |x i| ≤ c * p i := by
    have single : |x i| / p i ≤ ∑ j, |x j| / p j :=
      Finset.single_le_sum (f := fun j => |x j| / p j)
        (fun j _ => div_nonneg (abs_nonneg _) (positive j).le) (Finset.mem_univ i)
    have h := (div_le_iff₀ (positive i)).mp single
    nlinarith [positive i]
  have scale : 0 < c := by
    have : 0 ≤ ∑ j, |x j| / p j :=
      Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (positive j).le
    linarith
  have upper : c • WithLp.toLp 2 p - WithLp.toLp 2 x ∈ (orthant : Set (EuclideanSpace ℝ ι)) := by
    rw [← WithLp.toLp_smul, ← WithLp.toLp_sub, toLp_mem_orthant]
    intro i
    simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [le_abs_self (x i), large i]
  have lower : c • WithLp.toLp 2 p + WithLp.toLp 2 x ∈ (orthant : Set (EuclideanSpace ℝ ι)) := by
    rw [← WithLp.toLp_smul, ← WithLp.toLp_add, toLp_mem_orthant]
    intro i
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [neg_abs_le (x i), large i]
  have h := cone_read_sq_le_of_interval orthant (matrixMap T) (matrixMap Tᵀ) (WithLp.toLp 2 p)
    (WithLp.toLp 2 x) c orthant_add orthant_smul orthant_acute (matrixMap_adjoint T)
    (orthant_positive nonneg) (orthant_positive fun i j => nonneg j i)
    (fun i => (positive i).le) (orthant_defect T p forward) (orthant_defect Tᵀ p backward) scale
    upper lower
  obtain ⟨read, energy⟩ := orthant_translate T p x
  obtain ⟨coefficient, -⟩ := orthant_translate T p p
  rwa [read, energy, coefficient] at h

/-- If `T` has nonnegative entries, `0 ≤ p`, `T *ᵥ p ≤ p`, `Tᵀ *ᵥ p ≤ p`, and
`∑ i, (T *ᵥ y) i ^ 2 ≤ ∑ i, y i ^ 2` for every `y`, then
`(p ⬝ᵥ (x - T *ᵥ x)) ^ 2 ≤ (p ⬝ᵥ (p - T *ᵥ p)) * (∑ j, x j ^ 2 - ∑ i, (T *ᵥ x) i ^ 2)`. -/
theorem read_sq_le_of_orthant (T : Matrix ι ι ℝ) (p x : ι → ℝ) (nonneg : ∀ i j, 0 ≤ T i j)
    (weights : 0 ≤ p) (forward : T *ᵥ p ≤ p) (backward : Tᵀ *ᵥ p ≤ p)
    (contraction : ∀ y, ∑ i, (T *ᵥ y) i ^ 2 ≤ ∑ i, y i ^ 2) :
    (p ⬝ᵥ (x - T *ᵥ x)) ^ 2 ≤ (p ⬝ᵥ (p - T *ᵥ p)) * (∑ j, x j ^ 2 - ∑ i, (T *ᵥ x) i ^ 2) := by
  have shrink (y : EuclideanSpace ℝ ι) : ‖matrixMap T y‖ ≤ ‖y‖ := by
    have h : ‖matrixMap T y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [← WithLp.toLp_ofLp (x := y), matrixMap_apply, WithLp.ofLp_toLp, norm_toLp_sq,
        norm_toLp_sq]
      exact contraction _
    nlinarith [norm_nonneg (matrixMap T y), norm_nonneg y]
  have h := cone_read_sq_le orthant (matrixMap T) (matrixMap Tᵀ) (WithLp.toLp 2 p)
    (WithLp.toLp 2 x) orthant_add orthant_smul orthant_acute (matrixMap_adjoint T)
    (orthant_positive nonneg) (orthant_positive fun i j => nonneg j i) weights
    (orthant_defect T p forward) (orthant_defect Tᵀ p backward) shrink
  obtain ⟨read, energy⟩ := orthant_translate T p x
  obtain ⟨coefficient, -⟩ := orthant_translate T p p
  rwa [read, energy, coefficient] at h

/-- The conclusion of `read_sq_le_of_order`, obtained from `read_sq_le_of_positive`,
`orthant_coefficient`, and `sq_mulVec_le`. -/
theorem read_sq_le_of_order_via_cone (T : Matrix ι ι ℝ) (p x : ι → ℝ)
    (nonneg : ∀ i j, 0 ≤ T i j) (positive : ∀ j, 0 < p j) (forward : T *ᵥ p ≤ p)
    (backward : Tᵀ *ᵥ p ≤ p) :
    (p ⬝ᵥ (x - T *ᵥ x)) ^ 2 ≤ (∑ j, p j ^ 2) * (∑ j, x j ^ 2 - ∑ i, (T *ᵥ x) i ^ 2) := by
  have weights : 0 ≤ p := fun j => (positive j).le
  have drop : 0 ≤ ∑ j, x j ^ 2 - ∑ i, (T *ᵥ x) i ^ 2 := by
    have schur := sq_mulVec_le T p x nonneg weights forward
      (fun j h => absurd h (positive j).ne')
    have each : ∑ j, (Tᵀ *ᵥ p) j * (x j ^ 2 / p j) ≤ ∑ j, x j ^ 2 :=
      Finset.sum_le_sum fun j _ => by
        have h := mul_le_mul_of_nonneg_right (backward j)
          (div_nonneg (sq_nonneg (x j)) (positive j).le)
        rwa [mul_div_cancel₀ _ (positive j).ne'] at h
    linarith
  exact (read_sq_le_of_positive T p x nonneg positive forward backward).trans
    (mul_le_mul_of_nonneg_right (orthant_coefficient T p nonneg weights forward).2 drop)

end Orthant

section Frames

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Assume the hypotheses of `closed_read_le_of_order`, `0 ≤ p 0`, and
`q = ∑ j, p 0 j • φ 0 j`. Then the absolute signed read of `g` is at most the root of
`⟪q, q - wordMap w q⟫_ℝ` times the root of twice the loss, and
`0 ≤ ⟪q, q - wordMap w q⟫_ℝ ≤ ‖q‖ ^ 2`. -/
theorem closed_read_le_of_order_sharp (w : List (Projection H)) (φ : ℕ → ι → H)
    (A : ℕ → Matrix ι ι ℝ) (p : ℕ → ι → ℝ) (q g x : H)
    (orthonormal : Orthonormal ℝ (φ 0)) (closed : φ w.length = φ 0)
    (transport : ∀ k (hk : k < w.length) j, w[k] (φ k j) = ∑ i, A k i j • φ (k + 1) i)
    (nonneg : ∀ k < w.length, ∀ i j, 0 ≤ A k i j)
    (forward : ∀ k < w.length, A k *ᵥ p k ≤ p (k + 1))
    (backward : ∀ k < w.length, (A k)ᵀ *ᵥ p (k + 1) ≤ p k)
    (periodic : p w.length = p 0) (weights : 0 ≤ p 0) (field : q = ∑ j, p 0 j • φ 0 j)
    (read : ∀ j, ⟪g, φ 0 j⟫_ℝ = p 0 j) (start : x ∈ Submodule.span ℝ (Set.range (φ 0))) :
    |⟪g, wordMap w x - x⟫_ℝ| ≤ Real.sqrt ⟪q, q - wordMap w q⟫_ℝ * Real.sqrt (2 * loss w x) ∧
      0 ≤ ⟪q, q - wordMap w q⟫_ℝ ∧ ⟪q, q - wordMap w q⟫_ℝ ≤ ‖q‖ ^ 2 := by
  obtain ⟨T0, Tf, Tb⟩ := order_of_steps A p w.length nonneg forward backward
  rw [periodic] at Tf Tb
  set T := stepProduct A w.length with hT
  have returns (j : ι) : wordMap w (φ 0 j) = ∑ i, T i j • φ 0 i := by
    have h := wordMap_take_frame w φ A transport w.length le_rfl j
    rwa [List.take_length, closed] at h
  have image := map_combination (wordMap w) (φ 0) (φ 0) T returns
  have contraction (d : ι → ℝ) : ∑ i, (T *ᵥ d) i ^ 2 ≤ ∑ i, d i ^ 2 := by
    rw [← norm_combination_sq orthonormal, ← norm_combination_sq orthonormal, ← image]
    exact wordMap_sq_contraction w _
  have coefficient : ⟪q, q - wordMap w q⟫_ℝ = p 0 ⬝ᵥ (p 0 - T *ᵥ p 0) := by
    rw [field, image, ← Finset.sum_sub_distrib]
    simp only [← sub_smul]
    rw [orthonormal.inner_sum]
    simp [dotProduct]
  obtain ⟨k0, k1⟩ := orthant_coefficient T (p 0) T0 weights Tf
  refine ⟨?_, coefficient ▸ k0, ?_⟩
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp start
    obtain ⟨readEq, energy⟩ := closed_coordinates w (φ 0) T g orthonormal returns c
    have core := read_sq_le_of_orthant T (p 0) c T0 weights Tf Tb contraction
    have flip : ⟪g, wordMap w (∑ j, c j • φ 0 j) - ∑ j, c j • φ 0 j⟫_ℝ =
        -(p 0 ⬝ᵥ (c - T *ᵥ c)) := by
      rw [readEq, dotProduct_sub, dotProduct, dotProduct, ← Finset.sum_sub_distrib,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [read]
      ring
    rw [flip, abs_neg, coefficient, energy, ← Real.sqrt_mul k0, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt core
  · rw [coefficient, field, norm_combination_sq orthonormal]
    exact k1

end Frames

end Max.RemeshingProjectionConeOrder

/-- info: 'Max.RemeshingProjectionConeOrder.cone_read_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionConeOrder.cone_read_sq_le

/-- info: 'Max.RemeshingProjectionConeOrder.cone_read_sq_le_of_interval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionConeOrder.cone_read_sq_le_of_interval

/-- info: 'Max.RemeshingProjectionConeOrder.cone_order_of_steps' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionConeOrder.cone_order_of_steps

/-- info: 'Max.RemeshingProjectionConeOrder.cone_read_sq_le_of_steps' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionConeOrder.cone_read_sq_le_of_steps

/-- info: 'Max.RemeshingProjectionConeOrder.read_sq_le_of_orthant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionConeOrder.read_sq_le_of_orthant

/-- info: 'Max.RemeshingProjectionConeOrder.read_sq_le_of_order_via_cone' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionConeOrder.read_sq_le_of_order_via_cone

/-- info: 'Max.RemeshingProjectionConeOrder.closed_read_le_of_order_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingProjectionConeOrder.closed_read_le_of_order_sharp
