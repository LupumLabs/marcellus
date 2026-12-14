import Navier.Endpoint.ReleaseInverse.Recovery
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Exact conditioning controls for the cyclic release inverse. At a one-sided
rate, aging a vertex is tangent to moving the fresh release along its adjacent
edge. The cancellation occurs in every cyclic character. A directed jump rate still
gives a square-root age modulus through its first three Poisson weights. -/

namespace Navier.ReleaseInverse

open Navier.Semantics
open HybridModel FieldSampling CyclicSpectrum
open scoped NNReal Fin.IntCast

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- Rightward transport with a single jump rate. -/
def rightOnlyRates (rate : ℝ≥0) : Coefficients := ⟨rate, 0, 0⟩

theorem rightOnly_symbol {n : ℕ} [NeZero n] (rate : ℝ≥0) (ψ : AddChar (Fin n) ℂ) :
    symbol (rightOnlyRates rate) ψ = ((rate : ℝ) : ℂ) * (ψ 1 - 1) := by
  simp [symbol, rightOnlyRates, mul_sub]

/-- The exact zero-background release on the ring of length four. Position
and cell coordinate agree on the first edge. -/
def releasedFour (position stock : ℝ) : Field 4 := by
  letI : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩
  exact deposit (0 : Field 4) ⟨(position : AddCircle (4 : ℝ)), stock⟩

private theorem releasedFour_eq (u m : ℝ) (hu : 0 ≤ u) (hu' : u < 1) :
    releasedFour u m = m • adjacent (0 : Fin 4) u := by
  letI : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩
  have hmem : u ∈ Set.Ico (0 : ℝ) (0 + 4) := ⟨hu, by linarith⟩
  have hcoord : coordinate (L := (4 : ℝ)) 4 (u : AddCircle (4 : ℝ)) = u := by
    unfold coordinate
    rw [AddCircle.equivIco_coe_of_mem hmem]
    norm_num
  have hfloor : ⌊u⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hu, hu'⟩
  have hfract := Int.fract_eq_self.mpr ⟨hu, hu'⟩
  have hz : (Fin.intCast (0 : ℤ) : Fin 4) = 0 := by decide
  simp only [releasedFour, deposit, hcoord, hfloor, hfract, hz, adjacent, zero_add, smul_add]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> ring

private theorem coefficient_origin_edge_four (ψ : AddChar (Fin 4) ℂ) (u : ℝ) :
    coefficient ψ (adjacent (0 : Fin 4) u) = 1 + (u : ℂ) * (ψ 1 - 1) := by
  rw [adjacent, CyclicSpectrum.coefficient_adjacent]
  simp
  ring

private theorem rightOnly_young_residual (ψ : AddChar (Fin 4) ℂ) (t : ℝ) :
    coefficient ψ (evolve (rightOnlyRates 1) t (adjacent (0 : Fin 4) 0)) -
      coefficient ψ (adjacent (0 : Fin 4) t) =
      Complex.exp ((t : ℂ) * (ψ 1 - 1)) - 1 - (t : ℂ) * (ψ 1 - 1) := by
  rw [coefficient_evolve, rightOnly_symbol, coefficient_origin_edge_four, coefficient_origin_edge_four]
  simp
  ring

/-- Exact signed observation residual for an aged vertex release and a fresh
release with fraction `t` on its outgoing edge. -/
theorem rightOnly_release_residual_four (ψ : AddChar (Fin 4) ℂ) (t : ℝ)
    (ht : 0 ≤ t) (ht' : t < 1) :
    coefficient ψ (evolve (rightOnlyRates 1) t (releasedFour 0 1)) -
      coefficient ψ (releasedFour t 1) =
      Complex.exp ((t : ℂ) * (ψ 1 - 1)) - 1 - (t : ℂ) * (ψ 1 - 1) := by
  rw [releasedFour_eq 0 1 (by norm_num) (by norm_num), releasedFour_eq t 1 ht ht',
    one_smul, one_smul, rightOnly_young_residual]

private theorem rightOnly_young_residual_derivative (ψ : AddChar (Fin 4) ℂ) :
    HasDerivAt (fun t : ℝ =>
      coefficient ψ (evolve (rightOnlyRates 1) t (adjacent (0 : Fin 4) 0)) -
        coefficient ψ (adjacent (0 : Fin 4) t)) 0 0 := by
  simp_rw [rightOnly_young_residual]
  let z := ψ 1 - 1
  have hm : HasDerivAt (fun w : ℂ => w * z) z 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).mul_const z
  have he : HasDerivAt (fun w : ℂ => Complex.exp (w * z)) z 0 := by
    simpa [Function.comp_def] using (Complex.hasDerivAt_exp (0 * z)).comp (0 : ℂ) hm
  have h : HasDerivAt (fun w : ℂ => Complex.exp (w * z) - 1 - w * z) 0 0 := by
    change HasDerivAt (((fun w : ℂ => Complex.exp (w * z) - 1) -
      fun w : ℂ => w * z)) 0 0
    simpa only [sub_self] using (he.sub_const (1 : ℂ)).sub hm
  exact h.comp_ofReal

/-- The signed residual of the actual releases has zero one-sided derivative
at the endpoint of the edge. -/
theorem rightOnly_release_residual_derivative_four (ψ : AddChar (Fin 4) ℂ) :
    HasDerivWithinAt (fun t : ℝ =>
      coefficient ψ (evolve (rightOnlyRates 1) t (releasedFour 0 1)) -
        coefficient ψ (releasedFour t 1)) 0 (Set.Ico (0 : ℝ) 1) 0 := by
  apply (rightOnly_young_residual_derivative ψ).hasDerivWithinAt.congr
  · intro t ht
    rw [releasedFour_eq 0 1 (by norm_num) (by norm_num), releasedFour_eq t 1 ht.1 ht.2,
      one_smul, one_smul]
  · rw [releasedFour_eq 0 1 (by norm_num) (by norm_num), one_smul]

private theorem rightOnly_young_observation_quadratic (ψ : AddChar (Fin 4) ℂ) (t : ℝ)
    (ht : ‖t‖ ≤ 1 / 2) :
    ‖coefficient ψ (evolve (rightOnlyRates 1) t (adjacent (0 : Fin 4) 0)) -
      coefficient ψ (adjacent (0 : Fin 4) t)‖ ≤ 4 * t ^ 2 := by
  have hz : ‖ψ 1 - 1‖ ≤ 2 := by
    simpa only [ψ.norm_apply, norm_one, one_add_one_eq_two] using norm_sub_le (ψ 1) (1 : ℂ)
  have hnorm : ‖(t : ℂ) * (ψ 1 - 1)‖ ≤ ‖t‖ * 2 := by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  have hsmall : ‖(t : ℂ) * (ψ 1 - 1)‖ ≤ 1 := by
    linarith only [hnorm, ht]
  rw [rightOnly_young_residual]
  calc
    _ ≤ ‖(t : ℂ) * (ψ 1 - 1)‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le hsmall
    _ ≤ (‖t‖ * 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = _ := by norm_num [Real.norm_eq_abs, mul_pow, mul_comm]

/-- The quadratic contact is uniform over all characters of four cells. -/
theorem rightOnly_release_observation_quadratic_four (ψ : AddChar (Fin 4) ℂ) {t : ℝ}
    (ht : 0 ≤ t) (hs : t ≤ 1 / 2) :
    ‖coefficient ψ (evolve (rightOnlyRates 1) t (releasedFour 0 1)) -
      coefficient ψ (releasedFour t 1)‖ ≤ 4 * t ^ 2 := by
  rw [releasedFour_eq 0 1 (by norm_num) (by norm_num),
    releasedFour_eq t 1 ht (by linarith), one_smul, one_smul]
  exact rightOnly_young_observation_quadratic ψ t (by simpa [Real.norm_of_nonneg ht] using hs)

/-- The same quadratic contact holds when every cell value is observed. -/
theorem rightOnly_release_field_quadratic_four {t : ℝ} (ht : 0 ≤ t) (hs : t ≤ 1 / 2) :
    ‖evolve (rightOnlyRates 1) t (releasedFour 0 1) - releasedFour t 1‖ ≤ 4 * t ^ 2 := by
  let r := evolve (rightOnlyRates 1) t (releasedFour 0 1) - releasedFour t 1
  change ‖r‖ ≤ 4 * t ^ 2
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  calc
    ‖r i‖ = ‖(r i : ℂ)‖ := (Complex.norm_real _).symm
    _ = ‖(4 : ℂ)⁻¹ * ∑ ψ : AddChar (Fin 4) ℂ, coefficient ψ r * ψ (-i)‖ := by
      rw [reconstruct]
      norm_num
    _ ≤ (4 : ℝ)⁻¹ * ∑ ψ : AddChar (Fin 4) ℂ, ‖coefficient ψ r * ψ (-i)‖ := by
      rw [norm_mul, norm_inv, show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (4 : ℝ)⁻¹ * ∑ _ : AddChar (Fin 4) ℂ, 4 * t ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro ψ _
      rw [norm_mul, ψ.norm_apply, mul_one]
      simpa only [r, map_sub] using rightOnly_release_observation_quadratic_four ψ ht hs
    _ = 4 * t ^ 2 := by simp [AddChar.card_eq]

/-- For every positive age window and every proposed finite coefficient,
a pair of admitted releases violates the uniform linear bound on elapsed
age in the full field and in each individual character. -/
theorem rightOnly_no_uniform_age_lipschitz_four {T : ℝ} (hT : 0 < T) (C : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ T ∧ t ≤ 1 / 2 ∧
      C * ‖evolve (rightOnlyRates 1) t (releasedFour 0 1) - releasedFour t 1‖ < t ∧
      ∀ ψ : AddChar (Fin 4) ℂ, C *
        ‖coefficient ψ (evolve (rightOnlyRates 1) t (releasedFour 0 1)) -
          coefficient ψ (releasedFour t 1)‖ < t := by
  let η : ℝ := 1 / (8 * (|C| + 1))
  have hden : 0 < 8 * (|C| + 1) := by positivity
  have hη : 0 < η := one_div_pos.mpr hden
  let t := min T η
  have ht : 0 < t := lt_min hT hη
  have htη : t ≤ η := min_le_right _ _
  have hscaled : t * (8 * (|C| + 1)) ≤ 1 := (le_div_iff₀ hden).mp htη
  have hη_le : η ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num)
    (by linarith only [abs_nonneg C])
  have hs : t ≤ 1 / 2 := by linarith only [htη.trans hη_le]
  have paid (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 4 * t ^ 2) : C * e < t := by
    have hratio : 4 * |C| * t ≤ 1 / 2 := by nlinarith only [hscaled, ht.le]
    calc
      _ ≤ |C| * e := mul_le_mul_of_nonneg_right (le_abs_self _) he
      _ ≤ |C| * (4 * t ^ 2) := mul_le_mul_of_nonneg_left he' (abs_nonneg _)
      _ = (4 * |C| * t) * t := by ring
      _ ≤ (1 / 2 : ℝ) * t := mul_le_mul_of_nonneg_right hratio ht.le
      _ < t := by linarith only [ht]
  refine ⟨t, ht, min_le_left _ _, hs, paid _ (norm_nonneg _) ?_, ?_⟩
  · exact rightOnly_release_field_quadratic_four ht.le hs
  · intro ψ
    exact paid _ (norm_nonneg _) (rightOnly_release_observation_quadratic_four ψ ht.le hs)

/-- Without either jump rate the exact flow leaves every field unchanged. -/
theorem immobile_evolve {n : ℕ} (t : ℝ) (q : Field n) :
    evolve (rightOnlyRates 0) t q = q := by
  have hz : generator n (rightOnlyRates 0) = 0 := by
    ext q i
    simp [generator_apply, rightOnlyRates]
  simp [evolve, hz]

/-- Direction of the one enabled jump. -/
inductive JumpDirection where
  | left
  | right

/-- One jump direction with a nonnegative rate. Packet drift is zero. -/
def directedRates (direction : JumpDirection) (rate : ℝ≥0) : Coefficients :=
  match direction with
  | .left => ⟨0, rate, 0⟩
  | .right => rightOnlyRates rate

/-- The increment of a vertex in the chosen jump direction. -/
def directedStep {n : ℕ} [NeZero n] (direction : JumpDirection) : Fin n :=
  match direction with
  | .left => -1
  | .right => 1

private def jumpMap {n : ℕ} [NeZero n] (step : Fin n) : Field n →L[ℝ] Field n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q j => q (j - step)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem jumpMap_apply {n : ℕ} [NeZero n] (step : Fin n) (q : Field n) (j : Fin n) :
    jumpMap step q j = q (j - step) := rfl

private theorem directed_generator {n : ℕ} [NeZero n] (direction : JumpDirection) (rate : ℝ≥0) :
    generator n (directedRates direction rate) = (rate : ℝ) • (jumpMap (directedStep direction) - 1) := by
  ext q j
  rw [generator_apply]
  change _ = (rate : ℝ) * (jumpMap (directedStep direction) q j - q j)
  cases direction <;>
    simp [directedRates, rightOnlyRates, directedStep, jumpMap_apply, finRotate_apply,
      finRotate_symm_apply, sub_eq_add_neg, mul_add]

private theorem jump_pow_apply {n : ℕ} [NeZero n] (step : Fin n) (q : Field n) (j : Fin n)
    (k : ℕ) : (jumpMap step ^ k) q j = q (j - k • step) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, jumpMap_apply, ih, sub_sub, succ_nsmul, add_comm step]

private theorem directed_evolve_exp {n : ℕ} [NeZero n] (direction : JumpDirection) (rate : ℝ≥0)
    (t : ℝ) (q : Field n) :
    evolve (directedRates direction rate) t q =
      Real.exp (-((rate : ℝ) * t)) •
        (NormedSpace.exp (((rate : ℝ) * t) • jumpMap (directedStep direction))) q := by
  let x := (rate : ℝ) * t
  let incoming := x • (jumpMap (directedStep direction : Fin n))
  change evolve (directedRates direction rate) t q = Real.exp (-x) • (NormedSpace.exp incoming) q
  have exponent : t • generator n (directedRates direction rate) =
      (-x) • (1 : Field n →L[ℝ] Field n) + incoming := by
    rw [directed_generator]
    dsimp [incoming, x]
    module
  have commute : Commute ((-x) • (1 : Field n →L[ℝ] Field n)) incoming :=
    (Commute.one_left incoming).smul_left _
  have scalar : NormedSpace.exp ((-x) • (1 : Field n →L[ℝ] Field n)) =
      Real.exp (-x) • (1 : Field n →L[ℝ] Field n) := by
    simpa only [Algebra.algebraMap_eq_smul_one, ← Real.exp_eq_exp_ℝ] using
      (NormedSpace.algebraMap_exp_comm (𝔸 := Field n →L[ℝ] Field n) (-x)).symm
  rw [evolve, exponent, exponential_add _ _ commute, scalar, smul_mul_assoc, one_mul]
  rfl

/-- The contribution of exactly k directed jumps gives a lower bound on the
mass at the corresponding shifted coordinate. -/
theorem directed_coordinate_ge_poisson {n : ℕ} [NeZero n] (direction : JumpDirection) (rate : ℝ≥0)
    {t : ℝ} (ht : 0 ≤ t) (q : Field n) (hq : ∀ j, 0 ≤ q j) (j : Fin n) (k : ℕ) :
    Real.exp (-((rate : ℝ) * t)) * ((((rate : ℝ) * t) ^ k) / k.factorial) * q j ≤
      evolve (directedRates direction rate) t q (j + k • directedStep direction) := by
  let x := (rate : ℝ) * t
  let step : Fin n := directedStep direction
  let z := j + k • step
  let incoming := x • jumpMap step
  let evaluation := (ContinuousLinearMap.proj z).comp (ContinuousLinearMap.apply ℝ (Field n) q)
  have hx : 0 ≤ x := mul_nonneg rate.property ht
  have term (l : ℕ) : evaluation ((l.factorial : ℝ)⁻¹ • incoming ^ l) =
      (x ^ l / l.factorial) * q (z - l • step) := by
    rw [show incoming = x • jumpMap step by rfl, smul_pow]
    change (l.factorial : ℝ)⁻¹ * (x ^ l * (jumpMap step ^ l) q z) = _
    rw [jump_pow_apply]
    ring
  have summable := NormedSpace.expSeries_summable' (𝕂 := ℝ) incoming
  rw [directed_evolve_exp]
  change Real.exp (-x) * (x ^ k / k.factorial) * q j ≤
    Real.exp (-x) * evaluation (NormedSpace.exp incoming)
  rw [mul_assoc, NormedSpace.exp_eq_tsum ℝ, evaluation.map_tsum summable]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hk : z - k • step = j := add_sub_cancel_right _ _
  rw [← hk, ← term]
  exact (evaluation.summable summable).le_tsum k fun l _ => by
    rw [term]
    exact mul_nonneg (by positivity) (hq _)

private theorem some_step_outside {n : ℕ} [NeZero n] (hn : 3 ≤ n) (direction : JumpDirection)
    (i j : Fin n) : ∃ k : ℕ, k ≤ 2 ∧ j + k • directedStep direction ≠ i ∧
      j + k • directedStep direction ≠ i + 1 := by
  have hOne : (1 : Fin n) ≠ 0 := by
    intro h
    have hval := congrArg Fin.val h
    change 1 % n = 0 at hval
    rw [Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have hTwo : (2 : Fin n) ≠ 0 := by
    intro h
    have hval := congrArg Fin.val h
    change 2 % n = 0 at hval
    rw [Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have hAdd : (1 : Fin n) + 1 = 2 := by
    apply Fin.ext
    change (1 % n + 1 % n) % n = 2 % n
    rw [Nat.mod_eq_of_lt (show 1 < n by omega)]
  let d : Fin n := directedStep direction
  have hd : d ≠ 0 := by
    cases direction <;> simp [d, directedStep, hOne]
  have hdd : d + d ≠ 0 := by
    cases direction
    · change -(1 : Fin n) + -1 ≠ 0
      rw [← neg_add, hAdd]
      exact neg_ne_zero.mpr hTwo
    · change (1 : Fin n) + 1 ≠ 0
      rwa [hAdd]
  have h01 : j ≠ j + d := by
    intro h
    have := add_left_cancel (show j + 0 = j + d by simpa using h)
    exact hd this.symm
  have h02 : j ≠ j + (d + d) := by
    intro h
    have := add_left_cancel (show j + 0 = j + (d + d) by simpa using h)
    exact hdd this.symm
  have h12 : j + d ≠ j + (d + d) := by
    intro h
    have he := add_left_cancel h
    have := add_left_cancel (show d + 0 = d + d by simpa using he)
    exact hd this.symm
  change ∃ k : ℕ, k ≤ 2 ∧ j + k • d ≠ i ∧ j + k • d ≠ i + 1
  by_contra h
  have endpoint (k : ℕ) (hk : k ≤ 2) : j + k • d = i ∨ j + k • d = i + 1 := by
    by_cases hi : j + k • d = i
    · exact Or.inl hi
    · apply Or.inr
      by_contra hj
      exact h ⟨k, hk, hi, hj⟩
  have h0 := endpoint 0 (by decide)
  have h1 := endpoint 1 (by decide)
  have h2 := endpoint 2 (by decide)
  simp only [zero_nsmul, add_zero, one_nsmul, two_nsmul] at h0 h1 h2
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    first
    | exact h01 (h0.trans h1.symm)
    | exact h02 (h0.trans h2.symm)
    | exact h12 (h1.trans h2.symm)

private theorem some_adjacent_half {n : ℕ} (j : Fin n) (u : ℝ) :
    ∃ l : Fin n, 1 / 2 ≤ adjacent j u l := by
  by_cases h : u ≤ 1 / 2
  · use j
    simp only [adjacent, Pi.add_apply, Pi.single_apply]
    split_ifs <;> linarith
  · use finRotate n j
    simp only [adjacent, Pi.add_apply, Pi.single_apply]
    split_ifs <;> linarith

private theorem poisson_first_three {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : k ≤ 2) :
    x ^ 2 / (2 * (1 + x) ^ 2) ≤ x ^ k / k.factorial := by
  have hd : 0 < 2 * (1 + x) ^ 2 := by positivity
  have hc : 1 ≤ (1 + x) ^ 2 := by nlinarith
  have hs : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hs with rfl | rfl | rfl
  · norm_num
    exact (div_le_iff₀ hd).mpr (by nlinarith)
  · norm_num
    apply (div_le_iff₀ hd).mpr
    have h := mul_le_mul_of_nonneg_left
      (show x ≤ 2 * (1 + x) ^ 2 by nlinarith) hx
    nlinarith only [h]
  · norm_num [Nat.factorial]
    exact div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num) (by linarith)

/-- A directed age increment incurs a quadratic support deficit on every
edge, because one of the first three shifted vertices lies outside that edge. -/
theorem directed_support_deficit {n : ℕ} [NeZero n] (hn : 3 ≤ n) (direction : JumpDirection)
    (rate : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) (i j : Fin n) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    let x := (rate : ℝ) * t
    (1 - Real.cos (angle n)) * (Real.exp (-x) * (x ^ 2 / (2 * (1 + x) ^ 2)) * (1 / 2)) ≤
      height n - support i (multiplier n (directedRates direction rate) t * chord j u) := by
  let x := (rate : ℝ) * t
  let p := evolve (directedRates direction rate) t (adjacent j u)
  let δ := 1 - Real.cos (angle n)
  let w := x ^ 2 / (2 * (1 + x) ^ 2)
  have hx : 0 ≤ x := mul_nonneg rate.property ht
  have hδ : 0 ≤ δ := sub_nonneg.mpr (Real.cos_le_one _)
  have hq := adjacent_nonnegative j hu.1 hu.2
  have hp : ∀ j, 0 ≤ p j := evolve_nonnegative _ ht _ hq
  have hsum : ∑ j, p j = 1 :=
    (flow_mass n (directedRates direction rate) ⟨t, ht⟩ (adjacent j u)).trans (adjacent_mass j u)
  obtain ⟨l, hl⟩ := some_adjacent_half j u
  obtain ⟨k, hk, hleft, hright⟩ := some_step_outside hn direction i l
  let z := l + k • directedStep direction
  have hweight : w ≤ x ^ k / k.factorial := poisson_first_three hx hk
  have hz : Real.exp (-x) * w * (1 / 2) ≤ p z := by
    calc
      _ ≤ Real.exp (-x) * (x ^ k / k.factorial) * adjacent j u l := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hweight (Real.exp_pos _).le)
          hl (by norm_num) (by positivity)
      _ ≤ _ := directed_coordinate_ge_poisson direction rate ht _ hq l k
  have hdeficit : height n - support i (coefficient (first n) p) =
      ∑ a, p a * (height n - support i (first n a)) := by
    simp only [support_coefficient, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  have hobs : coefficient (first n) p = multiplier n (directedRates direction rate) t * chord j u := by
    dsimp only [p]
    rw [coefficient_evolve, coefficient_adjacent_field, multiplier]
  change δ * (Real.exp (-x) * w * (1 / 2)) ≤ _
  rw [← hobs, hdeficit]
  calc
    _ ≤ p z * δ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hz hδ
    _ ≤ p z * (height n - support i (first n z)) :=
      mul_le_mul_of_nonneg_left (support_deficit_of_outside hleft hright) (hp z)
    _ ≤ ∑ a, p a * (height n - support i (first n a)) :=
      Finset.single_le_sum (fun a _ => mul_nonneg (hp a)
        (sub_nonneg.mpr (support_vertex_le hn i a))) (Finset.mem_univ z)

/-- Uniform coefficient in the squared age estimate on the interval with
upper endpoint T. The supporting normal appears separately on the right. -/
def directedAgeFactor (n : ℕ) (direction : JumpDirection) (rate : ℝ≥0) (stock T : ℝ) : ℝ :=
  (stock * (1 - Real.cos (angle n))) *
    Real.exp (-((decay n (directedRates direction rate) + rate) * T)) *
    ((rate : ℝ) ^ 2 / (4 * (1 + (rate : ℝ) * T) ^ 2))

theorem directedAgeFactor_pos {n : ℕ} (hn : 3 ≤ n) (direction : JumpDirection) {rate : ℝ≥0}
    (hr : 0 < rate) {stock T : ℝ} (hs : 0 < stock) (hT : 0 ≤ T) :
    0 < directedAgeFactor n direction rate stock T := by
  have hδ := sub_pos.mpr (cos_angle_lt_one hn)
  have hr' : (0 : ℝ) < rate := by exact_mod_cast hr
  unfold directedAgeFactor
  positivity

private theorem directed_age_stability_ordered {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (direction : JumpDirection) (rate : ℝ≥0) {stock a b T u v : ℝ}
    (hs : 0 ≤ stock) (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (i j : Fin n) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    directedAgeFactor n direction rate stock T * (b - a) ^ 2 ≤
      (2 * inradius n) *
        ‖observation (directedRates direction rate) stock a i u -
          observation (directedRates direction rate) stock b j v‖ := by
  let c := directedRates direction rate
  let κ := decay n c
  let δ := 1 - Real.cos (angle n)
  let x := (rate : ℝ) * (b - a)
  let X := (rate : ℝ) * T
  have hδ : 0 ≤ δ := sub_nonneg.mpr (Real.cos_le_one _)
  have hκ : 0 ≤ κ := mul_nonneg (by positivity) hδ
  have hx : 0 ≤ x := mul_nonneg rate.property (sub_nonneg.mpr hab)
  have hxX : x ≤ X := mul_le_mul_of_nonneg_left (by linarith only [ha, hbT]) rate.property
  have hexp : Real.exp (-((κ + rate) * T)) ≤ Real.exp (-(κ * a)) * Real.exp (-x) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hκT : κ * a ≤ κ * T := mul_le_mul_of_nonneg_left (hab.trans hbT) hκ
    change -((κ + rate) * T) ≤ -(κ * a) - x
    linarith only [hκT, hxX]
  have hfrac : x ^ 2 / (4 * (1 + X) ^ 2) ≤ x ^ 2 / (4 * (1 + x) ^ 2) := by
    apply div_le_div_of_nonneg_left (sq_nonneg x) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by norm_num)
  have hedge := directed_support_deficit hn direction rate (sub_nonneg.mpr hab) i j hv
  let z := chord i u - multiplier n c (b - a) * chord j v
  have hsupport : δ * (Real.exp (-x) * (x ^ 2 / (2 * (1 + x) ^ 2)) * (1 / 2)) ≤
      (2 * inradius n) * ‖z‖ := by
    calc
      _ ≤ support i z := by
        dsimp only [z]
        rw [map_sub, support_chord hn]
        exact hedge
      _ ≤ |support i z| := le_abs_self _
      _ ≤ _ := support_abs_le hn i _
  have hweight (y : ℝ) (hy : 0 ≤ y) :
      x ^ 2 / (4 * (1 + y) ^ 2) = (x ^ 2 / (2 * (1 + y) ^ 2)) * (1 / 2) := by
    have hy' : 1 + y ≠ 0 := ne_of_gt (by positivity)
    field_simp
    ring
  calc
    _ = (stock * δ) * Real.exp (-((κ + rate) * T)) * (x ^ 2 / (4 * (1 + X) ^ 2)) := by
      dsimp only [directedAgeFactor, κ, c, δ, X, x]
      ring
    _ ≤ (stock * δ) * (Real.exp (-(κ * a)) * Real.exp (-x)) * (x ^ 2 / (4 * (1 + x) ^ 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hexp (mul_nonneg hs hδ)) hfrac
        (by positivity) (by positivity)
    _ = (stock * Real.exp (-(κ * a))) *
        (δ * (Real.exp (-x) * (x ^ 2 / (2 * (1 + x) ^ 2)) * (1 / 2))) := by
      rw [hweight x hx]
      ring
    _ ≤ (stock * Real.exp (-(κ * a))) * ((2 * inradius n) * ‖z‖) :=
      mul_le_mul_of_nonneg_left hsupport (mul_nonneg hs (Real.exp_pos _).le)
    _ = _ := by
      rw [observation_gap_norm hn c hs]
      change _ = (2 * inradius n) * ((stock * Real.exp (-(κ * a))) * ‖z‖)
      ring

/-- On any bounded age interval, the first harmonic from one directed rate
controls the squared age error for releases on arbitrary edges. -/
theorem directed_age_stability {n : ℕ} [NeZero n] (hn : 3 ≤ n) (direction : JumpDirection)
    (rate : ℝ≥0) {stock a b T u v : ℝ} (hs : 0 ≤ stock)
    (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T)
    (i j : Fin n) (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    directedAgeFactor n direction rate stock T * (a - b) ^ 2 ≤
      (2 * inradius n) *
        ‖observation (directedRates direction rate) stock a i u -
          observation (directedRates direction rate) stock b j v‖ := by
  rcases le_total a b with hab | hba
  · rw [show (a - b) ^ 2 = (b - a) ^ 2 by ring]
    exact directed_age_stability_ordered hn direction rate hs ha.1 hab hb.2 i j hv
  · rw [norm_sub_rev]
    exact directed_age_stability_ordered hn direction rate hs hb.1 hba ha.2 j i hu

/-- A positive directed rate and known stock give a uniform square-root
modulus for age on a bounded interval. -/
theorem directed_age_holder {n : ℕ} [NeZero n] (hn : 3 ≤ n) (direction : JumpDirection)
    {rate : ℝ≥0} (hr : 0 < rate) {stock a b T u v : ℝ} (hs : 0 < stock)
    (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T)
    (i j : Fin n) (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    |a - b| ≤ Real.sqrt ((2 * inradius n) *
      ‖observation (directedRates direction rate) stock a i u -
        observation (directedRates direction rate) stock b j v‖ /
      directedAgeFactor n direction rate stock T) := by
  have hf := directedAgeFactor_pos hn direction hr hs (ha.1.trans ha.2)
  rw [← Real.sqrt_sq_eq_abs (a - b)]
  apply Real.sqrt_le_sqrt
  apply (le_div_iff₀ hf).mpr
  rw [mul_comm ((a - b) ^ 2)]
  exact directed_age_stability hn direction rate hs.le ha hb i j hu hv

/-- A known positive stock and one positive directed rate identify age and
half-open cyclic location from the exact first harmonic. -/
theorem directed_observation_injective {n : ℕ} [NeZero n] (hn : 3 ≤ n) (direction : JumpDirection)
    {rate : ℝ≥0} (hr : 0 < rate) {stock a b u v : ℝ} (hs : 0 < stock)
    (ha : 0 ≤ a) (hb : 0 ≤ b) {i j : Fin n}
    (hu : u ∈ Set.Ico (0 : ℝ) 1) (hv : v ∈ Set.Ico (0 : ℝ) 1)
    (heq : observation (directedRates direction rate) stock a i u =
      observation (directedRates direction rate) stock b j v) :
    a = b ∧ i = j ∧ u = v := by
  have h := directed_age_stability hn direction rate hs.le
    ⟨ha, le_max_left a b⟩ ⟨hb, le_max_right a b⟩ i j ⟨hu.1, hu.2.le⟩ ⟨hv.1, hv.2.le⟩
  rw [heq, sub_self, norm_zero, mul_zero] at h
  have hab : a = b := by
    by_contra hne
    have hf := directedAgeFactor_pos hn direction hr hs (ha.trans (le_max_left a b))
    exact (not_lt_of_ge h) (mul_pos hf (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
  subst b
  rw [observation_eq, observation_eq] at heq
  have hs' : (stock : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hm := multiplier_ne_zero (n := n) (directedRates direction rate) a
  exact ⟨rfl, chord_injective hn hu hv (mul_left_cancel₀ (mul_ne_zero hs' hm) heq)⟩

end

end Navier.ReleaseInverse

/-- info: 'Navier.ReleaseInverse.rightOnly_release_residual_derivative_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ReleaseInverse.rightOnly_release_residual_derivative_four

/-- info: 'Navier.ReleaseInverse.rightOnly_no_uniform_age_lipschitz_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ReleaseInverse.rightOnly_no_uniform_age_lipschitz_four

/-- info: 'Navier.ReleaseInverse.directed_coordinate_ge_poisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ReleaseInverse.directed_coordinate_ge_poisson

/-- info: 'Navier.ReleaseInverse.directed_age_holder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ReleaseInverse.directed_age_holder

/-- info: 'Navier.ReleaseInverse.directed_observation_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ReleaseInverse.directed_observation_injective
