import Max.BackwardEuler.PeriodicStepMetricContact
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A determinant-one family can be power bounded at each frequency and unbounded across a band. -/

namespace Max.PeriodicStepMetric

set_option autoImplicit false

open Matrix

variable {K : Type*} [Field K]

/-- The auxiliary family has a fourth-order trace gap and a first-order upper entry. -/
def auxiliary (r : K) : Matrix (Fin 2) (Fin 2) K :=
  !![1 - r ^ 4, r; -(r ^ 3 * (2 - r ^ 4)), 1 - r ^ 4]

theorem auxiliary_det (r : K) : (auxiliary r).det = 1 := by
  simp [auxiliary, Matrix.det_fin_two]
  ring

theorem auxiliary_zero : auxiliary (0 : K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [auxiliary]

private def auxiliaryEnergy (r : K) (x : Fin 2 → K) : K :=
  (r ^ 2 * (2 - r ^ 4)) * x 0 ^ 2 + x 1 ^ 2

private theorem auxiliary_action₀ (r : K) (x : Fin 2 → K) :
    (auxiliary r *ᵥ x) 0 = (1 - r ^ 4) * x 0 + r * x 1 := by
  simp [auxiliary, mulVec, dotProduct, Fin.sum_univ_two]

private theorem auxiliary_action₁ (r : K) (x : Fin 2 → K) :
    (auxiliary r *ᵥ x) 1 = -(r ^ 3 * (2 - r ^ 4)) * x 0 + (1 - r ^ 4) * x 1 := by
  simp [auxiliary, mulVec, dotProduct, Fin.sum_univ_two]

private theorem auxiliary_energy_preserved (r : K) (n : ℕ) (x : Fin 2 → K) :
    auxiliaryEnergy r (auxiliary r ^ n *ᵥ x) = auxiliaryEnergy r x := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', ← mulVec_mulVec, ← ih]
      simp only [auxiliaryEnergy, auxiliary_action₀, auxiliary_action₁]
      ring

/-- Removing the common factor leaves a form with vanishing determinant at zero. -/
theorem auxiliary_deflation (r : K) :
    let Q : Matrix (Fin 2) (Fin 2) K := !![r ^ 2 * (2 - r ^ 4), 0; 0, 1]
    r • Q = centeredForm (auxiliary r) ∧ Q.det = r ^ 2 * (2 - r ^ 4) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [centeredForm, auxiliary]
    ring
  · simp [Matrix.det_fin_two_of]

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem auxiliary_elliptic {r : K} (positive : 0 < r) (atMostOne : r ≤ 1) :
    |(auxiliary r).trace| < 2 := by
  have powerLe : r ^ 4 ≤ 1 := pow_le_one₀ positive.le atMostOne
  have powerPos : 0 < r ^ 4 := pow_pos positive _
  simp only [auxiliary, Matrix.trace_fin_two_of]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem auxiliary_pointwise_power_bounded {r : K} (nonnegative : 0 ≤ r) (atMostOne : r ≤ 1) :
    ∃ gain : K, 0 < gain ∧ ∀ n x, squaredSize (auxiliary r ^ n *ᵥ x) ≤ gain * squaredSize x := by
  by_cases zero : r = 0
  · refine ⟨1, zero_lt_one, fun n x => ?_⟩
    simp [zero, auxiliary_zero]
  · let m := r ^ 2 * (2 - r ^ 4)
    have powerLe : r ^ 4 ≤ 1 := pow_le_one₀ nonnegative atMostOne
    have mPos : 0 < m :=
      mul_pos (pow_pos (lt_of_le_of_ne nonnegative (Ne.symm zero)) _) (by linarith)
    have lo : 0 < min 1 m := lt_min zero_lt_one mPos
    have hi : 0 < max 1 m := zero_lt_one.trans_le (le_max_left _ _)
    have lower (x : Fin 2 → K) : min 1 m * squaredSize x ≤ auxiliaryEnergy r x := by
      unfold squaredSize auxiliaryEnergy
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left 1 m) (sq_nonneg (x 1)))
    have upper (x : Fin 2 → K) : auxiliaryEnergy r x ≤ max 1 m * squaredSize x := by
      unfold squaredSize auxiliaryEnergy
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 m) (sq_nonneg (x 1)))
    refine ⟨max 1 m / min 1 m, div_pos hi lo, fun n x => ?_⟩
    have bound := (lower (auxiliary r ^ n *ᵥ x)).trans
      ((auxiliary_energy_preserved r n x).le.trans (upper x))
    calc
      squaredSize (auxiliary r ^ n *ᵥ x) ≤ max 1 m * squaredSize x / min 1 m :=
        (le_div_iff₀ lo).2 (by simpa only [mul_comm] using bound)
      _ = max 1 m / min 1 m * squaredSize x := by ring

/-- While the magnetic coordinate stays near one, each step adds at least half a drift. -/
private theorem transient_bounds {r : K} (nonnegative : 0 ≤ r) (atMostOne : r ≤ 1)
    (n : ℕ) (small : r ^ 4 * (n : K) ^ 2 ≤ 1 / 2) :
    let state := auxiliary r ^ n *ᵥ ![0, 1]
    (n : K) * r / 2 ≤ state 0 ∧ state 0 ≤ (n : K) * r ∧
      1 - r ^ 4 * (n : K) ^ 2 ≤ state 1 ∧ state 1 ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at small
    have nNonnegative : 0 ≤ (n : K) := by positivity
    have dNonnegative : 0 ≤ r ^ 4 := by positivity
    have dLe : r ^ 4 ≤ 1 := pow_le_one₀ nonnegative atMostOne
    have bNonnegative : 0 ≤ r ^ 3 * (2 - r ^ 4) :=
      mul_nonneg (pow_nonneg nonnegative _) (by linarith)
    have previousSmall : r ^ 4 * (n : K) ^ 2 ≤ 1 / 2 := by
      refine (mul_le_mul_of_nonneg_left ?_ dNonnegative).trans small
      nlinarith only [nNonnegative]
    obtain ⟨xLower, xUpper, yLower, yUpper⟩ := ih previousSmall
    let x := (auxiliary r ^ n *ᵥ ![0, 1]) 0
    let y := (auxiliary r ^ n *ᵥ ![0, 1]) 1
    change (n : K) * r / 2 ≤ x at xLower
    change x ≤ (n : K) * r at xUpper
    change 1 - r ^ 4 * (n : K) ^ 2 ≤ y at yLower
    change y ≤ 1 at yUpper
    have xNonnegative : 0 ≤ x := (by positivity : 0 ≤ (n : K) * r / 2).trans xLower
    have yNonnegative : 0 ≤ y := by linarith only [yLower, previousSmall]
    have driftMargin : 1 / 2 ≤ 1 - r ^ 4 * ((n : K) ^ 2 + n) := by
      have := mul_le_mul_of_nonneg_left
        (show (n : K) ^ 2 + n ≤ ((n : K) + 1) ^ 2 by nlinarith only [nNonnegative]) dNonnegative
      linarith only [this, small]
    have driftLower := mul_le_mul_of_nonneg_left driftMargin nonnegative
    have electricLoss := mul_le_mul_of_nonneg_left xUpper dNonnegative
    have magneticDrift := mul_le_mul_of_nonneg_left yLower nonnegative
    have magneticLoss : r ^ 3 * (2 - r ^ 4) * x ≤ 2 * r ^ 4 * (n : K) := calc
      _ ≤ r ^ 3 * (2 - r ^ 4) * ((n : K) * r) :=
        mul_le_mul_of_nonneg_left xUpper bNonnegative
      _ = (2 - r ^ 4) * (r ^ 4 * (n : K)) := by ring
      _ ≤ 2 * (r ^ 4 * (n : K)) :=
        mul_le_mul_of_nonneg_right (by linarith only [dNonnegative])
          (mul_nonneg dNonnegative nNonnegative)
      _ = _ := by ring
    dsimp
    rw [pow_succ', ← mulVec_mulVec, Nat.cast_succ, auxiliary_action₀, auxiliary_action₁]
    change _ ≤ (1 - r ^ 4) * x + r * y ∧ (1 - r ^ 4) * x + r * y ≤ _ ∧
      _ ≤ -(r ^ 3 * (2 - r ^ 4)) * x + (1 - r ^ 4) * y ∧
      -(r ^ 3 * (2 - r ^ 4)) * x + (1 - r ^ 4) * y ≤ 1
    exact ⟨by linarith only [xLower, driftLower, electricLoss, magneticDrift],
      by linarith only [xUpper, mul_le_mul_of_nonneg_left yUpper nonnegative,
        mul_nonneg dNonnegative xNonnegative],
      by linarith only [yLower, mul_le_mul_of_nonneg_left yUpper dNonnegative, magneticLoss],
      by linarith only [yUpper, mul_nonneg dNonnegative yNonnegative, mul_nonneg bNonnegative xNonnegative]⟩

/-- At the rational parameter `1/(2m)`, `m²` steps send the unit magnetic state to at least `m/4`. -/
theorem auxiliary_transient_at_inverse_nat (m : ℕ) (positive : 0 < m) :
    (m : K) / 4 ≤ (auxiliary (1 / (2 * (m : K))) ^ (m * m) *ᵥ ![0, 1]) 0 := by
  have mPos : 0 < (m : K) := by exact_mod_cast positive
  have mOne : 1 ≤ (m : K) := by exact_mod_cast positive
  let r := 1 / (2 * (m : K))
  have rNonnegative : 0 ≤ r := by dsimp [r]; positivity
  have rLe : r ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith only [mOne])
  have small : r ^ 4 * ((m * m : ℕ) : K) ^ 2 = 1 / 16 := by
    simp only [r, Nat.cast_mul]
    field_simp
    ring
  have drift : ((m * m : ℕ) : K) * r / 2 = (m : K) / 4 := by
    simp only [r, Nat.cast_mul]
    field_simp
    ring
  have bound := (transient_bounds rNonnegative rLe (m * m) (small.le.trans (by norm_num))).1
  rwa [drift] at bound

/-- One unit state witnesses arbitrarily large finite products on the closed band. -/
theorem auxiliary_band_unbounded [Archimedean K] (bound : K) :
    ∃ r : K, 0 < r ∧ r ≤ 1 ∧ ∃ n : ℕ, bound < (auxiliary r ^ n *ᵥ ![0, 1]) 0 := by
  obtain ⟨m, big⟩ := exists_nat_gt (max (4 * bound) 0)
  have mPos : 0 < (m : K) := (le_max_right _ _).trans_lt big
  have mPosNat : 0 < m := by exact_mod_cast mPos
  have mOne : 1 ≤ (m : K) := by exact_mod_cast mPosNat
  have boundLt : bound < (m : K) / 4 := by
    linarith only [(le_max_left (4 * bound) (0 : K)).trans_lt big]
  refine ⟨1 / (2 * (m : K)), by positivity, ?_, m * m,
    boundLt.trans_le (auxiliary_transient_at_inverse_nat m mPosNat)⟩
  exact (div_le_iff₀ (by positivity)).2 (by linarith only [mOne])

end Max.PeriodicStepMetric

/-- info: 'Max.PeriodicStepMetric.auxiliary_band_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PeriodicStepMetric.auxiliary_band_unbounded

namespace Max.PeriodicStepMetric

open Matrix
open LeapfrogNeutralContact (step step_matrix word word_det)

private def tripleFactor (s : ℝ) : ℝ := s * ((2 - s ^ 2) ^ 2 - 1)

noncomputable def unitMetric (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 - s ^ 2 / 4, 0; 0, 1]

private theorem triple_word (s : ℝ) :
    word [1, 1, 1] s = ((2 - s ^ 2) ^ 2 - 1) • step 1 s -
      (2 - s ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [word, step_matrix] <;> ring

private theorem triple_deflation (s : ℝ) : tripleFactor s • unitMetric s = centeredForm (word [1, 1, 1] s) := by
  rw [triple_word, step_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tripleFactor, unitMetric, centeredForm] <;> ring

private theorem triple_coverage (s : ℝ) (hs : s ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)) :
    0 < 1 - ((word [1, 1, 1] s).trace / 2) ^ 2 ∨
      ∃ a : ℝ, word [1, 1, 1] s = a • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧ tripleFactor s = 0 := by
  have s_pos : 0 < s := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hs.1
  by_cases root : tripleFactor s = 0
  · have zero : (2 - s ^ 2) ^ 2 - 1 = 0 := (mul_eq_zero.mp root).resolve_left s_pos.ne'
    refine Or.inr ⟨-(2 - s ^ 2), ?_, root⟩
    rw [triple_word, zero, zero_smul, zero_sub, neg_smul]
  · have determinant : (unitMetric s).det = 1 - s ^ 2 / 4 := by
      simp [unitMetric, Matrix.det_fin_two_of]
    have pos : 0 < 1 - s ^ 2 / 4 := by
      have bound := (sq_le_sq₀ s_pos.le (by norm_num)).2 hs.2
      linarith only [bound]
    have gap := congrArg Matrix.det (triple_deflation s)
    rw [Matrix.det_smul, Fintype.card_fin, determinant, centeredForm_det, word_det] at gap
    exact Or.inl (gap ▸ mul_pos (sq_pos_of_ne_zero root) pos)

/-- Three unit steps pass the closed-band theorems through the interior return `F(1) = -I`. -/
theorem three_unit_band :
    (∀ s ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
      (word [1, 1, 1] s)ᵀ * unitMetric s * word [1, 1, 1] s = unitMetric s ∧
        0 < (unitMetric s).det) ∧
    (∃ gain : ℝ, 1 ≤ gain ∧ ∀ s ∈ Set.Icc (1 / 2 : ℝ) (3 / 2), ∀ (n : ℕ) (x : Fin 2 → ℝ),
      squaredSize (word [1, 1, 1] s ^ n *ᵥ x) ≤ gain * squaredSize x) := by
  have dq : Differentiable ℝ tripleFactor := by unfold tripleFactor; fun_prop
  have dQ (i j : Fin 2) : Differentiable ℝ (fun s => unitMetric s i j) := by
    fin_cases i <;> fin_cases j <;> simp [unitMetric]
  refine ⟨word_deflatedForm_on_band (by simp) (by simp) triple_deflation dq dQ triple_coverage, ?_⟩
  refine word_uniform_power_bound (by simp) (by simp) isCompact_Icc fun s hs => ?_
  rcases triple_coverage s hs with elliptic | ⟨a, scalar, _⟩
  · exact Or.inl elliptic
  · exact Or.inr ⟨a, scalar⟩

end Max.PeriodicStepMetric

/-- info: 'Max.PeriodicStepMetric.three_unit_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PeriodicStepMetric.three_unit_band
