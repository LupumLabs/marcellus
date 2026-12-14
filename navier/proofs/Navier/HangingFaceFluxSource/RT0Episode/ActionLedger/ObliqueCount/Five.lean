import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount.Graph
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount.Masses
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount.Sign

/-! # Five pieces with identical numerator matrices (X4)

Progress `z = x₁ + x₂ ∈ [0, 2]`, `t = z - 1`, masses `2 + t = 1 + z` and `2 - t = 3 - z`, one
numerator `K² dz² + K dz dy + dy²` in both cells, `K = 1000`. The metric is `S(z)` times a constant
form, `S = 1/(1 + z) + 1/(3 - z) = 4/((1 + z)(3 - z))`. The thresholds are `L = √S/2` and
`H = √S (K/2 + 1)/√(K² + K + 1)`. For `p ≥ 0`, `p < L` exactly where
`QL = 1 - p² (1 + z)(3 - z) > 0`, and `H < p` exactly where
`QH = 1001001 p² (1 + z)(3 - z) - 1004004 > 0`. A level point of either threshold is a root of
the quadratic `QL` or `QH` in `z`, so each threshold meets a level at most twice: at most five
pieces. Certificates in the landed unit-interval language: `QL > 0` at `p₋ = 507/1000` on
`[0, 3/5]` and `[7/5, 2]`, `QH > 0` at `p₊ = 53/100` on `[2/5, 8/5]`; the rise is at most `4/5`
at `p₋` and at least `6/5` at `p₊`. Point values at `1/10, 1, 19/10` give stops `0, 1, 0` for
every momentum in `[p₋, p₊]`: horizontal, free, vertical, free, horizontal. This refutes "a metric
conformal to a constant matrix has at most three pieces".
-/

open MeasureTheory Set Filter Topology Polynomial

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount

open StopCalibration.Slope

noncomputable section

namespace Five

def A (z : ℝ) : ℝ := 1000 ^ 2 / (1 + z) + 1000 ^ 2 / (3 - z)

def B (z : ℝ) : ℝ := 1000 / 2 / (1 + z) + 1000 / 2 / (3 - z)

def C (z : ℝ) : ℝ := 1 / (1 + z) + 1 / (3 - z)

/-- `QL = 1 - p² (1 + z)(3 - z)`. -/
def QL (p z : ℝ) : ℝ := 1 - p ^ 2 * ((1 + z) * (3 - z))

/-- `QH = 1001001 p² (1 + z)(3 - z) - 1004004`. -/
def QH (p z : ℝ) : ℝ := p ^ 2 * 1001001 * ((1 + z) * (3 - z)) - 1004004

def α : Fin 2 → ℝ := ![1, 3]
def β : Fin 2 → ℝ := ![1, -1]
def a : Fin 2 → ℝ := ![1000 ^ 2, 1000 ^ 2]
def b : Fin 2 → ℝ := ![1000 / 2, 1000 / 2]
def c : Fin 2 → ℝ := ![1, 1]

/-- The metric is `S(z)` times the constant form `(K², K/2, 1)`. -/
theorem conformal (z : ℝ) :
    A z = 1000 ^ 2 * C z ∧ B z = 1000 / 2 * C z ∧ C z = 1 / (1 + z) + 1 / (3 - z) := by
  refine ⟨?_, ?_, rfl⟩ <;> simp only [A, B, C] <;> ring

theorem A_eq : A = cellSum α β a := by
  funext z
  simp only [A, cellSum, Fin.sum_univ_two, a, α, β, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem B_eq : B = cellSum α β b := by
  funext z
  simp only [B, cellSum, Fin.sum_univ_two, b, α, β, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem C_eq : C = cellSum α β c := by
  funext z
  simp only [C, cellSum, Fin.sum_univ_two, c, α, β, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem mass_pos (i : Fin 2) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) : 0 < α i + β i * z := by
  fin_cases i <;> simp [α, β] <;> linarith [hz.1, hz.2]

theorem cell_pd (i : Fin 2) : 0 < a i ∧ b i ^ 2 < a i * c i := by
  fin_cases i <;> norm_num [a, b, c]

theorem elliptic {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) : Elliptic (A z) (B z) (C z) := by
  obtain ⟨h₁, h₂⟩ := cellSum_elliptic (α := α) (β := β) (a := a) (b := b) (c := c) two_pos
    (fun i => mass_pos i hz) cell_pd
  rw [A_eq, B_eq, C_eq]
  exact ⟨h₁, h₂⟩

theorem coefficients : Coefficients A B C 0 2 := by
  have hm : ∀ i, ∀ z ∈ Icc (0 : ℝ) 2, α i + β i * z ≠ 0 := fun i z hz => (mass_pos i hz).ne'
  refine ⟨?_, ?_, ?_, fun z hz => elliptic hz⟩
  · rw [A_eq]
    exact cellSum_continuousOn a hm
  · rw [B_eq]
    exact cellSum_continuousOn b hm
  · rw [C_eq]
    exact cellSum_continuousOn c hm

/-- Cleared values: `A m₁m₂ = 4·10⁶`, `B m₁m₂ = 2000`, `C m₁m₂ = 4`. -/
theorem cleared_values {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) :
    A z * ((1 + z) * (3 - z)) = 4000000 ∧ B z * ((1 + z) * (3 - z)) = 2000 ∧
      C z * ((1 + z) * (3 - z)) = 4 := by
  have n₁ : 1 + z ≠ 0 := by linarith [hz.1]
  have n₂ : 3 - z ≠ 0 := by linarith [hz.2]
  refine ⟨?_, ?_, ?_⟩
  · unfold A
    rw [div_add_div _ _ n₁ n₂, div_mul_cancel₀ _ (mul_ne_zero n₁ n₂)]
    ring
  · unfold B
    rw [div_add_div _ _ n₁ n₂, div_mul_cancel₀ _ (mul_ne_zero n₁ n₂)]
    ring
  · unfold C
    rw [div_add_div _ _ n₁ n₂, div_mul_cancel₀ _ (mul_ne_zero n₁ n₂)]
    ring

theorem lower_key {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) (p : ℝ) :
    (B z ^ 2 - p ^ 2 * A z) * ((1 + z) * (3 - z)) ^ 2 = 4000000 * QL p z := by
  obtain ⟨eA, eB, -⟩ := cleared_values hz
  rw [show (B z ^ 2 - p ^ 2 * A z) * ((1 + z) * (3 - z)) ^ 2 =
    (B z * ((1 + z) * (3 - z))) ^ 2 - p ^ 2 * (A z * ((1 + z) * (3 - z))) *
      ((1 + z) * (3 - z)) by ring, eA, eB]
  unfold QL
  ring

theorem upper_key {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) (p : ℝ) :
    (p ^ 2 * (A z + 2 * B z + C z) - (B z + C z) ^ 2) * ((1 + z) * (3 - z)) ^ 2 =
      4 * QH p z := by
  obtain ⟨eA, eB, eC⟩ := cleared_values hz
  rw [show (p ^ 2 * (A z + 2 * B z + C z) - (B z + C z) ^ 2) * ((1 + z) * (3 - z)) ^ 2 =
    p ^ 2 * (A z * ((1 + z) * (3 - z)) + 2 * (B z * ((1 + z) * (3 - z))) +
      C z * ((1 + z) * (3 - z))) * ((1 + z) * (3 - z)) -
        (B z * ((1 + z) * (3 - z)) + C z * ((1 + z) * (3 - z))) ^ 2 by ring, eA, eB, eC]
  unfold QH
  ring

theorem sq_pos' {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) : 0 < ((1 + z) * (3 - z)) ^ 2 := by
  have : 0 < 1 + z := by linarith [hz.1]
  have : 0 < 3 - z := by linarith [hz.2]
  positivity

theorem B_nonneg {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) : 0 ≤ B z := by
  unfold B
  have : 0 < 1 + z := by linarith [hz.1]
  have : 0 < 3 - z := by linarith [hz.2]
  positivity

theorem C_nonneg {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) : 0 ≤ C z := by
  unfold C
  have : 0 < 1 + z := by linarith [hz.1]
  have : 0 < 3 - z := by linarith [hz.2]
  positivity

theorem lt_threshold_iff {z p : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) (hp : 0 ≤ p) :
    p < threshold (A z) (B z) ↔ 0 < QL p z := by
  rw [threshold_eq, lt_div_sqrt_iff (elliptic hz).pos (B_nonneg hz) hp]
  have k := lower_key hz p
  have s := sq_pos' hz
  constructor
  · intro h
    have : 0 < (B z ^ 2 - p ^ 2 * A z) * ((1 + z) * (3 - z)) ^ 2 := mul_pos (by linarith) s
    linarith
  · intro h
    have : 0 < (B z ^ 2 - p ^ 2 * A z) * ((1 + z) * (3 - z)) ^ 2 := by linarith
    linarith [(mul_pos_iff_of_pos_right s).1 this]

theorem upper_lt_iff {z p : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) (hp : 0 ≤ p) :
    upper (A z) (B z) (C z) < p ↔ 0 < QH p z := by
  have q := (elliptic hz).quad_pos 1
  simp only [quad] at q
  rw [upper_eq, div_sqrt_lt_iff (by linarith) (by linarith [B_nonneg hz, C_nonneg hz]) hp]
  have k := upper_key hz p
  have s := sq_pos' hz
  constructor
  · intro h
    have : 0 < (p ^ 2 * (A z + 2 * B z + C z) - (B z + C z) ^ 2) * ((1 + z) * (3 - z)) ^ 2 :=
      mul_pos (by linarith) s
    linarith
  · intro h
    have : 0 < (p ^ 2 * (A z + 2 * B z + C z) - (B z + C z) ^ 2) * ((1 + z) * (3 - z)) ^ 2 := by
      linarith
    linarith [(mul_pos_iff_of_pos_right s).1 this]

/-! ## Each threshold meets a level at most twice -/

/-- `QL` as a polynomial in `z`. -/
def QLpoly (p : ℝ) : ℝ[X] := Polynomial.C (1 - 3 * p ^ 2) - Polynomial.C (2 * p ^ 2) * X +
  Polynomial.C (p ^ 2) * X ^ 2

/-- `QH` as a polynomial in `z`. -/
def QHpoly (p : ℝ) : ℝ[X] := Polynomial.C (3 * 1001001 * p ^ 2 - 1004004) +
  Polynomial.C (2 * 1001001 * p ^ 2) * X - Polynomial.C (1001001 * p ^ 2) * X ^ 2

theorem eval_QLpoly (p z : ℝ) : (QLpoly p).eval z = QL p z := by
  simp only [QLpoly, QL, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow]
  ring

theorem eval_QHpoly (p z : ℝ) : (QHpoly p).eval z = QH p z := by
  simp only [QHpoly, QH, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow]
  ring

theorem levels (p : ℝ) :
    ((∀ z ∈ Ioo (0 : ℝ) 2, threshold (A z) (B z) = p) ∨
        {z ∈ Ioo (0 : ℝ) 2 | threshold (A z) (B z) = p}.encard ≤ 2) ∧
      ((∀ z ∈ Ioo (0 : ℝ) 2, upper (A z) (B z) (C z) = p) ∨
        {z ∈ Ioo (0 : ℝ) 2 | upper (A z) (B z) (C z) = p}.encard ≤ 2) := by
  have h := coefficients
  have cL := threshold_continuousOn h.ca h.cb fun z hz => (h.elliptic z hz).pos
  have cH := upper_continuousOn h.ca h.cb h.cc h.elliptic
  constructor
  · refine level_alternative (Q := QLpoly p) cL (by unfold QLpoly; compute_degree)
      (fun z hz e => ?_) fun h0 => ?_
    · rw [eval_QLpoly]
      have sq : B z ^ 2 = p ^ 2 * A z := by
        have := Real.sq_sqrt (h.elliptic z hz).pos.le
        rw [← e, threshold_eq, div_pow, this, div_mul_cancel₀ _ (h.elliptic z hz).pos.ne']
      have k := lower_key hz p
      rw [sq, sub_self, zero_mul] at k
      linarith
    · have e₀ := congrArg (eval 0) h0
      have e₁ := congrArg (eval 1) h0
      rw [eval_QLpoly, eval_zero] at e₀ e₁
      unfold QL at e₀ e₁
      exact absurd (by nlinarith : (1 : ℝ) = 0) one_ne_zero
  · refine level_alternative (Q := QHpoly p) cH (by unfold QHpoly; compute_degree)
      (fun z hz e => ?_) fun h0 => ?_
    · rw [eval_QHpoly]
      have q := (h.elliptic z hz).quad_pos 1
      simp only [quad] at q
      have sq : (B z + C z) ^ 2 = p ^ 2 * (A z + 2 * B z + C z) := by
        have := Real.sq_sqrt (by linarith : 0 ≤ A z + 2 * B z + C z)
        rw [← e, upper_eq, div_pow, this, div_mul_cancel₀ _ (by linarith)]
      have k := upper_key hz p
      rw [sq, sub_self, zero_mul] at k
      linarith
    · have e₀ := congrArg (eval 0) h0
      have e₁ := congrArg (eval 1) h0
      rw [eval_QHpoly, eval_zero] at e₀ e₁
      unfold QH at e₀ e₁
      exact absurd (by nlinarith : (1 : ℝ) = 0) one_ne_zero

/-! ## Certificates and the rise -/

theorem cert_low₁ : ∀ z ∈ Icc (0 : ℝ) (3 / 5), 0 < QL (507 / 1000) z :=
  pos_of_cubicCertificate (c₀ := 228853 / 1000000) (c₁ := -771147 / 2500000)
    (c₂ := 2313441 / 25000000) (c₃ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun t => by
      simp only [QL]
      push_cast
      ring

theorem cert_low₂ : ∀ z ∈ Icc (7 / 5 : ℝ) 2, 0 < QL (507 / 1000) z :=
  pos_of_cubicCertificate (c₀ := 10103 / 781250) (c₁ := 771147 / 6250000)
    (c₂ := 2313441 / 25000000) (c₃ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun t => by
      simp only [QL]
      push_cast
      ring

theorem cert_high : ∀ z ∈ Icc (2 / 5 : ℝ) (8 / 5), 0 < QH (53 / 100) z :=
  pos_of_cubicCertificate (c₀ := 4873874619 / 250000) (c₁ := 25306306281 / 62500)
    (c₂ := -25306306281 / 62500) (c₃ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun t => by
      simp only [QH]
      push_cast
      ring

/-- The calibrated slope at momentum `p`. -/
def w (p z : ℝ) : ℝ := clampSlope (A z) (B z) (C z) p

theorem w_continuousOn (p : ℝ) : ContinuousOn (w p) (Icc 0 2) :=
  coefficients.slope_continuousOn p

theorem w_mem (p : ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) : w p z ∈ Icc (0 : ℝ) 1 :=
  coefficients.slope_mem p hz

theorem integrable_sub {p lo hi : ℝ} (h₀ : 0 ≤ lo) (h₁ : lo ≤ hi) (h₂ : hi ≤ 2) :
    IntervalIntegrable (w p) volume lo hi :=
  ((w_continuousOn p).mono (Icc_subset_Icc h₀ h₂)).intervalIntegrable_of_Icc h₁

theorem rise_low : ∫ z in (0 : ℝ)..2, w (507 / 1000) z ≤ 4 / 5 := by
  set p : ℝ := 507 / 1000
  have cont (lo hi : ℝ) (h₀ : 0 ≤ lo) (h₂ : hi ≤ 2) : ContinuousOn (w p) (Icc lo hi) :=
    (w_continuousOn p).mono (Icc_subset_Icc h₀ h₂)
  have i₁ := integrable_sub (p := p) le_rfl (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num)
  have i₂ := integrable_sub (p := p) (by norm_num) (by norm_num : (3 / 5 : ℝ) ≤ 7 / 5)
    (by norm_num)
  have i₃ := integrable_sub (p := p) (by norm_num) (by norm_num : (7 / 5 : ℝ) ≤ 2) le_rfl
  have g₁ := integral_le_of_le (M := 0) (by norm_num) (cont 0 (3 / 5) le_rfl (by norm_num))
    fun z hz => (clampSlope_of_le (elliptic ⟨hz.1, by linarith [hz.2]⟩)
      ((lt_threshold_iff ⟨hz.1, by linarith [hz.2]⟩ (by norm_num)).2 (cert_low₁ z hz)).le).le
  have g₂ := integral_le_of_le (M := 1) (by norm_num) (cont (3 / 5) (7 / 5) (by norm_num)
    (by norm_num)) fun z hz => (w_mem p ⟨by linarith [hz.1], by linarith [hz.2]⟩).2
  have g₃ := integral_le_of_le (M := 0) (by norm_num) (cont (7 / 5) 2 (by norm_num) le_rfl)
    fun z hz => (clampSlope_of_le (elliptic ⟨by linarith [hz.1], hz.2⟩)
      ((lt_threshold_iff ⟨by linarith [hz.1], hz.2⟩ (by norm_num)).2 (cert_low₂ z hz)).le).le
  rw [← intervalIntegral.integral_add_adjacent_intervals i₁ (i₂.trans i₃),
    ← intervalIntegral.integral_add_adjacent_intervals i₂ i₃]
  linarith

theorem rise_high : 6 / 5 ≤ ∫ z in (0 : ℝ)..2, w (53 / 100) z := by
  set p : ℝ := 53 / 100
  have cont (lo hi : ℝ) (h₀ : 0 ≤ lo) (h₂ : hi ≤ 2) : ContinuousOn (w p) (Icc lo hi) :=
    (w_continuousOn p).mono (Icc_subset_Icc h₀ h₂)
  have i₁ := integrable_sub (p := p) le_rfl (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num)
  have i₂ := integrable_sub (p := p) (by norm_num) (by norm_num : (2 / 5 : ℝ) ≤ 8 / 5)
    (by norm_num)
  have i₃ := integrable_sub (p := p) (by norm_num) (by norm_num : (8 / 5 : ℝ) ≤ 2) le_rfl
  have g₁ := le_integral_of_le (M := 0) (by norm_num) (cont 0 (2 / 5) le_rfl (by norm_num))
    fun z hz => (w_mem p ⟨hz.1, by linarith [hz.2]⟩).1
  have g₂ := le_integral_of_le (M := 1) (by norm_num) (cont (2 / 5) (8 / 5) (by norm_num)
    (by norm_num)) fun z hz =>
      (clampSlope_of_ge (elliptic ⟨by linarith [hz.1], by linarith [hz.2]⟩)
        ((upper_lt_iff ⟨by linarith [hz.1], by linarith [hz.2]⟩ (by norm_num)).2
          (cert_high z hz)).le).ge
  have g₃ := le_integral_of_le (M := 0) (by norm_num) (cont (8 / 5) 2 (by norm_num) le_rfl)
    fun z hz => (w_mem p ⟨by linarith [hz.1], hz.2⟩).1
  rw [← intervalIntegral.integral_add_adjacent_intervals i₁ (i₂.trans i₃),
    ← intervalIntegral.integral_add_adjacent_intervals i₂ i₃]
  linarith

theorem exists_unit_rise : ∃ p ∈ Ioo (507 / 1000 : ℝ) (53 / 100),
    ∫ z in (0 : ℝ)..2, w p z = 1 := by
  obtain ⟨p, hp, e⟩ := coefficients.exists_rise zero_le_two (by norm_num : (507 / 1000 : ℝ) ≤
    53 / 100) (rise_low.trans (by norm_num)) ((by norm_num : (1 : ℝ) ≤ 6 / 5).trans rise_high)
  refine ⟨p, ⟨lt_of_le_of_ne hp.1 fun h => ?_, lt_of_le_of_ne hp.2 fun h => ?_⟩, e⟩
  · have := rise_low
    rw [← h] at e
    simp only [w] at this
    linarith
  · have := rise_high
    rw [h] at e
    simp only [w] at this
    linarith

/-! ## Counting -/

/-- The stop points. -/
def x (k : ℕ) : ℝ := [1 / 10, 1, 19 / 10].getD k 0

theorem lower_count {p : ℝ} (hp : p ∈ Icc (507 / 1000 : ℝ) (53 / 100)) :
    (5 : ℕ∞) ≤ (pieces (fun z => Regime.ofSlope (w p z)) 0 2).encard := by
  have mem₁ : (1 / 10 : ℝ) ∈ Ioo 0 2 := ⟨by norm_num, by norm_num⟩
  have mem₂ : (1 : ℝ) ∈ Ioo 0 2 := ⟨by norm_num, by norm_num⟩
  have mem₃ : (19 / 10 : ℝ) ∈ Ioo 0 2 := ⟨by norm_num, by norm_num⟩
  have p₁ := (lt_threshold_iff (p := 53 / 100) (Ioo_subset_Icc_self mem₁) (by norm_num)).2
    (by norm_num [QL])
  have p₂ := (upper_lt_iff (p := 507 / 1000) (Ioo_subset_Icc_self mem₂) (by norm_num)).2
    (by norm_num [QH])
  have p₃ := (lt_threshold_iff (p := 53 / 100) (Ioo_subset_Icc_self mem₃) (by norm_num)).2
    (by norm_num [QL])
  have l₁ : ∀ᶠ z in 𝓝 (1 / 10), w p z = 0 :=
    coefficients.eventually_lower (p := p) mem₁ (by linarith [hp.2])
  have l₂ : ∀ᶠ z in 𝓝 1, w p z = 1 :=
    coefficients.eventually_upper (p := p) mem₂ (by linarith [hp.1])
  have l₃ : ∀ᶠ z in 𝓝 (19 / 10), w p z = 0 :=
    coefficients.eventually_lower (p := p) mem₃ (by linarith [hp.2])
  have s₁ : w p (1 / 10) = 0 := l₁.self_of_nhds
  have s₂ : w p 1 = 1 := l₂.self_of_nhds
  have s₃ : w p (19 / 10) = 0 := l₃.self_of_nhds
  have h := le_encard_pieces_stops (z₀ := 0) (z₁ := 2) (w := w p) 3 x (w_continuousOn p)
    (fun k hk => by
      have : k < 2 := by omega
      interval_cases k <;> norm_num [x])
    (fun k hk => by interval_cases k <;> simp only [x, List.getD_cons_zero,
      List.getD_cons_succ] <;> assumption)
    (fun k hk => by interval_cases k <;> simp only [x, List.getD_cons_zero,
      List.getD_cons_succ, s₁, s₂, s₃] <;> norm_num)
    (fun k hk => by
      interval_cases k <;> simp only [x, List.getD_cons_zero, List.getD_cons_succ]
      · exact l₁.mono fun z hz => by rw [hz, s₁]
      · exact l₂.mono fun z hz => by rw [hz, s₂]
      · exact l₃.mono fun z hz => by rw [hz, s₃])
    (fun k hk => by
      have : k < 2 := by omega
      interval_cases k <;> simp only [x, List.getD_cons_zero, List.getD_cons_succ, s₁, s₂,
        s₃] <;> norm_num)
  exact le_trans (by norm_num) h

theorem upper_count (p : ℝ) : (pieces (fun z => Regime.ofSlope (w p z)) 0 2).encard ≤ 5 := by
  have h := coefficients
  have cL := threshold_continuousOn h.ca h.cb fun z hz => (h.elliptic z hz).pos
  have cH := upper_continuousOn h.ca h.cb h.cc h.elliptic
  have nhds {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 2)) :
      ∀ x ∈ Ioo (0 : ℝ) 2, ContinuousAt f x := fun x hx => hf.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have count := encard_regime_le (p := p) (k := 2) (nhds cL) (nhds cH) (levels p).1 (levels p).2
  refine (le_of_eq (congrArg Set.encard (pieces_clampSlope (A := A) (B := B) (C := C)
    fun z hz => h.elliptic z (Ioo_subset_Icc_self hz)))).trans (count.trans ?_)
  norm_num

end Five

/-- X4: five pieces with identical numerators. Masses `1 + z` and `3 - z` (`2 ± t`, `t = z - 1`),
both cells with the form `K² dz² + K dz dy + dy²`, `K = 1000`, so the metric is a positive
function times one constant form. Some momentum in `(507/1000, 53/100)` has unit rise over
`[0, 2]`, and for every momentum in the closed bracket the calibrated slope has exactly five
pieces. -/
theorem five_pieces :
    let K : ℝ := 1000
    let A : ℝ → ℝ := fun z => K ^ 2 / (1 + z) + K ^ 2 / (3 - z)
    let B : ℝ → ℝ := fun z => K / 2 / (1 + z) + K / 2 / (3 - z)
    let C : ℝ → ℝ := fun z => 1 / (1 + z) + 1 / (3 - z)
    (∃ p ∈ Ioo (507 / 1000 : ℝ) (53 / 100),
        ∫ z in (0 : ℝ)..2, clampSlope (A z) (B z) (C z) p = 1) ∧
      ∀ p ∈ Icc (507 / 1000 : ℝ) (53 / 100),
        (pieces (fun z => Regime.ofSlope (clampSlope (A z) (B z) (C z) p)) 0 2).encard = 5 := by
  intro K A' B' C'
  exact ⟨Five.exists_unit_rise, fun p hp =>
    le_antisymm (Five.upper_count p) (Five.lower_count hp)⟩

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount
