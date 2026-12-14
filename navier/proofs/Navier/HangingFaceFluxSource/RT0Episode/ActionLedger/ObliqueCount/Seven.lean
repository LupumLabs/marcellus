import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount.Graph
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount.Masses
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount.Sign

/-! # Seven pieces at two cells (X5)

Progress `z = x₁ + x₂ ∈ [0, 2]`, `y = x₂`, masses `m₁ = z + 1/20`, `m₂ = z + 81/20`, `K = 10⁷`,
`d₁ = 6069/20000`, `d₂ = 79211/20000`, cell forms `K² dz² + 2K dⱼ dz dy + (1 + dⱼ²) dy²`. Then
`N = d₁ m₂ + d₂ m₁ = (4264 z + 1427)/1000` and `L = N/√(P P')`. For `c ≥ 0`, `c < L` where
`Q_c = N² - c² P P' > 0` and `L < c` where `Q_c < 0` (`lt_threshold`, `threshold_lt`). From
X7 with `B ≥ 0` (`H - L ≤ C/√A`), `0 < H - L < 10⁻⁵` on `[0, 2]`. Certificates in the landed
unit-interval language, one Bernstein leaf each: `Q_{p₋} > 0` on `[0, 2/5]` and `[9/10, 8/5]`,
`Q_{p₊ - 10⁻⁵} < 0` on `[2/5, 101/100]` and `[153/100, 2]`, with `p₋ = 999/1000`,
`p₊ = 1001/1000`; one more bounds the gap. So the rise is at most `9/10` at `p₋` and at least
`27/25` at `p₊`, and some momentum strictly between has rise one. Point values at
`1/10, 3/5, 13/10, 19/10` give stops `0, 1, 0, 1`, strict near each point, for every momentum in
`[p₋, p₊]`: at least seven pieces. X2 at `n = 2` gives at most seven. The report's end points `0`
and `2` are replaced by the interior points `1/10` and `19/10`.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount

open StopCalibration.Slope

noncomputable section

namespace Seven

/-- `A = K²/m₁ + K²/m₂`. -/
def A (z : ℝ) : ℝ := (10 ^ 7) ^ 2 / (z + 1 / 20) + (10 ^ 7) ^ 2 / (z + 81 / 20)

/-- `B = K d₁/m₁ + K d₂/m₂`. -/
def B (z : ℝ) : ℝ :=
  10 ^ 7 * (6069 / 20000) / (z + 1 / 20) + 10 ^ 7 * (79211 / 20000) / (z + 81 / 20)

/-- `C = (1 + d₁²)/m₁ + (1 + d₂²)/m₂`. -/
def C (z : ℝ) : ℝ :=
  (1 + (6069 / 20000) ^ 2) / (z + 1 / 20) + (1 + (79211 / 20000) ^ 2) / (z + 81 / 20)

/-- `Q_c = N² - c² P P'`. -/
def Q (c z : ℝ) : ℝ :=
  ((4264 * z + 1427) / 1000) ^ 2 - c ^ 2 * ((z + 1 / 20) * (z + 81 / 20)) * (2 * z + 41 / 10)

/-- The gap polynomial `10⁴ (m₁ + m₂) m₁ m₂ - ((1 + d₁²) m₂ + (1 + d₂²) m₁)²`. -/
def G (z : ℝ) : ℝ :=
  10 ^ 4 * (2 * z + 41 / 10) * ((z + 1 / 20) * (z + 81 / 20)) -
    ((1 + (6069 / 20000) ^ 2) * (z + 81 / 20) + (1 + (79211 / 20000) ^ 2) * (z + 1 / 20)) ^ 2

def α : Fin 2 → ℝ := ![1 / 20, 81 / 20]
def β : Fin 2 → ℝ := ![1, 1]
def a : Fin 2 → ℝ := ![(10 ^ 7) ^ 2, (10 ^ 7) ^ 2]
def b : Fin 2 → ℝ := ![10 ^ 7 * (6069 / 20000), 10 ^ 7 * (79211 / 20000)]
def c : Fin 2 → ℝ := ![1 + (6069 / 20000) ^ 2, 1 + (79211 / 20000) ^ 2]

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

theorem mass_pos (i : Fin 2) {z : ℝ} (hz : 0 ≤ z) : 0 < α i + β i * z := by
  fin_cases i <;> simp [α, β] <;> linarith

theorem cell_pd (i : Fin 2) : 0 < a i ∧ b i ^ 2 < a i * c i := by
  fin_cases i <;> norm_num [a, b, c]

theorem elliptic {z : ℝ} (hz : 0 ≤ z) : Elliptic (A z) (B z) (C z) := by
  obtain ⟨h₁, h₂⟩ := cellSum_elliptic (α := α) (β := β) (a := a) (b := b) (c := c) two_pos
    (fun i => mass_pos i hz) cell_pd
  rw [A_eq, B_eq, C_eq]
  exact ⟨h₁, h₂⟩

theorem coefficients : Coefficients A B C 0 2 := by
  have hm : ∀ i, ∀ z ∈ Icc (0 : ℝ) 2, α i + β i * z ≠ 0 := fun i z hz => (mass_pos i hz.1).ne'
  refine ⟨?_, ?_, ?_, fun z hz => elliptic hz.1⟩
  · rw [A_eq]
    exact cellSum_continuousOn a hm
  · rw [B_eq]
    exact cellSum_continuousOn b hm
  · rw [C_eq]
    exact cellSum_continuousOn c hm

theorem A_pos {z : ℝ} (hz : 0 ≤ z) : 0 < A z := (elliptic hz).pos

theorem B_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ B z := by
  unfold B
  have : 0 < z + 1 / 20 := by linarith
  have : 0 < z + 81 / 20 := by linarith
  positivity

theorem C_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ C z := by
  unfold C
  have : 0 < z + 1 / 20 := by linarith
  have : 0 < z + 81 / 20 := by linarith
  positivity

theorem B_sq_sub {z : ℝ} (hz : 0 ≤ z) (k : ℝ) :
    B z ^ 2 - k ^ 2 * A z = 10 ^ 14 * Q k z / ((z + 1 / 20) ^ 2 * (z + 81 / 20) ^ 2) := by
  have : z + 1 / 20 ≠ 0 := by linarith
  have : z + 81 / 20 ≠ 0 := by linarith
  unfold A B Q
  field_simp
  ring

theorem lt_threshold {z k : ℝ} (hz : 0 ≤ z) (hk : 0 ≤ k) (hQ : 0 < Q k z) :
    k < threshold (A z) (B z) := by
  rw [threshold_eq, lt_div_sqrt_iff (A_pos hz) (B_nonneg hz) hk]
  have e := B_sq_sub hz k
  have : 0 < 10 ^ 14 * Q k z / ((z + 1 / 20) ^ 2 * (z + 81 / 20) ^ 2) := by
    have : 0 < z + 1 / 20 := by linarith
    have : 0 < z + 81 / 20 := by linarith
    positivity
  linarith

theorem threshold_lt {z k : ℝ} (hz : 0 ≤ z) (hk : 0 ≤ k) (hQ : Q k z < 0) :
    threshold (A z) (B z) < k := by
  rw [threshold_eq, div_sqrt_lt_iff (A_pos hz) (B_nonneg hz) hk]
  have e := B_sq_sub hz k
  have : 10 ^ 14 * Q k z / ((z + 1 / 20) ^ 2 * (z + 81 / 20) ^ 2) < 0 := by
    have : 0 < (z + 1 / 20) ^ 2 * (z + 81 / 20) ^ 2 := by
      have : 0 < z + 1 / 20 := by linarith
      have : 0 < z + 81 / 20 := by linarith
      positivity
    exact div_neg_of_neg_of_pos (by linarith) this
  linarith

/-! ## Certificates -/

theorem gap_cert : ∀ z ∈ Icc (0 : ℝ) 2, 0 < G z :=
  pos_of_cubicCertificate (c₀ := 132397784604342591277439 / 16000000000000000000)
    (c₁ := 68785229418189233343079 / 200000000000000000)
    (c₂ := 4907357654303262415119 / 10000000000000000) (c₃ := 160000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun t => by
      simp only [G]
      push_cast
      ring

/-- X7 on the example: `H - L < 10⁻⁵` on `[0, 2]` (`0 < H - L` is `threshold_lt_upper`). -/
theorem gap {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) :
    upper (A z) (B z) (C z) - threshold (A z) (B z) < 1 / 100000 := by
  refine (upper_sub_threshold_le_of_nonneg (elliptic hz.1) (B_nonneg hz.1)).2.trans_lt ?_
  rw [div_sqrt_lt_iff (A_pos hz.1) (C_nonneg hz.1) (by norm_num)]
  have g := gap_cert z hz
  have h₁ : 0 < z + 1 / 20 := by linarith [hz.1]
  have h₂ : 0 < z + 81 / 20 := by linarith [hz.1]
  have n₁ := h₁.ne'
  have n₂ := h₂.ne'
  have eA : A z * ((z + 1 / 20) * (z + 81 / 20)) = 10 ^ 14 * (2 * z + 41 / 10) := by
    unfold A
    rw [div_add_div _ _ n₁ n₂, div_mul_cancel₀ _ (mul_ne_zero n₁ n₂)]
    ring
  have eC : C z * ((z + 1 / 20) * (z + 81 / 20)) =
      (1 + (6069 / 20000) ^ 2) * (z + 81 / 20) + (1 + (79211 / 20000) ^ 2) * (z + 1 / 20) := by
    unfold C
    rw [div_add_div _ _ n₁ n₂, div_mul_cancel₀ _ (mul_ne_zero n₁ n₂)]
    ring
  have key : ((1 / 100000 : ℝ) ^ 2 * A z - C z ^ 2) * ((z + 1 / 20) * (z + 81 / 20)) ^ 2 =
      G z := by
    rw [show ((1 / 100000 : ℝ) ^ 2 * A z - C z ^ 2) * ((z + 1 / 20) * (z + 81 / 20)) ^ 2 =
      (1 / 100000) ^ 2 * (A z * ((z + 1 / 20) * (z + 81 / 20))) *
        ((z + 1 / 20) * (z + 81 / 20)) - (C z * ((z + 1 / 20) * (z + 81 / 20))) ^ 2 by ring,
      eA, eC]
    unfold G
    ring
  have sq : 0 < ((z + 1 / 20) * (z + 81 / 20)) ^ 2 := by positivity
  rw [← key] at g
  have := (mul_pos_iff_of_pos_right sq).1 g
  linarith

theorem cert_low₁ : ∀ z ∈ Icc (0 : ℝ) (2 / 5), 0 < Q (999 / 1000) z :=
  pos_of_cubicCertificate (c₀ := 4830954679 / 4000000000) (c₁ := -1002226243 / 500000000)
    (c₂ := 59062837 / 62500000) (c₃ := -998001 / 7812500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun t => by
      simp only [Q]
      push_cast
      ring

theorem cert_low₂ : ∀ z ∈ Icc (9 / 10 : ℝ) (8 / 5), 0 < Q (999 / 1000) z :=
  pos_of_cubicCertificate (c₀ := 106899661 / 4000000000) (c₁ := 1077852419 / 2000000000)
    (c₂ := 253368367 / 1000000000) (c₃ := -342314343 / 500000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun t => by
      simp only [Q]
      push_cast
      ring

theorem cert_high₁ : ∀ z ∈ Icc (2 / 5 : ℝ) (101 / 100), 0 < -Q (100099 / 100000) z :=
  pos_of_cubicCertificate (c₀ := 740204479449 / 40000000000000)
    (c₁ := 165393491615183 / 200000000000000) (c₂ := -1284703377980413 / 1000000000000000)
    (c₃ := 2274306448440781 / 5000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun t => by
      simp only [Q]
      push_cast
      ring

theorem cert_high₂ : ∀ z ∈ Icc (153 / 100 : ℝ) 2, 0 < -Q (100099 / 100000) z :=
  pos_of_cubicCertificate (c₀ := 20840851467539 / 625000000000000)
    (c₁ := 722296352101581 / 1250000000000000) (c₂ := 1844987423669633 / 2500000000000000)
    (c₃ := 1040286712969223 / 5000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun t => by
      simp only [Q]
      push_cast
      ring

/-! ## The rise -/

/-- The calibrated slope at momentum `p`. -/
def w (p z : ℝ) : ℝ := clampSlope (A z) (B z) (C z) p

theorem w_continuousOn (p : ℝ) : ContinuousOn (w p) (Icc 0 2) :=
  coefficients.slope_continuousOn p

theorem w_mem (p : ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) : w p z ∈ Icc (0 : ℝ) 1 :=
  coefficients.slope_mem p hz

theorem w_zero_of {p z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) (hp : p ≤ threshold (A z) (B z)) :
    w p z = 0 :=
  clampSlope_of_le (elliptic hz.1) hp

theorem w_one_of {p z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) (hp : upper (A z) (B z) (C z) ≤ p) :
    w p z = 1 :=
  clampSlope_of_ge (elliptic hz.1) hp

/-- Below `100099/100000` for the lower threshold puts the upper one below `1001/1000`. -/
theorem w_one_high {p z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) (hp : 1001 / 1000 ≤ p)
    (hQ : 0 < -Q (100099 / 100000) z) : w p z = 1 := by
  have t := threshold_lt hz.1 (by norm_num) (by linarith : Q (100099 / 100000) z < 0)
  exact w_one_of hz (by linarith [gap hz])

theorem integrable_sub {p lo hi : ℝ} (h₀ : 0 ≤ lo) (h₁ : lo ≤ hi) (h₂ : hi ≤ 2) :
    IntervalIntegrable (w p) volume lo hi :=
  ((w_continuousOn p).mono (Icc_subset_Icc h₀ h₂)).intervalIntegrable_of_Icc h₁

theorem rise_low : ∫ z in (0 : ℝ)..2, w (999 / 1000) z ≤ 9 / 10 := by
  set p : ℝ := 999 / 1000
  have cont (lo hi : ℝ) (h₀ : 0 ≤ lo) (h₂ : hi ≤ 2) : ContinuousOn (w p) (Icc lo hi) :=
    (w_continuousOn p).mono (Icc_subset_Icc h₀ h₂)
  have i₁ := integrable_sub (p := p) le_rfl (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num)
  have i₂ := integrable_sub (p := p) (by norm_num) (by norm_num : (2 / 5 : ℝ) ≤ 9 / 10)
    (by norm_num)
  have i₃ := integrable_sub (p := p) (by norm_num) (by norm_num : (9 / 10 : ℝ) ≤ 8 / 5)
    (by norm_num)
  have i₄ := integrable_sub (p := p) (by norm_num) (by norm_num : (8 / 5 : ℝ) ≤ 2) le_rfl
  have g₁ := integral_le_of_le (M := 0) (by norm_num) (cont 0 (2 / 5) le_rfl (by norm_num))
    fun z hz => (w_zero_of ⟨hz.1, by linarith [hz.2]⟩
      (lt_threshold hz.1 (by norm_num) (cert_low₁ z hz)).le).le
  have g₂ := integral_le_of_le (M := 1) (by norm_num) (cont (2 / 5) (9 / 10) (by norm_num)
    (by norm_num)) fun z hz => (w_mem p ⟨by linarith [hz.1], by linarith [hz.2]⟩).2
  have g₃ := integral_le_of_le (M := 0) (by norm_num) (cont (9 / 10) (8 / 5) (by norm_num)
    (by norm_num)) fun z hz => (w_zero_of ⟨by linarith [hz.1], by linarith [hz.2]⟩
      (lt_threshold (by linarith [hz.1]) (by norm_num) (cert_low₂ z hz)).le).le
  have g₄ := integral_le_of_le (M := 1) (by norm_num) (cont (8 / 5) 2 (by norm_num) le_rfl)
    fun z hz => (w_mem p ⟨by linarith [hz.1], hz.2⟩).2
  rw [← intervalIntegral.integral_add_adjacent_intervals i₁ (i₂.trans (i₃.trans i₄)),
    ← intervalIntegral.integral_add_adjacent_intervals i₂ (i₃.trans i₄),
    ← intervalIntegral.integral_add_adjacent_intervals i₃ i₄]
  linarith

theorem rise_high : 27 / 25 ≤ ∫ z in (0 : ℝ)..2, w (1001 / 1000) z := by
  set p : ℝ := 1001 / 1000
  have cont (lo hi : ℝ) (h₀ : 0 ≤ lo) (h₂ : hi ≤ 2) : ContinuousOn (w p) (Icc lo hi) :=
    (w_continuousOn p).mono (Icc_subset_Icc h₀ h₂)
  have i₁ := integrable_sub (p := p) le_rfl (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num)
  have i₂ := integrable_sub (p := p) (by norm_num) (by norm_num : (2 / 5 : ℝ) ≤ 101 / 100)
    (by norm_num)
  have i₃ := integrable_sub (p := p) (by norm_num) (by norm_num : (101 / 100 : ℝ) ≤ 153 / 100)
    (by norm_num)
  have i₄ := integrable_sub (p := p) (by norm_num) (by norm_num : (153 / 100 : ℝ) ≤ 2) le_rfl
  have g₁ := le_integral_of_le (M := 0) (by norm_num) (cont 0 (2 / 5) le_rfl (by norm_num))
    fun z hz => (w_mem p ⟨hz.1, by linarith [hz.2]⟩).1
  have g₂ := le_integral_of_le (M := 1) (by norm_num) (cont (2 / 5) (101 / 100) (by norm_num)
    (by norm_num)) fun z hz =>
      (w_one_high ⟨by linarith [hz.1], by linarith [hz.2]⟩ le_rfl (cert_high₁ z hz)).ge
  have g₃ := le_integral_of_le (M := 0) (by norm_num) (cont (101 / 100) (153 / 100)
    (by norm_num) (by norm_num)) fun z hz => (w_mem p ⟨by linarith [hz.1], by linarith [hz.2]⟩).1
  have g₄ := le_integral_of_le (M := 1) (by norm_num) (cont (153 / 100) 2 (by norm_num) le_rfl)
    fun z hz => (w_one_high ⟨by linarith [hz.1], hz.2⟩ le_rfl (cert_high₂ z hz)).ge
  rw [← intervalIntegral.integral_add_adjacent_intervals i₁ (i₂.trans (i₃.trans i₄)),
    ← intervalIntegral.integral_add_adjacent_intervals i₂ (i₃.trans i₄),
    ← intervalIntegral.integral_add_adjacent_intervals i₃ i₄]
  linarith

theorem exists_unit_rise : ∃ p ∈ Ioo (999 / 1000 : ℝ) (1001 / 1000),
    ∫ z in (0 : ℝ)..2, w p z = 1 := by
  obtain ⟨p, hp, e⟩ := coefficients.exists_rise zero_le_two (by norm_num : (999 / 1000 : ℝ) ≤
    1001 / 1000) (rise_low.trans (by norm_num)) ((by norm_num : (1 : ℝ) ≤ 27 / 25).trans rise_high)
  refine ⟨p, ⟨lt_of_le_of_ne hp.1 fun h => ?_, lt_of_le_of_ne hp.2 fun h => ?_⟩, e⟩
  · have := rise_low
    rw [← h] at e
    simp only [w] at this
    linarith
  · have := rise_high
    rw [h] at e
    simp only [w] at this
    linarith

/-! ## Stops at four points -/

theorem point₁ : 1001 / 1000 < threshold (A (1 / 10)) (B (1 / 10)) :=
  lt_threshold (by norm_num) (by norm_num) (by norm_num [Q])

theorem point₂ : upper (A (3 / 5)) (B (3 / 5)) (C (3 / 5)) < 999 / 1000 := by
  have t := threshold_lt (z := 3 / 5) (by norm_num) (by norm_num : (0 : ℝ) ≤ 99899 / 100000)
    (by norm_num [Q])
  linarith [gap (z := 3 / 5) ⟨by norm_num, by norm_num⟩]

theorem point₃ : 1001 / 1000 < threshold (A (13 / 10)) (B (13 / 10)) :=
  lt_threshold (by norm_num) (by norm_num) (by norm_num [Q])

theorem point₄ : upper (A (19 / 10)) (B (19 / 10)) (C (19 / 10)) < 999 / 1000 := by
  have t := threshold_lt (z := 19 / 10) (by norm_num) (by norm_num : (0 : ℝ) ≤ 99899 / 100000)
    (by norm_num [Q])
  linarith [gap (z := 19 / 10) ⟨by norm_num, by norm_num⟩]

/-- The stop points. -/
def x (k : ℕ) : ℝ := [1 / 10, 3 / 5, 13 / 10, 19 / 10].getD k 0

theorem lower_count {p : ℝ} (hp : p ∈ Icc (999 / 1000 : ℝ) (1001 / 1000)) :
    (7 : ℕ∞) ≤ (pieces (fun z => Regime.ofSlope (w p z)) 0 2).encard := by
  have mem₁ : (1 / 10 : ℝ) ∈ Ioo 0 2 := ⟨by norm_num, by norm_num⟩
  have mem₂ : (3 / 5 : ℝ) ∈ Ioo 0 2 := ⟨by norm_num, by norm_num⟩
  have mem₃ : (13 / 10 : ℝ) ∈ Ioo 0 2 := ⟨by norm_num, by norm_num⟩
  have mem₄ : (19 / 10 : ℝ) ∈ Ioo 0 2 := ⟨by norm_num, by norm_num⟩
  have l₁ : ∀ᶠ z in 𝓝 (1 / 10), w p z = 0 :=
    coefficients.eventually_lower (p := p) mem₁ (by linarith [point₁, hp.2])
  have l₂ : ∀ᶠ z in 𝓝 (3 / 5), w p z = 1 :=
    coefficients.eventually_upper (p := p) mem₂ (by linarith [point₂, hp.1])
  have l₃ : ∀ᶠ z in 𝓝 (13 / 10), w p z = 0 :=
    coefficients.eventually_lower (p := p) mem₃ (by linarith [point₃, hp.2])
  have l₄ : ∀ᶠ z in 𝓝 (19 / 10), w p z = 1 :=
    coefficients.eventually_upper (p := p) mem₄ (by linarith [point₄, hp.1])
  have s₁ : w p (1 / 10) = 0 := l₁.self_of_nhds
  have s₂ : w p (3 / 5) = 1 := l₂.self_of_nhds
  have s₃ : w p (13 / 10) = 0 := l₃.self_of_nhds
  have s₄ : w p (19 / 10) = 1 := l₄.self_of_nhds
  have h := le_encard_pieces_stops (z₀ := 0) (z₁ := 2) (w := w p) 4 x (w_continuousOn p)
    (fun k hk => by
      have : k < 3 := by omega
      interval_cases k <;> norm_num [x])
    (fun k hk => by interval_cases k <;> simp only [x, List.getD_cons_zero,
      List.getD_cons_succ] <;> assumption)
    (fun k hk => by interval_cases k <;> simp only [x, List.getD_cons_zero,
      List.getD_cons_succ, s₁, s₂, s₃, s₄] <;> norm_num)
    (fun k hk => by
      interval_cases k <;> simp only [x, List.getD_cons_zero, List.getD_cons_succ]
      · exact l₁.mono fun z hz => by rw [hz, s₁]
      · exact l₂.mono fun z hz => by rw [hz, s₂]
      · exact l₃.mono fun z hz => by rw [hz, s₃]
      · exact l₄.mono fun z hz => by rw [hz, s₄])
    (fun k hk => by
      have : k < 3 := by omega
      interval_cases k <;> simp only [x, List.getD_cons_zero, List.getD_cons_succ, s₁, s₂, s₃,
        s₄] <;> norm_num)
  exact le_trans (by norm_num) h

theorem upper_count (p : ℝ) : (pieces (fun z => Regime.ofSlope (w p z)) 0 2).encard ≤ 7 := by
  have h := oblique_pieces_le α β a b c (z₀ := 0) (z₁ := 2) (p := p)
    (fun i z hz => mass_pos i hz.1) fun z hz => by
      have := elliptic hz.1
      rw [A_eq, B_eq, C_eq] at this
      exact ⟨this.pos, this.det⟩
  simp only [w]
  rw [A_eq, B_eq, C_eq]
  exact h.trans (by norm_num)

end Seven

/-- X5: seven pieces at two cells. Masses `z + 1/20`, `z + 81/20`, cell forms
`K² dz² + 2K dⱼ dz dy + (1 + dⱼ²) dy²`. Some momentum in `(999/1000, 1001/1000)` has unit rise
over `z ∈ [0, 2]` (the route from `0` to `e = (1, 1)`), and for every momentum in the closed
bracket the calibrated slope has exactly seven pieces on `[0, 2]`. -/
theorem seven_pieces :
    let K : ℝ := 10 ^ 7
    let d₁ : ℝ := 6069 / 20000
    let d₂ : ℝ := 79211 / 20000
    let A : ℝ → ℝ := fun z => K ^ 2 / (z + 1 / 20) + K ^ 2 / (z + 81 / 20)
    let B : ℝ → ℝ := fun z => K * d₁ / (z + 1 / 20) + K * d₂ / (z + 81 / 20)
    let C : ℝ → ℝ := fun z => (1 + d₁ ^ 2) / (z + 1 / 20) + (1 + d₂ ^ 2) / (z + 81 / 20)
    (∃ p ∈ Ioo (999 / 1000 : ℝ) (1001 / 1000),
        ∫ z in (0 : ℝ)..2, clampSlope (A z) (B z) (C z) p = 1) ∧
      ∀ p ∈ Icc (999 / 1000 : ℝ) (1001 / 1000),
        (pieces (fun z => Regime.ofSlope (clampSlope (A z) (B z) (C z) p)) 0 2).encard = 7 := by
  intro K d₁ d₂ A' B' C'
  exact ⟨Seven.exists_unit_rise, fun p hp =>
    le_antisymm (Seven.upper_count p) (Seven.lower_count hp)⟩

/-- X5 with X1: at a momentum of unit rise the calibrated graph from `(0, 0)` to `(2, 1)` has
seven pieces and is the unique shortest admissible graph. -/
theorem seven_shortest : ∃ p ∈ Ioo (999 / 1000 : ℝ) (1001 / 1000),
    ∫ z in (0 : ℝ)..2, Seven.w p z = 1 ∧
    (pieces (fun z => Regime.ofSlope (Seven.w p z)) 0 2).encard = 7 ∧
    ∀ y : ℝ → ℝ, AbsolutelyContinuousOnInterval y 0 2 →
      (∀ᵐ z ∂volume.restrict (Ioc (0 : ℝ) 2), deriv y z ∈ Icc (0 : ℝ) 1) → y 0 = 0 → y 2 = 1 →
      (∫ z in (0 : ℝ)..2, Real.sqrt (Seven.A z + 2 * Seven.B z * Seven.w p z +
          Seven.C z * Seven.w p z ^ 2)) ≤
        (∫ z in (0 : ℝ)..2, Real.sqrt (Seven.A z + 2 * Seven.B z * deriv y z +
          Seven.C z * deriv y z ^ 2)) ∧
      ((∫ z in (0 : ℝ)..2, Real.sqrt (Seven.A z + 2 * Seven.B z * deriv y z +
          Seven.C z * deriv y z ^ 2)) ≤
        (∫ z in (0 : ℝ)..2, Real.sqrt (Seven.A z + 2 * Seven.B z * Seven.w p z +
          Seven.C z * Seven.w p z ^ 2)) →
        ∀ z ∈ Icc (0 : ℝ) 2, y z = ∫ t in (0 : ℝ)..z, Seven.w p t) := by
  obtain ⟨p, hp, rise⟩ := Seven.exists_unit_rise
  refine ⟨p, hp, rise, le_antisymm (Seven.upper_count p)
    (Seven.lower_count ⟨hp.1.le, hp.2.le⟩), fun y hy slope start finish => ?_⟩
  have h := Seven.coefficients
  have res := calibrated_graph_shortest zero_le_two h.ca h.cb h.cc
    (fun z hz => ⟨(h.elliptic z hz).pos, (h.elliptic z hz).det⟩) p 0 hy slope start
    (by rw [finish, zero_add]; exact rise.symm)
  simp only [zero_add] at res
  exact res

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount
