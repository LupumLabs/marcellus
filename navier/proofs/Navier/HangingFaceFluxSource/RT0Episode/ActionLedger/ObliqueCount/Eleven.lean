import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount.Graph
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount.Masses
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount.Sign

/-! # Eleven pieces at three cells (X6)

Progress `z ∈ [0, 2]`, masses `mⱼ = z + aⱼ`, `a = (1/100, 31/50, 541/50)`, `K = 10¹¹`, cell forms
`K² dz² + 2K dⱼ dz dy + (1 + dⱼ²) dy²` with `dⱼ = N(-aⱼ)/P'(-aⱼ)`,
`N = (8499333 z² + 15388530 z + 1268749)/10⁶`, so `Σ dⱼ/mⱼ = N/P` and `L = N/√(P P')`. From
X7 with `B ≥ 0` (`H - L ≤ C/√A`) and a certificate for `10⁸ P P' - (P C)²`, `0 < H - L < 10⁻⁷`
on `[0, 2]`.
Degree-five certificates in the landed unit-interval language, one Bernstein leaf each:
`L > p₋ = 999995/10⁶` on `[0, 1/4]`, `[13/20, 51/50]`, `[13/10, 7/4]` and
`L < p₊ - 10⁻⁷`, `p₊ = 1000005/10⁶`, on `[1/4, 13/20]`, `[49/50, 34/25]`, `[87/50, 2]`. So the
rise is at most `93/100` at `p₋` and at least `26/25` at `p₊`. Point values at `1/10, 7/20, 3/4,
23/20, 31/20, 19/10` give stops `0, 1, 0, 1, 0, 1` for every momentum in `[p₋, p₊]`: at least
eleven pieces; X2 at `n = 3` gives at most eleven. The report's end points `0` and `2` are
replaced by `1/10` and `19/10`.
-/

open MeasureTheory Set Filter Topology

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount

open StopCalibration.Slope

noncomputable section

namespace Eleven

/-- `d₁ = N(-1/100)/P'(-1/100)`. -/
def d₁ : ℝ := 11157136333 / 65941000000

/-- `d₂ = N(-31/50)/P'(-31/50)`. -/
def d₂ : ℝ := 12512489987 / 15555000000

/-- `d₃ = N(-541/50)/P'(-541/50)`. -/
def d₃ : ℝ := 2074505417773 / 275655000000

def A (z : ℝ) : ℝ :=
  (10 ^ 11) ^ 2 / (z + 1 / 100) + (10 ^ 11) ^ 2 / (z + 31 / 50) + (10 ^ 11) ^ 2 / (z + 541 / 50)

def B (z : ℝ) : ℝ :=
  10 ^ 11 * d₁ / (z + 1 / 100) + 10 ^ 11 * d₂ / (z + 31 / 50) + 10 ^ 11 * d₃ / (z + 541 / 50)

def C (z : ℝ) : ℝ :=
  (1 + d₁ ^ 2) / (z + 1 / 100) + (1 + d₂ ^ 2) / (z + 31 / 50) +
    (1 + d₃ ^ 2) / (z + 541 / 50)

def N (z : ℝ) : ℝ := (8499333 * z ^ 2 + 15388530 * z + 1268749) / 1000000

def P (z : ℝ) : ℝ := (z + 1 / 100) * (z + 31 / 50) * (z + 541 / 50)

def P' (z : ℝ) : ℝ :=
  (z + 31 / 50) * (z + 541 / 50) + (z + 1 / 100) * (z + 541 / 50) + (z + 1 / 100) * (z + 31 / 50)

/-- `P C`. -/
def Chat (z : ℝ) : ℝ :=
  (1 + d₁ ^ 2) * ((z + 31 / 50) * (z + 541 / 50)) +
    (1 + d₂ ^ 2) * ((z + 1 / 100) * (z + 541 / 50)) +
      (1 + d₃ ^ 2) * ((z + 1 / 100) * (z + 31 / 50))

/-- `Q_c = N² - c² P P'`. -/
def Q (c z : ℝ) : ℝ := N z ^ 2 - c ^ 2 * P z * P' z

/-- `10⁸ P P' - (P C)²`. -/
def G (z : ℝ) : ℝ := 10 ^ 8 * P z * P' z - Chat z ^ 2

def α : Fin 3 → ℝ := ![1 / 100, 31 / 50, 541 / 50]
def β : Fin 3 → ℝ := ![1, 1, 1]
def a : Fin 3 → ℝ := ![(10 ^ 11) ^ 2, (10 ^ 11) ^ 2, (10 ^ 11) ^ 2]
def b : Fin 3 → ℝ := ![10 ^ 11 * d₁, 10 ^ 11 * d₂, 10 ^ 11 * d₃]
def c : Fin 3 → ℝ := ![1 + d₁ ^ 2, 1 + d₂ ^ 2, 1 + d₃ ^ 2]

theorem A_eq : A = cellSum α β a := by
  funext z
  simp only [A, cellSum, Fin.sum_univ_three, a, α, β, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem B_eq : B = cellSum α β b := by
  funext z
  simp only [B, cellSum, Fin.sum_univ_three, b, α, β, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem C_eq : C = cellSum α β c := by
  funext z
  simp only [C, cellSum, Fin.sum_univ_three, c, α, β, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem mass_pos (i : Fin 3) {z : ℝ} (hz : 0 ≤ z) : 0 < α i + β i * z := by
  fin_cases i <;> simp [α, β] <;> linarith

theorem cell_pd (i : Fin 3) : 0 < a i ∧ b i ^ 2 < a i * c i := by
  fin_cases i <;> norm_num [a, b, c, d₁, d₂, d₃]

theorem elliptic {z : ℝ} (hz : 0 ≤ z) : Elliptic (A z) (B z) (C z) := by
  obtain ⟨h₁, h₂⟩ := cellSum_elliptic (α := α) (β := β) (a := a) (b := b) (c := c)
    (by norm_num) (fun i => mass_pos i hz) cell_pd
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

theorem B_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ B z := by
  unfold B d₁ d₂ d₃
  have : 0 < z + 1 / 100 := by linarith
  have : 0 < z + 31 / 50 := by linarith
  have : 0 < z + 541 / 50 := by linarith
  positivity

theorem C_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ C z := by
  unfold C d₁ d₂ d₃
  have : 0 < z + 1 / 100 := by linarith
  have : 0 < z + 31 / 50 := by linarith
  have : 0 < z + 541 / 50 := by linarith
  positivity

theorem P_pos {z : ℝ} (hz : 0 ≤ z) : 0 < P z := by
  unfold P
  have : 0 < z + 1 / 100 := by linarith
  have : 0 < z + 31 / 50 := by linarith
  have : 0 < z + 541 / 50 := by linarith
  positivity

theorem clear₃ {m₁ m₂ m₃ : ℝ} (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0) (h₃ : m₃ ≠ 0) (x y w : ℝ) :
    (x / m₁ + y / m₂ + w / m₃) * (m₁ * m₂ * m₃) =
      x * (m₂ * m₃) + y * (m₁ * m₃) + w * (m₁ * m₂) := by
  field_simp

/-- Cleared coefficients: `A P = K² P'`, `B P = K N`, `C P = Chat`. -/
theorem cleared_values {z : ℝ} (hz : 0 ≤ z) :
    A z * P z = (10 ^ 11) ^ 2 * P' z ∧ B z * P z = 10 ^ 11 * N z ∧ C z * P z = Chat z := by
  have n₁ : z + 1 / 100 ≠ 0 := by linarith
  have n₂ : z + 31 / 50 ≠ 0 := by linarith
  have n₃ : z + 541 / 50 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [A, P, clear₃ n₁ n₂ n₃, P']
    ring
  · rw [B, P, clear₃ n₁ n₂ n₃, N, d₁, d₂, d₃]
    ring
  · rw [C, P, clear₃ n₁ n₂ n₃, Chat]

theorem lower_key {z : ℝ} (hz : 0 ≤ z) (k : ℝ) :
    (B z ^ 2 - k ^ 2 * A z) * P z ^ 2 = (10 ^ 11) ^ 2 * Q k z := by
  obtain ⟨eA, eB, -⟩ := cleared_values hz
  rw [show (B z ^ 2 - k ^ 2 * A z) * P z ^ 2 = (B z * P z) ^ 2 - k ^ 2 * (A z * P z) * P z by
    ring, eA, eB, Q]
  ring

theorem lt_threshold {z k : ℝ} (hz : 0 ≤ z) (hk : 0 ≤ k) (hQ : 0 < Q k z) :
    k < threshold (A z) (B z) := by
  rw [threshold_eq, lt_div_sqrt_iff (elliptic hz).pos (B_nonneg hz) hk]
  have key := lower_key hz k
  have s : 0 < P z ^ 2 := pow_pos (P_pos hz) 2
  have : 0 < (B z ^ 2 - k ^ 2 * A z) * P z ^ 2 := by rw [key]; positivity
  linarith [(mul_pos_iff_of_pos_right s).1 this]

theorem threshold_lt {z k : ℝ} (hz : 0 ≤ z) (hk : 0 ≤ k) (hQ : Q k z < 0) :
    threshold (A z) (B z) < k := by
  rw [threshold_eq, div_sqrt_lt_iff (elliptic hz).pos (B_nonneg hz) hk]
  have key := lower_key hz k
  have s : 0 < P z ^ 2 := pow_pos (P_pos hz) 2
  have : (B z ^ 2 - k ^ 2 * A z) * P z ^ 2 < 0 := by
    rw [key]
    exact mul_neg_of_pos_of_neg (by positivity) hQ
  exact sub_neg.1 (neg_of_mul_neg_left this s.le)

/-! ## Certificates -/

theorem cert_low₁ : ∀ z ∈ Icc (0 : ℝ) (1 / 4), 0 < Q (999995 / 1000000) z :=
  pos_of_quinticCertificate
    (c₀ := 28800697169917737053 / 25000000000000000000)
    (c₁ := -4518989237513885293 / 2000000000000000000)
    (c₂ := 59529524220474723 / 40000000000000000)
    (c₃ := -5581764668851481 / 12800000000000000)
    (c₄ := 59956935773831 / 1024000000000000)
    (c₅ := -119998800003 / 40960000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fun t => by
      simp only [Q, N, P, P']
      push_cast
      ring

theorem cert_low₂ : ∀ z ∈ Icc (13 / 20 : ℝ) (51 / 50), 0 < Q (999995 / 1000000) z :=
  pos_of_quinticCertificate
    (c₀ := 191819070944949269 / 200000000000000000000)
    (c₁ := 48994962442695014027 / 400000000000000000000)
    (c₂ := -23310110828798819109 / 200000000000000000000)
    (c₃ := -8163684956626093689 / 100000000000000000000)
    (c₄ := 4909675328472696727 / 50000000000000000000)
    (c₅ := -8321191627459631871 / 400000000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fun t => by
      simp only [Q, N, P, P']
      push_cast
      ring

theorem cert_low₃ : ∀ z ∈ Icc (13 / 10 : ℝ) (7 / 4), 0 < Q (999995 / 1000000) z :=
  pos_of_quinticCertificate
    (c₀ := 6261303120073177 / 6250000000000000000)
    (c₁ := 583444502812276839 / 5000000000000000000)
    (c₂ := 849600843785874207 / 4000000000000000000)
    (c₃ := -96854916605603409 / 1600000000000000000)
    (c₄ := -118375426820688759 / 640000000000000000)
    (c₅ := -7085809141377147 / 128000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fun t => by
      simp only [Q, N, P, P']
      push_cast
      ring

theorem cert_high₁ : ∀ z ∈ Icc (1 / 4 : ℝ) (13 / 20), 0 < -Q (10000049 / 10000000) z :=
  pos_of_quinticCertificate
    (c₀ := 156684420773340398401 / 500000000000000000000000)
    (c₁ := 14911651190125534595169 / 25000000000000000000000)
    (c₂ := -401151591996353039559 / 312500000000000000000)
    (c₃ := 3700368337565348753 / 3906250000000000000)
    (c₄ := -1123806364342439 / 3906250000000000)
    (c₅ := 300002940007203 / 9765625000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fun t => by
      simp only [Q, N, P, P']
      push_cast
      ring

theorem cert_high₂ : ∀ z ∈ Icc (49 / 50 : ℝ) (34 / 25), 0 < -Q (10000049 / 10000000) z :=
  pos_of_quinticCertificate
    (c₀ := 60317877331060741 / 31250000000000000000)
    (c₁ := 101289359006130251347 / 1250000000000000000000)
    (c₂ := 235073227263917852781 / 12500000000000000000000)
    (c₃ := -6949935989442360410781 / 62500000000000000000000)
    (c₄ := -75053514587874600481 / 12500000000000000000000)
    (c₅ := 742836979748895341097 / 31250000000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fun t => by
      simp only [Q, N, P, P']
      push_cast
      ring

theorem cert_high₃ : ∀ z ∈ Icc (87 / 50 : ℝ) (2), 0 < -Q (10000049 / 10000000) z :=
  pos_of_quinticCertificate
    (c₀ := 4444169109569770889 / 312500000000000000000)
    (c₁ := 11362018832224163723633 / 31250000000000000000000)
    (c₂ := 32453264377594155829851 / 62500000000000000000000)
    (c₃ := 15847254020976608753237 / 62500000000000000000000)
    (c₄ := 634748540022625001987 / 12500000000000000000000)
    (c₅ := 111388991604094423479 / 31250000000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fun t => by
      simp only [Q, N, P, P']
      push_cast
      ring

theorem gap_cert : ∀ z ∈ Icc (0 : ℝ) (2), 0 < G z :=
  pos_of_quinticCertificate
    (c₀ := 22868828696020334029620835652498545458608035385258345592072237691799 /
      499646506202125960654291253906250000000000000000000000000000)
    (c₁ := 8008802809359514735903737076141534240366298174385561819398538656869 /
      832744177003543267757152089843750000000000000000000000000)
    (c₂ := 4687970909479997707524298198668253104498592030312644162840530101337 /
      49964650620212596065429125390625000000000000000000000000)
    (c₃ := 19286096688167170398227253076781091829357743172113150561062771483 /
      83274417700354326775715208984375000000000000000000000)
    (c₄ := 457675908880792588629928677526350552239099117899289747214937751 /
      4996465062021259606542912539062500000000000000000000)
    (c₅ := 9600000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    fun t => by
      simp only [G, P, P', Chat, d₁, d₂, d₃]
      push_cast
      ring

/-- X7 on the example: `H - L < 10⁻⁷` on `[0, 2]` (`0 < H - L` is `threshold_lt_upper`). -/
theorem gap {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) :
    upper (A z) (B z) (C z) - threshold (A z) (B z) < 1 / 10000000 := by
  refine (upper_sub_threshold_le_of_nonneg (elliptic hz.1) (B_nonneg hz.1)).2.trans_lt ?_
  rw [div_sqrt_lt_iff (elliptic hz.1).pos (C_nonneg hz.1) (by norm_num)]
  obtain ⟨eA, -, eC⟩ := cleared_values hz.1
  have key : ((1 / 10000000 : ℝ) ^ 2 * A z - C z ^ 2) * P z ^ 2 = G z := by
    rw [show ((1 / 10000000 : ℝ) ^ 2 * A z - C z ^ 2) * P z ^ 2 =
      (1 / 10000000) ^ 2 * (A z * P z) * P z - (C z * P z) ^ 2 by ring, eA, eC, G]
    ring
  have g := gap_cert z hz
  have s : 0 < P z ^ 2 := pow_pos (P_pos hz.1) 2
  rw [← key] at g
  have := (mul_pos_iff_of_pos_right s).1 g
  linarith

/-! ## The rise -/

/-- The calibrated slope at momentum `p`. -/
def w (p z : ℝ) : ℝ := clampSlope (A z) (B z) (C z) p

theorem w_continuousOn (p : ℝ) : ContinuousOn (w p) (Icc 0 2) :=
  coefficients.slope_continuousOn p

theorem w_mem (p : ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) : w p z ∈ Icc (0 : ℝ) 1 :=
  coefficients.slope_mem p hz

theorem w_zero_low {p z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) (hp : p ≤ 999995 / 1000000)
    (hQ : 0 < Q (999995 / 1000000) z) : w p z = 0 :=
  clampSlope_of_le (elliptic hz.1) (hp.trans (lt_threshold hz.1 (by norm_num) hQ).le)

theorem w_one_high {p z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) (hp : 1000005 / 1000000 ≤ p)
    (hQ : 0 < -Q (10000049 / 10000000) z) : w p z = 1 := by
  have t := threshold_lt hz.1 (by norm_num) (by linarith : Q (10000049 / 10000000) z < 0)
  exact clampSlope_of_ge (elliptic hz.1) (by linarith [gap hz])

theorem integrable_sub {p lo hi : ℝ} (h₀ : 0 ≤ lo) (h₁ : lo ≤ hi) (h₂ : hi ≤ 2) :
    IntervalIntegrable (w p) volume lo hi :=
  ((w_continuousOn p).mono (Icc_subset_Icc h₀ h₂)).intervalIntegrable_of_Icc h₁

theorem cont_sub {p lo hi : ℝ} (h₀ : 0 ≤ lo) (h₂ : hi ≤ 2) : ContinuousOn (w p) (Icc lo hi) :=
  (w_continuousOn p).mono (Icc_subset_Icc h₀ h₂)

/-- Six adjacent pieces of `[0, 2]`. -/
theorem integral_six {p : ℝ} {x₁ x₂ x₃ x₄ x₅ : ℝ} (h₀ : 0 ≤ x₁) (h₁ : x₁ ≤ x₂) (h₂ : x₂ ≤ x₃)
    (h₃ : x₃ ≤ x₄) (h₄ : x₄ ≤ x₅) (h₅ : x₅ ≤ 2) :
    ∫ z in (0 : ℝ)..2, w p z = (∫ z in (0 : ℝ)..x₁, w p z) + (∫ z in x₁..x₂, w p z) +
      (∫ z in x₂..x₃, w p z) + (∫ z in x₃..x₄, w p z) + (∫ z in x₄..x₅, w p z) +
        ∫ z in x₅..2, w p z := by
  have i₁ := integrable_sub (p := p) le_rfl h₀ (by linarith)
  have i₂ := integrable_sub (p := p) h₀ h₁ (by linarith)
  have i₃ := integrable_sub (p := p) (by linarith) h₂ (by linarith)
  have i₄ := integrable_sub (p := p) (by linarith) h₃ (by linarith)
  have i₅ := integrable_sub (p := p) (by linarith) h₄ h₅
  have i₆ := integrable_sub (p := p) (by linarith) h₅ le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals i₁ (i₂.trans (i₃.trans (i₄.trans
    (i₅.trans i₆)))), ← intervalIntegral.integral_add_adjacent_intervals i₂ (i₃.trans (i₄.trans
    (i₅.trans i₆))), ← intervalIntegral.integral_add_adjacent_intervals i₃ (i₄.trans (i₅.trans
    i₆)), ← intervalIntegral.integral_add_adjacent_intervals i₄ (i₅.trans i₆),
    ← intervalIntegral.integral_add_adjacent_intervals i₅ i₆]
  ring

theorem rise_low : ∫ z in (0 : ℝ)..2, w (999995 / 1000000) z ≤ 93 / 100 := by
  set p : ℝ := 999995 / 1000000
  rw [integral_six (x₁ := 1 / 4) (x₂ := 13 / 20) (x₃ := 51 / 50) (x₄ := 13 / 10) (x₅ := 7 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have g₁ := integral_le_of_le (M := 0) (by norm_num) (cont_sub (p := p) le_rfl (by norm_num))
    fun z hz => (w_zero_low ⟨hz.1, by linarith [hz.2]⟩ le_rfl (cert_low₁ z hz)).le
  have g₂ := integral_le_of_le (M := 1) (by norm_num)
    (cont_sub (p := p) (lo := 1 / 4) (hi := 13 / 20) (by norm_num) (by norm_num))
    fun z hz => (w_mem p ⟨by linarith [hz.1], by linarith [hz.2]⟩).2
  have g₃ := integral_le_of_le (M := 0) (by norm_num)
    (cont_sub (p := p) (lo := 13 / 20) (hi := 51 / 50) (by norm_num) (by norm_num))
    fun z hz => (w_zero_low ⟨by linarith [hz.1], by linarith [hz.2]⟩ le_rfl (cert_low₂ z hz)).le
  have g₄ := integral_le_of_le (M := 1) (by norm_num)
    (cont_sub (p := p) (lo := 51 / 50) (hi := 13 / 10) (by norm_num) (by norm_num))
    fun z hz => (w_mem p ⟨by linarith [hz.1], by linarith [hz.2]⟩).2
  have g₅ := integral_le_of_le (M := 0) (by norm_num)
    (cont_sub (p := p) (lo := 13 / 10) (hi := 7 / 4) (by norm_num) (by norm_num))
    fun z hz => (w_zero_low ⟨by linarith [hz.1], by linarith [hz.2]⟩ le_rfl (cert_low₃ z hz)).le
  have g₆ := integral_le_of_le (M := 1) (by norm_num)
    (cont_sub (p := p) (lo := 7 / 4) (hi := 2) (by norm_num) le_rfl)
    fun z hz => (w_mem p ⟨by linarith [hz.1], hz.2⟩).2
  linarith

theorem rise_high : 26 / 25 ≤ ∫ z in (0 : ℝ)..2, w (1000005 / 1000000) z := by
  set p : ℝ := 1000005 / 1000000
  rw [integral_six (x₁ := 1 / 4) (x₂ := 13 / 20) (x₃ := 49 / 50) (x₄ := 34 / 25) (x₅ := 87 / 50)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have g₁ := le_integral_of_le (M := 0) (by norm_num)
    (cont_sub (p := p) (lo := 0) (hi := 1 / 4) le_rfl (by norm_num))
    fun z hz => (w_mem p ⟨hz.1, by linarith [hz.2]⟩).1
  have g₂ := le_integral_of_le (M := 1) (by norm_num)
    (cont_sub (p := p) (lo := 1 / 4) (hi := 13 / 20) (by norm_num) (by norm_num))
    fun z hz => (w_one_high ⟨by linarith [hz.1], by linarith [hz.2]⟩ le_rfl
      (cert_high₁ z hz)).ge
  have g₃ := le_integral_of_le (M := 0) (by norm_num)
    (cont_sub (p := p) (lo := 13 / 20) (hi := 49 / 50) (by norm_num) (by norm_num))
    fun z hz => (w_mem p ⟨by linarith [hz.1], by linarith [hz.2]⟩).1
  have g₄ := le_integral_of_le (M := 1) (by norm_num)
    (cont_sub (p := p) (lo := 49 / 50) (hi := 34 / 25) (by norm_num) (by norm_num))
    fun z hz => (w_one_high ⟨by linarith [hz.1], by linarith [hz.2]⟩ le_rfl
      (cert_high₂ z hz)).ge
  have g₅ := le_integral_of_le (M := 0) (by norm_num)
    (cont_sub (p := p) (lo := 34 / 25) (hi := 87 / 50) (by norm_num) (by norm_num))
    fun z hz => (w_mem p ⟨by linarith [hz.1], by linarith [hz.2]⟩).1
  have g₆ := le_integral_of_le (M := 1) (by norm_num)
    (cont_sub (p := p) (lo := 87 / 50) (hi := 2) (by norm_num) le_rfl)
    fun z hz => (w_one_high ⟨by linarith [hz.1], hz.2⟩ le_rfl (cert_high₃ z hz)).ge
  linarith

theorem exists_unit_rise : ∃ p ∈ Ioo (999995 / 1000000 : ℝ) (1000005 / 1000000),
    ∫ z in (0 : ℝ)..2, w p z = 1 := by
  obtain ⟨p, hp, e⟩ := coefficients.exists_rise zero_le_two
    (by norm_num : (999995 / 1000000 : ℝ) ≤ 1000005 / 1000000) (rise_low.trans (by norm_num))
    ((by norm_num : (1 : ℝ) ≤ 26 / 25).trans rise_high)
  refine ⟨p, ⟨lt_of_le_of_ne hp.1 fun h => ?_, lt_of_le_of_ne hp.2 fun h => ?_⟩, e⟩
  · have := rise_low
    rw [← h] at e
    simp only [w] at this
    linarith
  · have := rise_high
    rw [h] at e
    simp only [w] at this
    linarith

/-! ## Stops at six points -/

theorem lower_at {z : ℝ} (hz : 0 ≤ z) (hQ : 0 < Q (1000005 / 1000000) z) :
    1000005 / 1000000 < threshold (A z) (B z) :=
  lt_threshold hz (by norm_num) hQ

theorem upper_at {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) (hQ : Q (9999949 / 10000000) z < 0) :
    upper (A z) (B z) (C z) < 999995 / 1000000 := by
  have t := threshold_lt hz.1 (by norm_num) hQ
  linarith [gap hz]

/-- The stop points. -/
def x (k : ℕ) : ℝ := [1 / 10, 7 / 20, 3 / 4, 23 / 20, 31 / 20, 19 / 10].getD k 0

theorem lower_count {p : ℝ} (hp : p ∈ Icc (999995 / 1000000 : ℝ) (1000005 / 1000000)) :
    (11 : ℕ∞) ≤ (pieces (fun z => Regime.ofSlope (w p z)) 0 2).encard := by
  have q₁ : 0 < Q (1000005 / 1000000) (1 / 10) := by norm_num [Q, N, P, P']
  have t₁ := lower_at (z := 1 / 10) (by norm_num) q₁
  have l₁ : ∀ᶠ z in 𝓝 (1 / 10), w p z = 0 := coefficients.eventually_lower (p := p)
    ⟨by norm_num, by norm_num⟩ (by linarith [hp.2])
  have q₂ : Q (9999949 / 10000000) (7 / 20) < 0 := by norm_num [Q, N, P, P']
  have t₂ := upper_at (z := 7 / 20) ⟨by norm_num, by norm_num⟩ q₂
  have l₂ : ∀ᶠ z in 𝓝 (7 / 20), w p z = 1 := coefficients.eventually_upper (p := p)
    ⟨by norm_num, by norm_num⟩ (by linarith [hp.1])
  have q₃ : 0 < Q (1000005 / 1000000) (3 / 4) := by norm_num [Q, N, P, P']
  have t₃ := lower_at (z := 3 / 4) (by norm_num) q₃
  have l₃ : ∀ᶠ z in 𝓝 (3 / 4), w p z = 0 := coefficients.eventually_lower (p := p)
    ⟨by norm_num, by norm_num⟩ (by linarith [hp.2])
  have q₄ : Q (9999949 / 10000000) (23 / 20) < 0 := by norm_num [Q, N, P, P']
  have t₄ := upper_at (z := 23 / 20) ⟨by norm_num, by norm_num⟩ q₄
  have l₄ : ∀ᶠ z in 𝓝 (23 / 20), w p z = 1 := coefficients.eventually_upper (p := p)
    ⟨by norm_num, by norm_num⟩ (by linarith [hp.1])
  have q₅ : 0 < Q (1000005 / 1000000) (31 / 20) := by norm_num [Q, N, P, P']
  have t₅ := lower_at (z := 31 / 20) (by norm_num) q₅
  have l₅ : ∀ᶠ z in 𝓝 (31 / 20), w p z = 0 := coefficients.eventually_lower (p := p)
    ⟨by norm_num, by norm_num⟩ (by linarith [hp.2])
  have q₆ : Q (9999949 / 10000000) (19 / 10) < 0 := by norm_num [Q, N, P, P']
  have t₆ := upper_at (z := 19 / 10) ⟨by norm_num, by norm_num⟩ q₆
  have l₆ : ∀ᶠ z in 𝓝 (19 / 10), w p z = 1 := coefficients.eventually_upper (p := p)
    ⟨by norm_num, by norm_num⟩ (by linarith [hp.1])
  have s₁ : w p (1 / 10) = 0 := l₁.self_of_nhds
  have s₂ : w p (7 / 20) = 1 := l₂.self_of_nhds
  have s₃ : w p (3 / 4) = 0 := l₃.self_of_nhds
  have s₄ : w p (23 / 20) = 1 := l₄.self_of_nhds
  have s₅ : w p (31 / 20) = 0 := l₅.self_of_nhds
  have s₆ : w p (19 / 10) = 1 := l₆.self_of_nhds
  have h := le_encard_pieces_stops (z₀ := 0) (z₁ := 2) (w := w p) 6 x (w_continuousOn p)
    (fun k hk => by
      have : k < 5 := by omega
      interval_cases k <;> norm_num [x])
    (fun k hk => by interval_cases k <;> simp only [x, List.getD_cons_zero,
      List.getD_cons_succ] <;> exact ⟨by norm_num, by norm_num⟩)
    (fun k hk => by interval_cases k <;> simp only [x, List.getD_cons_zero,
      List.getD_cons_succ, s₁, s₂, s₃, s₄, s₅, s₆] <;> norm_num)
    (fun k hk => by
      interval_cases k <;> simp only [x, List.getD_cons_zero, List.getD_cons_succ]
      · exact l₁.mono fun z hz => by rw [hz, s₁]
      · exact l₂.mono fun z hz => by rw [hz, s₂]
      · exact l₃.mono fun z hz => by rw [hz, s₃]
      · exact l₄.mono fun z hz => by rw [hz, s₄]
      · exact l₅.mono fun z hz => by rw [hz, s₅]
      · exact l₆.mono fun z hz => by rw [hz, s₆])
    (fun k hk => by
      have : k < 5 := by omega
      interval_cases k <;> simp only [x, List.getD_cons_zero, List.getD_cons_succ, s₁, s₂, s₃,
        s₄, s₅, s₆] <;> norm_num)
  exact le_trans (by norm_num) h

theorem upper_count (p : ℝ) : (pieces (fun z => Regime.ofSlope (w p z)) 0 2).encard ≤ 11 := by
  have h := oblique_pieces_le α β a b c (z₀ := 0) (z₁ := 2) (p := p)
    (fun i z hz => mass_pos i hz.1) fun z hz => by
      have := elliptic hz.1
      rw [A_eq, B_eq, C_eq] at this
      exact ⟨this.pos, this.det⟩
  simp only [w]
  rw [A_eq, B_eq, C_eq]
  exact h.trans (by norm_num)

end Eleven

/-- X6: eleven pieces at three cells. Masses `z + 1/100`, `z + 31/50`, `z + 541/50`, cell forms
`K² dz² + 2K dⱼ dz dy + (1 + dⱼ²) dy²`, `K = 10¹¹`. Some momentum in
`(999995/10⁶, 1000005/10⁶)` has unit rise over `[0, 2]`, and for every momentum in the closed
bracket the calibrated slope has exactly eleven pieces. -/
theorem eleven_pieces :
    let K : ℝ := 10 ^ 11
    let d₁ : ℝ := 11157136333 / 65941000000
    let d₂ : ℝ := 12512489987 / 15555000000
    let d₃ : ℝ := 2074505417773 / 275655000000
    let A : ℝ → ℝ := fun z => K ^ 2 / (z + 1 / 100) + K ^ 2 / (z + 31 / 50) + K ^ 2 / (z + 541 / 50)
    let B : ℝ → ℝ := fun z =>
      K * d₁ / (z + 1 / 100) + K * d₂ / (z + 31 / 50) + K * d₃ / (z + 541 / 50)
    let C : ℝ → ℝ := fun z => (1 + d₁ ^ 2) / (z + 1 / 100) + (1 + d₂ ^ 2) / (z + 31 / 50) +
      (1 + d₃ ^ 2) / (z + 541 / 50)
    (∃ p ∈ Ioo (999995 / 1000000 : ℝ) (1000005 / 1000000),
        ∫ z in (0 : ℝ)..2, clampSlope (A z) (B z) (C z) p = 1) ∧
      ∀ p ∈ Icc (999995 / 1000000 : ℝ) (1000005 / 1000000),
        (pieces (fun z => Regime.ofSlope (clampSlope (A z) (B z) (C z) p)) 0 2).encard = 11 := by
  intro K d₁ d₂ d₃ A' B' C'
  exact ⟨Eleven.exists_unit_rise, fun p hp =>
    le_antisymm (Eleven.upper_count p) (Eleven.lower_count hp)⟩

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.ObliqueCount
