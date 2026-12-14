import Mhd.Frontiers.RankOneKypLowerCertificates

/-! Shared estimates for the effective frequency and rotation cutoffs. -/

namespace Mhd.RankOneKypTailBounds

open RankOneKypLowerCertificates ReducedPoint

noncomputable section

/-- The scalar outer conditions needed for the two tail exclusions. -/
structure OuterFeasible (p : ReducedPoint) : Prop where
  W_pos : 0 < p.W
  rho_one_le : 1 ≤ p.ρ
  rho_lt : p.ρ < 7 / 5
  x_bound : |p.x| ≤ 3 / 4
  z_bound : |p.z| ≤ 3 / 4
  w_bound : |p.w| ≤ 3 / 4
  y_bound : |p.y| ≤ 3 / 4
  rotation_nonneg : 0 ≤ p.rotationGap
  diag_one : p.DiagonalFeasible 1
  diag_rho : p.DiagonalFeasible p.ρ
  det14_one : 0 ≤ p.det14 1
  det23_one : 0 ≤ p.det23 1
  det14_rho : 0 ≤ p.det14 p.ρ
  det23_rho : 0 ≤ p.det23 p.ρ

variable (p : ReducedPoint)

def a := p.A / p.W
def b := p.B / p.W
def t := 1 / p.W
def Z := p.W * p.z
def P := p.W * p.w
def T := p.W * p.y
def X := p.W * p.x
def α := p.A * p.x
def β := -(p.B * p.y)
def δ := 7 / 5 - p.ρ
def R₁ := b p * Z p - a p * P p + T p
def R₂ := a p * Z p - b p * P p - X p

private def rotationSign (v : ℝ) : ℝ := if v < 0 then -1 else 1

private theorem rotationSign_cases (v : ℝ) : rotationSign v = -1 ∨ rotationSign v = 1 := by
  unfold rotationSign
  split <;> simp

private theorem rotationSign_mul_self (v : ℝ) : rotationSign v * v = |v| := by
  by_cases hv : v < 0
  · simp [rotationSign, hv, abs_of_neg hv]
  · simp [rotationSign, hv, abs_of_nonneg (le_of_not_gt hv)]

/-- Conjugate by the diagonal signs that make the two rotations nonnegative. -/
def signFold : ReducedPoint :=
  let σ := rotationSign p.A
  let τ := rotationSign p.B
  ⟨σ * p.x, p.z, σ * τ * p.w, τ * p.y, σ * p.A, τ * p.B, p.W, p.ρ⟩

@[simp] theorem signFold_W : (signFold p).W = p.W := rfl
@[simp] theorem signFold_rho : (signFold p).ρ = p.ρ := rfl
@[simp] theorem signFold_cost : (signFold p).cost = p.cost := rfl
@[simp] theorem signFold_A : (signFold p).A = |p.A| := rotationSign_mul_self _
@[simp] theorem signFold_B : (signFold p).B = |p.B| := rotationSign_mul_self _

private theorem rotationSign_abs (v : ℝ) : |rotationSign v| = 1 := by
  rcases rotationSign_cases v with h | h <;> simp [h]

@[simp] theorem signFold_diagonal (r : ℝ) :
    (signFold p).DiagonalFeasible r ↔ p.DiagonalFeasible r := by
  rcases rotationSign_cases p.A with hA | hA <;> rcases rotationSign_cases p.B with hB | hB <;>
    simp [signFold, DiagonalFeasible, p1, p2, p3, p4, hA, hB]

@[simp] theorem signFold_det14 (r : ℝ) : (signFold p).det14 r = p.det14 r := by
  rcases rotationSign_cases p.A with hA | hA <;> rcases rotationSign_cases p.B with hB | hB <;>
    dsimp [signFold, det14, p1, p4, p14] <;> rw [hA, hB] <;> ring

@[simp] theorem signFold_det23 (r : ℝ) : (signFold p).det23 r = p.det23 r := by
  rcases rotationSign_cases p.A with hA | hA <;> rcases rotationSign_cases p.B with hB | hB <;>
    dsimp [signFold, det23, p2, p3, p23] <;> rw [hA, hB] <;> ring

@[simp] theorem signFold_rotationGap : (signFold p).rotationGap = p.rotationGap := by
  simp [rotationGap, sq_abs]

namespace OuterFeasible

variable {p} (h : OuterFeasible p)
include h

theorem rho_pos : 0 < p.ρ := lt_of_lt_of_le zero_lt_one h.rho_one_le
theorem t_pos : 0 < t p := one_div_pos.mpr h.W_pos
theorem δ_pos : 0 < δ p := sub_pos.mpr h.rho_lt

theorem fold_feasible : OuterFeasible (signFold p) := by
  refine ⟨h.W_pos, h.rho_one_le, h.rho_lt, ?_, h.z_bound, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [signFold, abs_mul, rotationSign_abs] using h.x_bound
  · simpa [signFold, abs_mul, rotationSign_abs] using h.w_bound
  · simpa [signFold, abs_mul, rotationSign_abs] using h.y_bound
  · simpa using h.rotation_nonneg
  · simpa using h.diag_one
  · simpa using h.diag_rho
  · simpa using h.det14_one
  · simpa using h.det23_one
  · simpa using h.det14_rho
  · simpa using h.det23_rho

theorem top_diagonal_sum :
    2 + 15 / 4 * (p.z ^ 2 + p.w ^ 2) ≤ 4 * Z p := by
  obtain ⟨d₁, d₂, _, _⟩ := h.diag_one
  dsimp [Z, p1, p2] at *
  linarith only [d₁, d₂]

theorem bottom_diagonal_sum :
    4 * p.ρ * Z p ≤ 14 / 5 - 2 * (15 / 4) * p.y ^ 2 := by
  obtain ⟨_, _, d₃, d₄⟩ := h.diag_rho
  dsimp [Z, p3, p4] at *
  linarith only [d₃, d₄]

theorem Z_lower : 1 / 2 ≤ Z p := by
  linarith only [h.top_diagonal_sum, sq_nonneg p.z, sq_nonneg p.w]

theorem Z_upper_scaled : p.ρ * Z p ≤ 7 / 10 := by
  linarith only [h.bottom_diagonal_sum, sq_nonneg p.y]

theorem Z_upper : Z p ≤ 7 / 10 := by
  have hn : 0 ≤ Z p := by linarith only [h.Z_lower]
  simpa only [one_mul] using
    (mul_le_mul_of_nonneg_right h.rho_one_le hn).trans h.Z_upper_scaled

theorem z_pos : 0 < p.z := by
  have hZ : 0 < Z p := by linarith only [h.Z_lower]
  exact pos_of_mul_pos_right hZ h.W_pos.le

theorem W_lower : 2 / 3 ≤ p.W := by
  have hz := le_abs_self p.z |>.trans h.z_bound
  have hm := mul_le_mul_of_nonneg_left hz h.W_pos.le
  have hZ := h.Z_lower
  dsimp [Z] at hZ
  linarith only [hZ, hm]

theorem α_lower : 1 / 4 ≤ α p := by
  have d₂ := h.diag_one.2.1
  dsimp [p2, α] at *
  linarith only [d₂, sq_nonneg p.w]

theorem α_le_Z_sub : α p ≤ Z p - 1 / 4 := by
  have d₁ := h.diag_one.1
  dsimp [p1, α, Z] at *
  linarith only [d₁, sq_nonneg p.z]

theorem α_upper : α p ≤ 9 / 20 := by
  linarith only [h.α_le_Z_sub, h.Z_upper]

theorem β_lower : 3 / 20 ≤ β p := by
  have d₃ := h.diag_one.2.2.1
  have hz := h.Z_lower
  dsimp [p3, β, Z] at *
  linarith only [d₃, hz, sq_nonneg p.y]

theorem β_upper : β p ≤ 7 / 20 := by
  have d₄ := h.diag_one.2.2.2
  dsimp [p4, β] at *
  linarith only [d₄, sq_nonneg p.y]

theorem fold_A_pos : 0 < (signFold p).A := by
  rw [signFold_A, abs_pos]
  intro hA
  have ha := h.α_lower
  norm_num [α, hA] at ha

theorem fold_B_pos : 0 < (signFold p).B := by
  rw [signFold_B, abs_pos]
  intro hB
  have hb := h.β_lower
  norm_num [β, hB] at hb

theorem a_pos (hA : 0 < p.A) : 0 < a p := div_pos hA h.W_pos
theorem b_pos (hB : 0 < p.B) : 0 < b p := div_pos hB h.W_pos

theorem x_pos (hA : 0 < p.A) : 0 < p.x := by
  have ha : 0 < α p := by linarith only [h.α_lower]
  exact pos_of_mul_pos_right ha hA.le

theorem y_neg (hB : 0 < p.B) : p.y < 0 := by
  have hb : 0 < β p := by linarith only [h.β_lower]
  have hy : p.B * p.y < 0 := neg_pos.mp hb
  exact neg_of_mul_neg_right hy hB.le

theorem α_eq_aX : α p = a p * X p := by
  dsimp [α, a, X]
  field_simp [h.W_pos.ne']

theorem β_eq_neg_bT : β p = -(b p * T p) := by
  dsimp [β, b, T]
  field_simp [h.W_pos.ne']

theorem z_eq_tZ : p.z = t p * Z p := by
  dsimp [t, Z]
  field_simp [h.W_pos.ne']

theorem w_eq_tP : p.w = t p * P p := by
  dsimp [t, P]
  field_simp [h.W_pos.ne']

theorem y_eq_tT : p.y = t p * T p := by
  dsimp [t, T]
  field_simp [h.W_pos.ne']

theorem scaled_top_diagonal_sum :
    2 + 15 / 4 * t p ^ 2 * (Z p ^ 2 + P p ^ 2) ≤ 4 * Z p := by
  have hd := h.top_diagonal_sum
  rw [h.z_eq_tZ, h.w_eq_tP] at hd
  linarith only [hd]

theorem scaled_bottom_diagonal_sum :
    4 * p.ρ * Z p ≤ 14 / 5 - 2 * (15 / 4) * t p ^ 2 * T p ^ 2 := by
  have hd := h.bottom_diagonal_sum
  rw [h.y_eq_tT] at hd
  linarith only [hd]

theorem p14_eq : p.p14 1 = 2 * R₁ p - 15 / 4 * t p ^ 2 * Z p * T p := by
  dsimp [p14, R₁, a, b, t, Z, P, T]
  field_simp [h.W_pos.ne']

theorem p23_eq : p.p23 1 = 2 * R₂ p - 15 / 4 * t p ^ 2 * P p * T p := by
  dsimp [p23, R₂, a, b, t, Z, P, T, X]
  field_simp [h.W_pos.ne']

theorem δ_lower_unscaled :
    15 / 8 * (p.ρ * (p.z ^ 2 + p.w ^ 2) + 2 * p.y ^ 2) ≤ δ p := by
  have hm := mul_le_mul_of_nonneg_left h.top_diagonal_sum h.rho_pos.le
  dsimp [δ]
  linarith only [hm, h.bottom_diagonal_sum]

theorem δ_lower :
    15 / 8 * t p ^ 2 * (p.ρ * (Z p ^ 2 + P p ^ 2) + 2 * T p ^ 2) ≤ δ p := by
  have hg := h.δ_lower_unscaled
  rw [h.z_eq_tZ, h.w_eq_tP, h.y_eq_tT] at hg
  linarith only [hg]

omit h in
theorem cost_eq : p.cost = 160 * p.W ^ 2 * p.ρ * δ p := by
  dsimp [cost, δ]
  ring

theorem cost_mul_t_sq : p.cost * t p ^ 2 = 160 * p.ρ * δ p := by
  rw [cost_eq (p := p)]
  dsimp [t]
  field_simp [h.W_pos.ne']

theorem cost_lower :
    300 * p.ρ * (p.ρ * (Z p ^ 2 + P p ^ 2) + 2 * T p ^ 2) ≤ p.cost := by
  have hρ := h.rho_pos
  have hm := mul_le_mul_of_nonneg_right h.δ_lower_unscaled
    (show 0 ≤ 160 * p.W ^ 2 * p.ρ from by positivity)
  rw [cost_eq (p := p)]
  dsimp [Z, P, T]
  linarith only [hm]

theorem δ_upper (hJ : p.cost ≤ 231) : δ p ≤ 231 / 160 * t p ^ 2 := by
  have hm := mul_le_mul_of_nonneg_right hJ (sq_nonneg (t p))
  rw [h.cost_mul_t_sq] at hm
  have hρδ := mul_le_mul_of_nonneg_right h.rho_one_le h.δ_pos.le
  linarith only [hm, hρδ]

theorem Z_error (hJ : p.cost ≤ 231) : Z p - 1 / 2 ≤ 231 / 320 * t p ^ 2 := by
  have hz := h.Z_upper_scaled
  have hm := mul_le_mul_of_nonneg_right h.rho_one_le (show 0 ≤ Z p - 1 / 2 by
    linarith only [h.Z_lower])
  have hδ := h.δ_upper hJ
  dsimp [δ] at hδ
  linarith only [hz, hm, hδ]

theorem scaled_cost_bound :
    300 * (Z p ^ 2 + P p ^ 2 + 2 * T p ^ 2) ≤ p.cost := by
  have hs := add_nonneg (sq_nonneg (Z p)) (sq_nonneg (P p))
  have hρs := mul_le_mul_of_nonneg_right h.rho_one_le hs
  have hρ := h.rho_pos
  have hρsT := mul_le_mul_of_nonneg_right h.rho_one_le
    (show 0 ≤ p.ρ * (Z p ^ 2 + P p ^ 2) + 2 * T p ^ 2 by positivity)
  linarith only [h.cost_lower, hρs, hρsT]

theorem scaled_sq_bound (hJ : p.cost ≤ 231) :
    Z p ^ 2 + P p ^ 2 + 2 * T p ^ 2 ≤ 77 / 100 := by
  linarith only [h.scaled_cost_bound, hJ]

theorem transverse_sq_bound (hJ : p.cost ≤ 231) :
    P p ^ 2 + 2 * T p ^ 2 ≤ 13 / 25 := by
  have hz := mul_nonneg (sub_nonneg.mpr h.Z_lower)
    (show 0 ≤ Z p + 1 / 2 by linarith only [h.Z_lower])
  linarith only [h.scaled_sq_bound hJ, hz]

theorem P_lt (hJ : p.cost ≤ 231) : |P p| < 3 / 4 := by
  rw [abs_lt]
  constructor <;> nlinarith only [h.transverse_sq_bound hJ, sq_nonneg (T p),
    sq_nonneg (P p - 3 / 4), sq_nonneg (P p + 3 / 4)]

theorem T_lt (hJ : p.cost ≤ 231) : |T p| < 3 / 4 := by
  rw [abs_lt]
  constructor <;> nlinarith only [h.transverse_sq_bound hJ, sq_nonneg (P p),
    sq_nonneg (T p - 3 / 4), sq_nonneg (T p + 3 / 4)]

theorem P_bound (hJ : p.cost ≤ 231) : |P p| ≤ 3 / 4 := (h.P_lt hJ).le

theorem T_bound (hJ : p.cost ≤ 231) : |T p| ≤ 3 / 4 := (h.T_lt hJ).le

theorem Z_bound : |Z p| ≤ 3 / 4 := by
  rw [abs_of_pos (show 0 < Z p by linarith only [h.Z_lower])]
  linarith only [h.Z_upper]

theorem α_error (hJ : p.cost ≤ 231) : α p ≤ 1 / 4 + t p ^ 2 := by
  linarith only [h.α_le_Z_sub, h.Z_error hJ, sq_nonneg (t p)]

theorem β_error (hJ : p.cost ≤ 231) : |β p - 1 / 4| ≤ t p ^ 2 := by
  have d₃ := h.diag_rho.2.2.1
  have d₄ := h.diag_rho.2.2.2
  have hz := mul_le_mul_of_nonneg_left h.Z_lower h.rho_pos.le
  dsimp [p3] at d₃
  dsimp [p4] at d₄
  dsimp [Z] at hz
  have hu : p.ρ * (β p - 1 / 4) ≤ δ p / 4 := by
    dsimp [δ, β]
    linarith only [d₄, sq_nonneg p.y]
  have hl : p.ρ * (1 / 4 - β p) ≤ δ p / 4 := by
    dsimp [δ, β]
    linarith only [d₃, sq_nonneg p.y, hz]
  have hρt := mul_le_mul_of_nonneg_right h.rho_one_le (sq_nonneg (t p))
  rw [abs_le]
  constructor
  · have hm : p.ρ * (1 / 4 - β p) ≤ p.ρ * t p ^ 2 := by
      linarith only [hl, h.δ_upper hJ, hρt, sq_nonneg (t p)]
    have := le_of_mul_le_mul_left hm h.rho_pos
    linarith only [this]
  · apply le_of_mul_le_mul_left _ h.rho_pos
    linarith only [hu, h.δ_upper hJ, hρt, sq_nonneg (t p)]

omit h in
theorem trace_eq (r : ℝ) :
    p.p1 r + p.p2 r + p.p3 r + p.p4 r =
      4 / 5 - 15 / 4 * (p.z ^ 2 + p.w ^ 2 + 2 * p.y ^ 2) := by
  dsimp [p1, p2, p3, p4]
  ring

omit h in
theorem trace_le (r : ℝ) : p.p1 r + p.p2 r + p.p3 r + p.p4 r ≤ 4 / 5 := by
  linarith only [trace_eq (p := p) r, sq_nonneg p.z, sq_nonneg p.w, sq_nonneg p.y]

omit h in
theorem diagonal_upper {r : ℝ} (hr : p.DiagonalFeasible r) :
    p.p1 r ≤ 4 / 5 ∧ p.p2 r ≤ 4 / 5 ∧ p.p3 r ≤ 4 / 5 ∧ p.p4 r ≤ 4 / 5 := by
  obtain ⟨d₁, d₂, d₃, d₄⟩ := hr
  exact ⟨by linarith only [trace_le (p := p) r, d₂, d₃, d₄],
    by linarith only [trace_le (p := p) r, d₁, d₃, d₄],
    by linarith only [trace_le (p := p) r, d₁, d₂, d₄],
    by linarith only [trace_le (p := p) r, d₁, d₂, d₃]⟩

theorem p23_abs : |p.p23 1| ≤ 2 / 5 := by
  have hs : p.p2 1 + p.p3 1 ≤ 4 / 5 := by
    linarith only [trace_le (p := p) 1, h.diag_one.1, h.diag_one.2.2.2]
  have hdet := h.det23_one
  dsimp [det23] at hdet
  have hm := mul_nonneg (sub_nonneg.mpr hs)
    (show 0 ≤ 4 / 5 + (p.p2 1 + p.p3 1) by
      linarith only [h.diag_one.2.1, h.diag_one.2.2.1])
  rw [abs_le]
  constructor <;> nlinarith only [hdet, hm, sq_nonneg (p.p2 1 - p.p3 1),
    sq_nonneg (p.p23 1 - 2 / 5), sq_nonneg (p.p23 1 + 2 / 5)]

theorem top_one_bound :
    p.p1 1 + p.p2 1 ≤ 4 * Z p - 2 ∧ 4 * Z p - 2 ≤ 2 * δ p / p.ρ := by
  constructor
  · dsimp [p1, p2, Z]
    linarith only [sq_nonneg p.z, sq_nonneg p.w]
  · apply (le_div_iff₀ h.rho_pos).mpr
    dsimp [δ]
    linarith only [h.Z_upper_scaled]

theorem p14_sq_le :
    p.p14 1 ^ 2 ≤ p.p1 1 * p.p4 1 ∧ p.p1 1 * p.p4 1 ≤ (4 / 5) * (2 * δ p / p.ρ) := by
  obtain ⟨d₁, d₂, _, _⟩ := h.diag_one
  refine ⟨sub_nonneg.mp h.det14_one, ?_⟩
  have hu : p.p1 1 ≤ 2 * δ p / p.ρ := by
    linarith only [h.top_one_bound.1, h.top_one_bound.2, d₂]
  have hd := (diagonal_upper h.diag_one).2.2.2
  linarith only [mul_le_mul_of_nonneg_left hd d₁, hu]

theorem p23_sq_le :
    p.p23 1 ^ 2 ≤ p.p2 1 * p.p3 1 ∧ p.p2 1 * p.p3 1 ≤ (4 / 5) * (2 * δ p / p.ρ) := by
  obtain ⟨d₁, d₂, _, _⟩ := h.diag_one
  refine ⟨sub_nonneg.mp h.det23_one, ?_⟩
  have hu : p.p2 1 ≤ 2 * δ p / p.ρ := by
    linarith only [h.top_one_bound.1, h.top_one_bound.2, d₁]
  have hd := (diagonal_upper h.diag_one).2.2.1
  linarith only [mul_le_mul_of_nonneg_left hd d₂, hu]

private theorem offdiag_sq_le {v : ℝ} (hJ : p.cost ≤ 231)
    (hv : v ^ 2 ≤ (4 / 5) * (2 * δ p / p.ρ)) :
    v ^ 2 ≤ 231 / 100 * t p ^ 2 := by
  have hdiv : 2 * δ p / p.ρ ≤ 2 * δ p := by
    apply (div_le_iff₀ h.rho_pos).mpr
    have hm := mul_le_mul_of_nonneg_left h.rho_one_le (mul_nonneg zero_le_two h.δ_pos.le)
    linarith only [hm]
  linarith only [hv, hdiv, h.δ_upper hJ]

theorem p14_sq_bound (hJ : p.cost ≤ 231) : p.p14 1 ^ 2 ≤ 231 / 100 * t p ^ 2 :=
  h.offdiag_sq_le hJ (h.p14_sq_le.1.trans h.p14_sq_le.2)

theorem p23_sq_bound (hJ : p.cost ≤ 231) : p.p23 1 ^ 2 ≤ 231 / 100 * t p ^ 2 :=
  h.offdiag_sq_le hJ (h.p23_sq_le.1.trans h.p23_sq_le.2)

omit h in
private theorem abs_le_of_small_sq {v t : ℝ} (ht : 0 ≤ t)
    (hv : v ^ 2 ≤ 231 / 100 * t ^ 2) : |v| ≤ 8 / 5 * t := by
  rw [abs_le]
  apply abs_le_of_sq_le_sq' _ (by positivity)
  nlinarith only [hv, sq_nonneg t]

theorem p14_abs_bound (hJ : p.cost ≤ 231) : |p.p14 1| ≤ 8 / 5 * t p :=
  abs_le_of_small_sq h.t_pos.le (h.p14_sq_bound hJ)

theorem p23_abs_bound (hJ : p.cost ≤ 231) : |p.p23 1| ≤ 8 / 5 * t p :=
  abs_le_of_small_sq h.t_pos.le (h.p23_sq_bound hJ)

omit h in
private theorem residual_estimate {v r u s t : ℝ}
    (hv : v = 2 * r - 15 / 4 * t ^ 2 * u * s) (hv' : |v| ≤ 8 / 5 * t)
    (hu : |u| ≤ 3 / 4) (hs : |s| ≤ 3 / 4) :
    |r| ≤ 4 / 5 * t + 135 / 128 * t ^ 2 := by
  have he : 2 * r = v + 15 / 4 * t ^ 2 * u * s := by linarith only [hv]
  have habs := abs_add_le v (15 / 4 * t ^ 2 * u * s)
  rw [← he, abs_mul, abs_of_nonneg zero_le_two] at habs
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 15 / 4 * t ^ 2 by positivity)] at habs
  have hmul := mul_le_mul hu hs (abs_nonneg _) (show 0 ≤ (3 / 4 : ℝ) by norm_num)
  have hpen := mul_le_mul_of_nonneg_left hmul
    (show 0 ≤ 15 / 4 * t ^ 2 by positivity)
  linarith only [habs, hpen, hv']

theorem R₁_estimate (hJ : p.cost ≤ 231) :
    |R₁ p| ≤ 4 / 5 * t p + 135 / 128 * t p ^ 2 :=
  residual_estimate h.p14_eq (h.p14_abs_bound hJ) h.Z_bound (h.T_bound hJ)

theorem R₂_estimate (hJ : p.cost ≤ 231) :
    |R₂ p| ≤ 4 / 5 * t p + 135 / 128 * t p ^ 2 :=
  residual_estimate h.p23_eq (h.p23_abs_bound hJ) (h.P_bound hJ) (h.T_bound hJ)

omit h in
private theorem residual_tenth {r t : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ 1 / 10)
    (hr : |r| ≤ 4 / 5 * t + 135 / 128 * t ^ 2) : |r| ≤ 1159 / 1280 * t := by
  have hm := mul_le_mul_of_nonneg_right ht ht₀
  linarith only [hm, hr]

theorem R₁_tenth (hJ : p.cost ≤ 231) (ht : t p ≤ 1 / 10) :
    |R₁ p| ≤ 1159 / 1280 * t p :=
  residual_tenth h.t_pos.le ht (h.R₁_estimate hJ)

theorem R₂_tenth (hJ : p.cost ≤ 231) (ht : t p ≤ 1 / 10) :
    |R₂ p| ≤ 1159 / 1280 * t p :=
  residual_tenth h.t_pos.le ht (h.R₂_estimate hJ)

theorem R₁_lt (hJ : p.cost ≤ 231) (ht : t p ≤ 1 / 10) : |R₁ p| < t p := by
  linarith only [h.R₁_tenth hJ ht, h.t_pos]

theorem R₂_lt (hJ : p.cost ≤ 231) (ht : t p ≤ 1 / 10) : |R₂ p| < t p := by
  linarith only [h.R₂_tenth hJ ht, h.t_pos]

theorem R₁_bound (hJ : p.cost ≤ 231) (ht : t p ≤ 1 / 10) : |R₁ p| ≤ t p :=
  (h.R₁_lt hJ ht).le

theorem R₂_bound (hJ : p.cost ≤ 231) (ht : t p ≤ 1 / 10) : |R₂ p| ≤ t p :=
  (h.R₂_lt hJ ht).le

theorem rotation_gap :
    35 * (a p ^ 2 - b p ^ 2) ^ 2 ≤ 2 * (a p ^ 2 + b p ^ 2) + 1 := by
  have he : p.rotationGap / p.W ^ 4 =
      1 + 2 * (a p ^ 2 + b p ^ 2) - 35 * (a p ^ 2 - b p ^ 2) ^ 2 := by
    dsimp [rotationGap, a, b]
    field_simp [h.W_pos.ne']
  have hn := div_nonneg h.rotation_nonneg (pow_nonneg h.W_pos.le 4)
  rw [he] at hn
  linarith only [hn]

theorem rotation_gap_sum :
    35 * |a p - b p| ^ 2 * (a p + b p) ^ 2 ≤
      (a p + b p) ^ 2 + |a p - b p| ^ 2 + 1 := by
  rw [sq_abs]
  linarith only [h.rotation_gap]

theorem rotation_diff (hA : 0 < p.A) (hB : 0 < p.B) : |a p - b p| < 1 / 2 := by
  let d := |a p - b p|
  let s := a p + b p
  have hd₀ : 0 ≤ d := abs_nonneg _
  have hs₀ : 0 < s := add_pos (h.a_pos hA) (h.b_pos hB)
  have hds : d ≤ s := by
    apply abs_le.mpr
    constructor <;> linarith only [h.a_pos hA, h.b_pos hB]
  change d < 1 / 2
  by_contra! hd
  have hd₂ : 1 / 4 ≤ d ^ 2 := by
    nlinarith only [hd, mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ d + 1 / 2 by positivity)]
  have hs₂ : 1 / 4 ≤ s ^ 2 := by
    nlinarith only [hd, hds, mul_nonneg (show 0 ≤ s - 1 / 2 by linarith)
      (show 0 ≤ s + 1 / 2 by positivity)]
  have hds₂ : d ^ 2 ≤ s ^ 2 := by gcongr
  have hprod := mul_le_mul_of_nonneg_right hd₂ (sq_nonneg s)
  have hg : 35 * d ^ 2 * s ^ 2 ≤ s ^ 2 + d ^ 2 + 1 := h.rotation_gap_sum
  linarith only [hg, hprod, hds₂, hs₂]

theorem rotation_diff_of_sum (_hA : 0 < p.A) (_hB : 0 < p.B) (hs : 1 ≤ a p + b p) :
    |a p - b p| < 1 / 4 := by
  let d := |a p - b p|
  let s := a p + b p
  have hd₀ : 0 ≤ d := abs_nonneg _
  have hs₂ : 1 ≤ s ^ 2 := by
    have hs₁ : 1 ≤ s := hs
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs₁) (show 0 ≤ s + 1 by linarith)]
  change d < 1 / 4
  by_contra! hd
  have hd₂ : 1 / 16 ≤ d ^ 2 := by
    nlinarith only [hd, mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ d + 1 / 4 by positivity)]
  have hprod := mul_le_mul_of_nonneg_right hd₂ (show 0 ≤ 35 * s ^ 2 - 1 by linarith)
  have hg : 35 * d ^ 2 * s ^ 2 ≤ s ^ 2 + d ^ 2 + 1 := h.rotation_gap_sum
  linarith only [hg, hprod, hs₂]

end OuterFeasible

end

end Mhd.RankOneKypTailBounds
