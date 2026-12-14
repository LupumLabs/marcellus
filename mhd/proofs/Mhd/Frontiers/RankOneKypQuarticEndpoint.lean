import Mhd.Frontiers.RankOneKypQuarticModel

/-! The double zero of the eliminant at the isolated collision root. -/

namespace Mhd.RankOneKypQuartic

open RankOneKypCollisionBase

noncomputable section

def T (r : Root) : ℝ := 16 / 15 * r.W ^ 2

def A₀ (r : Root) : ℝ := (r.A / r.W)^2

def β (r : Root) : ℝ := (r.B / r.W)^2

variable (r : Root)

theorem cost_eq : 60 * T r = r.point.cost := by
  change 60 * (16 / 15 * r.W ^ 2) = 32 * r.W ^ 2 * 1 * (7 - 5 * 1)
  ring

theorem price_bounds : 382 / 100 < T r ∧ T r < 383 / 100 := by
  constructor <;> linarith only [cost_eq r, r.cost_bounds.1, r.cost_bounds.2]

theorem price_pos : 0 < T r := (by norm_num : (0 : ℝ) < 382 / 100).trans (price_bounds r).1

theorem A₀_pos : 0 < A₀ r := pow_pos (div_pos r.A_pos r.W_pos) _

theorem β_pos : 0 < β r := pow_pos (div_pos r.B_pos r.W_pos) _

private theorem T_eq : T r = (4 * r.q - 7)^2 / (20 * (1 - r.p - 2 * r.q)) := by
  have h := cost_eq r
  rw [r.cost_eq] at h
  apply (eq_div_iff (mul_ne_zero (by norm_num) r.radicand_pos.ne')).mpr
  linear_combination 1/3 * (eq_div_iff r.radicand_pos.ne').mp h

private theorem β_eq : β r = (1 - r.p - 2 * r.q) / (4 * r.q) := by
  have hb : r.B / r.W = -r.z / (2 * r.y) := by
    apply (div_eq_div_iff r.W_pos.ne' (mul_ne_zero (by norm_num) r.y_neg.ne)).mpr
    linear_combination 2 * r.B_mul_y + r.W_mul_z
  rw [β, hb, div_pow, neg_sq, mul_pow, r.z_sq, r.y_sq]
  ring

theorem β_bounds : 52 / 100 < β r ∧ β r < 53 / 100 := by
  have h := mul_pos (by norm_num : (0 : ℝ) < 4) r.q_pos
  rw [β_eq, lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> linarith only [r.p_bounds.1, r.p_bounds.2, r.q_bounds.1, r.q_bounds.2]

private def J (p q : ℝ) : ℝ :=
  (4 * q - 7) * (1 - p - 2 * q) + 2 * q * (7 - 4 * q) - 8 * (1 - p - 2 * q) * q

private theorem A₀_eq :
    A₀ r = J r.p r.q ^ 2 / (4 * (7 - 4 * r.q)^2 * r.p * r.q) := by
  have hne := (show 0 < 7 - 4 * r.q by linarith only [r.q_bounds.2]).ne'
  have hn : r.A * r.w * r.z * r.y = (16/75) / 20 * J r.p r.q := by
    rw [r.A_mul_w]
    calc
      _ = r.B * r.y * r.z^2 + r.W * r.z * r.y^2 - 15/8 * r.z^2 * r.y^2 := by ring
      _ = _ := by rw [r.B_mul_y, r.W_mul_z, r.z_sq, r.y_sq]; unfold J; ring
  have he : r.A / r.W = (r.A * r.w * r.z * r.y) / (r.W * r.z * r.w * r.y) := by
    field_simp [r.W_pos.ne', r.z_pos.ne', r.w_pos.ne', r.y_neg.ne]
  rw [A₀, he, hn, r.W_mul_z, div_pow, mul_pow, mul_pow, mul_pow, r.w_sq, r.y_sq]
  field_simp [r.p_pos.ne', r.q_pos.ne', hne]
  ring

theorem benchmark_R₁ : R₁ (A₀ r) (β r) (T r) = 0 := by
  have hne := (show 0 < 7 - 4 * r.q by linarith only [r.q_bounds.2]).ne'
  have he : 400 * r.p * r.q^2 * (1 - r.p - 2*r.q) * R₁ (A₀ r) (β r) (T r) =
      (r.p - 1) * (4*r.q - 7) * curve r.p r.q := by
    rw [A₀_eq, β_eq, T_eq]
    unfold R₁ g
    have hz : 1 - r.p - r.q * 2 ≠ 0 := by rw [mul_comm]; exact r.radicand_pos.ne'
    have hq : 7 - r.q * 4 ≠ 0 := by rw [mul_comm]; exact hne
    field_simp [r.p_pos.ne', r.q_pos.ne', hz, hq]
    unfold J curve
    ring
  rw [r.curve_eq, mul_zero] at he
  have := r.p_pos
  have := r.q_pos
  have := r.radicand_pos
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

/- In z = 1 - p - 2q coordinates, the collision curve C divides the numerator of N. -/
private def E (z q : ℝ) : ℝ :=
  (1372*q - 2401)*z^2 + (-224*q^3 + 588*q^2 - 7203*q)*z -
    128*q^4 + 2968*q^3 - 4802*q^2

private def C (z q : ℝ) : ℝ :=
  (56*q - 98)*z^2 + (168*q^2 - 42*q + 49)*z + 112*q^3 - 212*q^2 + 28*q

private theorem C_zero : C (1 - r.p - 2*r.q) r.q = 0 := by
  have h := r.curve_eq
  unfold curve at h
  unfold C
  linear_combination h

private theorem N_curve {z q : ℝ} (hz : 0 < z) (hq : 0 < q) :
    160 * q^4 * z * N (z / (4*q)) ((4*q-7)^2 / (20*z)) = -C z q * E z q := by
  unfold N
  field_simp
  unfold C E
  ring

theorem benchmark_N : N (β r) (T r) = 0 := by
  have he := N_curve r.radicand_pos r.q_pos
  rw [C_zero r, neg_zero, zero_mul] at he
  rw [β_eq, T_eq]
  have := r.q_pos
  have := r.radicand_pos
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

/- Differentiate the cleared identity in the direction (8z,4q-7), which fixes T. -/
private def dC (z q : ℝ) : ℝ :=
  8*z * (2*(56*q - 98)*z + 168*q^2 - 42*q + 49) +
    (4*q - 7) * (56*z^2 + (336*q - 42)*z + 336*q^2 - 424*q + 28)

private def dE (z q : ℝ) : ℝ :=
  8*z * (2*(1372*q - 2401)*z - 224*q^3 + 588*q^2 - 7203*q) +
    (4*q - 7) * (1372*z^2 + (-672*q^2 + 1176*q - 7203)*z -
      512*q^3 + 8904*q^2 - 9604*q)

private theorem dC_zero : dC (1 - r.p - 2*r.q) r.q = 0 := by
  have h := r.stationary
  unfold curveDp curveDq at h
  unfold dC
  linear_combination h

private theorem NB_curve {z q : ℝ} (hz : 0 < z) (hq : 0 < q) :
    40 * q^3 * z^2 * (4*q + 7) * NB (z / (4*q)) ((4*q-7)^2 / (20*z)) =
      -q * E z q * dC z q - (q * dE z q - 4*(6*q - 7) * E z q) * C z q := by
  unfold NB
  field_simp
  unfold C E dC dE
  ring

theorem benchmark_NB : NB (β r) (T r) = 0 := by
  have he := NB_curve r.radicand_pos r.q_pos
  rw [C_zero r, dC_zero r, mul_zero, mul_zero, sub_zero] at he
  rw [β_eq, T_eq]
  have := r.q_pos
  have := r.radicand_pos
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

theorem benchmark_R₀ : R₀ (A₀ r) (β r) (T r) = 0 :=
  (elimination (β_pos r) (price_pos r) (benchmark_R₁ r)).mpr (benchmark_N r)

theorem benchmark_feasible : Feasible (A₀ r) (β r) (T r) :=
  fun s _ => square_nonneg (price_pos r).ne' (benchmark_R₀ r) (benchmark_R₁ r) s

end
end Mhd.RankOneKypQuartic
