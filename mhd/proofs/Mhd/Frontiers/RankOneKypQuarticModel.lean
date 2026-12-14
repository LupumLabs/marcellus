import Mhd.Frontiers.RankOneKypCollisionBase

/-! Half-line determinant, affine remainder and square-locus elimination. -/

namespace Mhd.RankOneKypQuartic

noncomputable section

def g : ℝ := 7 / 5

def m₁₁ (A B t s : ℝ) : ℝ :=
  g * (A - s)^2 - s - A + t * (s * (A - s + 1)^2 + B * (A - s)^2)

def m₂₂ (B t s : ℝ) : ℝ := g + t * (B + s)

/-- Squared rotations A and B, normalized price t, squared frequency s. -/
def D (A B t s : ℝ) : ℝ :=
  m₁₁ A B t s * m₂₂ B t s - t^2 * B * s * (2 * (A - s) + 1)^2

def Feasible (A B t : ℝ) : Prop := ∀ s : ℝ, 0 ≤ s → 0 ≤ D A B t s

def L (A B t : ℝ) : ℝ := A + B + 1 - g / t

def K (A B t : ℝ) : ℝ := A * B + (-2 * A * g + 4 * B * g - 1) / (2 * t)

def Q (A B t s : ℝ) : ℝ := s^2 - L A B t * s + K A B t

def R₀ (A B t : ℝ) : ℝ :=
  4 * g * (A - B) * (t * A * B + g * B - 1/2) - 1/4

def R₁ (A B t : ℝ) : ℝ :=
  t * ((g - 1) * (1 + 4 * B) - (2 + 4 * g * B) * (A - B)) - 4 * B * g^2

variable {A B t : ℝ}

theorem determinant_zero (A B t : ℝ) :
    D A B t 0 = A * (g + t * B) * (A * (g + t * B) - 1) := by
  unfold D m₁₁ m₂₂
  ring

theorem determinant_self (A B t : ℝ) :
    D A B t A = A * ((t - 2) * (g + t * A) - 2 * t * B) := by
  unfold D m₁₁ m₂₂
  ring

theorem Feasible.two_lt (h : Feasible A B t) (hA : 0 < A) (hB : 0 < B) (ht : 0 < t) :
    2 < t := by
  have hs := h A hA.le
  rw [determinant_self] at hs
  have hp := sub_nonneg.mp (nonneg_of_mul_nonneg_right hs hA)
  have hg : 0 < g := by norm_num [g]
  exact sub_pos.mp (pos_of_mul_pos_left ((by positivity : 0 < 2 * t * B).trans_le hp)
    (by positivity))

theorem decomposition (ht : t ≠ 0) (A B s : ℝ) :
    D A B t s = t^2 * Q A B t s ^ 2 + R₁ A B t * s + R₀ A B t := by
  unfold D m₁₁ m₂₂ Q L K R₁ R₀
  field_simp
  ring

theorem square_nonneg (ht : t ≠ 0) (h₀ : R₀ A B t = 0) (h₁ : R₁ A B t = 0) (s : ℝ) :
    0 ≤ D A B t s := by
  rw [decomposition ht, h₁, h₀, zero_mul, add_zero, add_zero]
  positivity

def N (B t : ℝ) : ℝ :=
  (31360 * t^2 - 153664 * t) * B^4 + (28000 * t^2 - 98784 * t) * B^3 +
  (7280 * t^2 - 15876 * t) * B^2 + (560 * t^2 - 9100 * t + 27440) * B - 2025 * t

def NB (B t : ℝ) : ℝ :=
  4 * (31360 * t^2 - 153664 * t) * B^3 + 3 * (28000 * t^2 - 98784 * t) * B^2 +
  2 * (7280 * t^2 - 15876 * t) * B + (560 * t^2 - 9100 * t + 27440)

theorem reconstruction (hB : 0 < B) (ht : 0 < t) :
    R₁ A B t = 0 ↔ A = B + (20 * B * t - 98 * B + 5 * t) / (5 * t * (14 * B + 5)) := by
  rw [← sub_eq_iff_eq_add', eq_div_iff (by positivity)]
  unfold R₁ g
  constructor <;> intro h
  · linear_combination -25/2 * h
  · linear_combination -2/25 * h

theorem elimination (hB : 0 < B) (ht : 0 < t) (h₁ : R₁ A B t = 0) :
    R₀ A B t = 0 ↔ N B t = 0 := by
  have he : R₀ A B t = N B t / (100 * t * (14 * B + 5)^2) := by
    rw [(reconstruction hB ht).mp h₁]
    unfold R₀ N g
    field_simp
    ring
  rw [he, div_eq_zero_iff]
  exact or_iff_left (by positivity)

/-- Two squares and a strictly positive remainder at price two. -/
theorem lower_endpoint (hB : 0 ≤ B) : N B 2 < 0 := by
  have h : 29 * N B 2 = -2 *
      ((1624 * B^2 + 382 * B - 203)^2 + (700 * B - 9)^2 + 61584 * B^2 + 1232 * B + 17435) := by
    unfold N
    ring
  apply neg_of_mul_neg_right _ (by norm_num : (0 : ℝ) ≤ 29)
  rw [h]
  exact mul_neg_of_neg_of_pos (by norm_num) (by positivity)

theorem interpolation (B t u : ℝ) :
    (u - 2) * N B t = (u - t) * N B 2 + (t - 2) * N B u -
      560 * B * (56 * B^3 + 50 * B^2 + 13 * B + 1) * (t - 2) * (u - t) * (u - 2) := by
  unfold N
  ring

theorem below_endpoint {u : ℝ} (hB : 0 ≤ B) (ht : 2 ≤ t) (hu : t < u) (h : N B u ≤ 0) :
    N B t < 0 := by
  have h₁ := sub_pos.mpr hu
  have h₂ := sub_nonneg.mpr ht
  have h₃ := sub_pos.mpr (ht.trans_lt hu)
  apply neg_of_mul_neg_right _ h₃.le
  rw [interpolation]
  exact lt_of_le_of_lt (sub_le_self _ (by positivity))
    (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h₁ (lower_endpoint hB))
      (mul_nonpos_of_nonneg_of_nonpos h₂ h))

end
end Mhd.RankOneKypQuartic
