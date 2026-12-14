import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# A positive one-bubble link pencil

Use endpoint average `x`, endpoint difference `y`, and the coefficient `a`
of the unnormalized bubble. The static block and the two measured couplings
share a positive scale `D`. With this convention the bubble stiffness is
`w`, and the mass Schur complement is `w / 60`.
-/

namespace Mhd.HallLayer.LinkPencil

noncomputable section

/-- Cross-multiplied calibration with normalized Schur complement `1/60`. -/
def Completion (D t v w z μ : ℝ) : Prop :=
  μ * (60 * (w * (D * v - t * t))) =
    60 * (v * w * w - 2 * t * w * z + D * z * z) + w * (D * v - t * t)

def staticMass (D t v x y : ℝ) : ℝ := D * x ^ 2 + 2 * t * x * y + v * y ^ 2

def mass (D t v w z μ x y a : ℝ) : ℝ :=
  staticMass D t v x y + 2 * (w * x + z * y) * a + μ * w * a ^ 2

/-- Hermitian extension of the symmetric real mass form. -/
def complexMass (D t v w z μ : ℝ) (x y a : ℂ) : ℝ :=
  mass D t v w z μ x.re y.re a.re + mass D t v w z μ x.im y.im a.im

def stiffness (D w y a : ℝ) : ℝ := D * y ^ 2 + w * a ^ 2

variable {D t v w z μ : ℝ}

theorem completion_iff (hdet : 0 < D * v - t * t) (hw : 0 < w) :
    Completion D t v w z μ ↔
      μ = (v * w * w - 2 * t * w * z + D * z * z) / (w * (D * v - t * t)) + 1 / 60 := by
  rw [Completion, ← eq_div_iff (show 60 * (w * (D * v - t * t)) ≠ 0 by positivity)]
  apply iff_of_eq
  congr 1
  generalize D * v - t * t = d at hdet ⊢
  field_simp

/-- With a constant material the calibrated internal mass is exactly `1/10`. -/
theorem constant_completion_iff (hD : 0 < D) :
    Completion D 0 (D / 12) (D / 12) 0 μ ↔ μ = 1 / 10 := by
  rw [completion_iff (by simp; positivity) (by positivity)]
  apply iff_of_eq
  congr 1
  simp only [mul_zero, zero_mul, sub_zero, add_zero]
  field_simp
  ring

/-- Completing both endpoint squares leaves the positive prescribed
bubble remainder, without divisions by the measured entries. -/
theorem mass_squares (hμ : Completion D t v w z μ) (x y a : ℝ) :
    D * (D * v - t * t) * mass D t v w z μ x y a =
      (D * v - t * t) * (D * x + t * y + w * a) ^ 2 +
      ((D * v - t * t) * y + (D * z - t * w) * a) ^ 2 +
      D * (D * v - t * t) * w / 60 * a ^ 2 := by
  unfold mass staticMass
  unfold Completion at hμ
  linear_combination D * a ^ 2 / 60 * hμ

theorem bubble_lower (hD : 0 < D) (hdet : 0 < D * v - t * t)
    (hμ : Completion D t v w z μ) (x y a : ℝ) :
    w / 60 * a ^ 2 ≤ mass D t v w z μ x y a := by
  apply le_of_mul_le_mul_left _ (mul_pos hD hdet)
  rw [mass_squares hμ]
  calc
    _ = D * (D * v - t * t) * w / 60 * a ^ 2 := by ring
    _ ≤ _ := le_add_of_nonneg_left (by positivity)

theorem mass_pos (hD : 0 < D) (hdet : 0 < D * v - t * t) (hw : 0 < w)
    (hμ : Completion D t v w z μ) {x y a : ℝ} (hxyz : x ≠ 0 ∨ y ≠ 0 ∨ a ≠ 0) :
    0 < mass D t v w z μ x y a := by
  apply (mul_pos_iff_of_pos_left (mul_pos hD hdet)).mp
  rw [mass_squares hμ]
  by_cases ha : a = 0
  · subst a
    simp only [mul_zero, add_zero, ne_eq, not_true_eq_false, or_false] at hxyz ⊢
    by_cases hy : y = 0
    · subst y
      simp only [mul_zero, add_zero, not_true_eq_false, or_false] at hxyz ⊢
      positivity
    · positivity
  · positivity

theorem mu_pos (hD : 0 < D) (hdet : 0 < D * v - t * t) (hw : 0 < w)
    (hμ : Completion D t v w z μ) : 0 < μ := by
  apply (mul_pos_iff_of_pos_right hw).mp
  simpa [mass, staticMass] using
    mass_pos hD hdet hw hμ (x := 0) (y := 0) (a := 1) (Or.inr (Or.inr one_ne_zero))

theorem mass_nonneg (hD : 0 < D) (hdet : 0 < D * v - t * t) (hw : 0 < w)
    (hμ : Completion D t v w z μ) (x y a : ℝ) : 0 ≤ mass D t v w z μ x y a := by
  by_cases h : x ≠ 0 ∨ y ≠ 0 ∨ a ≠ 0
  · exact (mass_pos hD hdet hw hμ h).le
  · push Not at h
    simp [mass, staticMass, h.1, h.2.1, h.2.2]

theorem complexMass_pos (hD : 0 < D) (hdet : 0 < D * v - t * t) (hw : 0 < w)
    (hμ : Completion D t v w z μ) {x y a : ℂ} (hxyz : x ≠ 0 ∨ y ≠ 0 ∨ a ≠ 0) :
    0 < complexMass D t v w z μ x y a := by
  by_cases h : x.re ≠ 0 ∨ y.re ≠ 0 ∨ a.re ≠ 0
  · exact add_pos_of_pos_of_nonneg (mass_pos hD hdet hw hμ h)
      (mass_nonneg hD hdet hw hμ _ _ _)
  · push Not at h
    apply add_pos_of_nonneg_of_pos (mass_nonneg hD hdet hw hμ _ _ _)
    apply mass_pos hD hdet hw hμ
    by_contra hi
    push Not at hi
    rcases hxyz with hx | hy | ha
    · exact hx (Complex.ext h.1 hi.1)
    · exact hy (Complex.ext h.2.1 hi.2.1)
    · exact ha (Complex.ext h.2.2 hi.2.2)

/-- The unique static minimizer leaves exactly the original stiffness. -/
theorem stiffness_min (D : ℝ) (hw : 0 < w) (y a : ℝ) :
    D * y ^ 2 ≤ stiffness D w y a ∧ (stiffness D w y a = D * y ^ 2 ↔ a = 0) := by
  unfold stiffness
  exact ⟨le_add_of_nonneg_right (by positivity), by simp [hw.ne']⟩

theorem stiffness_zero_iff (hD : 0 < D) (hw : 0 < w) (y a : ℝ) :
    stiffness D w y a = 0 ↔ y = 0 ∧ a = 0 := by
  unfold stiffness
  rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity)]
  simp [hD.ne', hw.ne']

/-- The positive pole in the dimensionless spectral parameter. -/
theorem pole_pos (hD : 0 < D) (hdet : 0 < D * v - t * t) (hw : 0 < w)
    (hμ : Completion D t v w z μ) : 0 < 1 / μ :=
  one_div_pos.mpr (mu_pos hD hdet hw hμ)

def bubbleAmplitude (w z μ s x y : ℝ) : ℝ := s * (w * x + z * y) / (w * (1 - s * μ))

variable {s : ℝ}

/-- Solve exactly the internal row of the stiffness minus `s` times the mass. -/
theorem internal_iff (hw : 0 < w) (hs : s * μ < 1) (z x y a : ℝ) :
    w * a - s * (w * x + z * y + μ * w * a) = 0 ↔ a = bubbleAmplitude w z μ s x y := by
  rw [bubbleAmplitude, eq_div_iff (mul_pos hw (sub_pos.mpr hs)).ne']
  constructor <;> intro h <;> linear_combination h

/-- The condensed quadratic form has a single rank-one dynamic correction. -/
theorem condensation (hw : 0 < w) (hs : s * μ < 1) (D t v z x y : ℝ) :
    stiffness D w y (bubbleAmplitude w z μ s x y) -
        s * mass D t v w z μ x y (bubbleAmplitude w z μ s x y) =
      D * y ^ 2 - s * staticMass D t v x y -
        s ^ 2 / (1 - s * μ) * (w * x ^ 2 + 2 * z * x * y + z ^ 2 / w * y ^ 2) := by
  have hq := sub_pos.mpr hs
  unfold stiffness mass bubbleAmplitude
  field_simp
  ring

/-- Both endpoint rows after solving the internal equation. In particular
the coefficient multiplying `-s²/(1-sμ)` has first row `(w,z)`. -/
theorem condensed_rows (hw : 0 < w) (hs : s * μ < 1) (D t v : ℝ) {x y a : ℝ}
    (ha : w * a - s * (w * x + z * y + μ * w * a) = 0) :
    -s * (D * x + t * y + w * a) =
      -s * (D * x + t * y) - s ^ 2 / (1 - s * μ) * (w * x + z * y) ∧
    D * y - s * (t * x + v * y + z * a) =
      D * y - s * (t * x + v * y) - s ^ 2 / (1 - s * μ) * (z * x + z ^ 2 / w * y) := by
  rw [(internal_iff hw hs z x y a).mp ha]
  have hq := sub_pos.mpr hs
  unfold bubbleAmplitude
  constructor <;> field_simp <;> ring

end

end Mhd.HallLayer.LinkPencil
