import Mhd.Bridges.HallOmission.Arithmetic
import Mhd.Hall.Reversal.Observation

/-! From the captured integer decision to loss on one orthogonally split field. -/

namespace Mhd.HallReversal.Omission

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallOmission
open scoped InnerProductSpace

noncomputable section

def units (m : MassRecord) (n : ℕ) : ℝ := (n : ℝ) / m.scale.val

def radius (a r δ c w : ℝ) : ℝ := δ * a + 2 * c * Real.sqrt (a * r) + w * r / 2

def budget (m : MassRecord) (b : SurvivalBounds) : ℝ :=
  radius (units m m.retained.val) (units m (m.total.val - m.retained.val))
    (units m b.model_error.val) (units m b.coupling.val) (units m b.tail_survival.val)

private theorem scaled {s a r d c w t : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hc : 0 ≤ c) :
    radius (a / s) (r / s) (d / s) (c / s) (w / s) ≤ t / s ↔
      2 * d * a + w * r ≤ 2 * s * t ∧
      c ^ 2 * a * r * 16 ≤ (2 * s * t - (2 * d * a + w * r)) ^ 2 := by
  rw [radius, div_mul_div_comm a s r s, ← sq, Real.sqrt_div (mul_nonneg ha hr), Real.sqrt_sq hs.le]
  have h : 0 ≤ 4 * c * Real.sqrt (a * r) := by positivity
  have e : (4 * c * Real.sqrt (a * r)) ^ 2 = c ^ 2 * a * r * 16 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg ha hr)]
    ring
  rw [← e]
  suffices h' : d / s * (a / s) + 2 * (c / s) * (Real.sqrt (a * r) / s) + w / s * (r / s) / 2 ≤ t / s ↔
      4 * c * Real.sqrt (a * r) ≤ 2 * s * t - (2 * d * a + w * r) by
    rw [h']
    exact ⟨fun l => ⟨sub_nonneg.mp (h.trans l), (sq_le_sq₀ h (h.trans l)).mpr l⟩,
      fun ⟨l, p⟩ => (sq_le_sq₀ h (sub_nonneg.mpr l)).mp p⟩
  field_simp
  constructor <;> intro he <;> linarith

/-- The check is complete for this sufficient bound, including zero masses. -/
theorem accepts_iff (m : MassRecord) (b : SurvivalBounds) (t : U32) :
    (∃ e, certify m b t = ok (.Ok e)) ↔ Valid m b ∧ budget m b ≤ units m t.val := by
  rw [accepts]
  refine and_congr_right fun valid => ?_
  have hs : 0 < (m.scale.val : ℝ) := by exact_mod_cast valid.1
  unfold budget units
  rw [scaled hs (by positivity) (by positivity) (by positivity)]
  have h : (base m b : ℝ) = 2 * b.model_error.val * m.retained.val +
      b.tail_survival.val * ((m.total.val - m.retained.val : ℕ) : ℝ) := by
    unfold base
    push_cast
    rfl
  have l : (limit m t : ℝ) = 2 * m.scale.val * t.val := by unfold limit; push_cast; rfl
  rw [← h, ← l, Nat.cast_le]
  refine and_congr_right fun hb => ?_
  rw [← Nat.cast_le (α := ℝ), Nat.cast_pow, Nat.cast_sub hb]
  unfold mixed
  push_cast
  rfl

theorem decoded {m : MassRecord} {b : SurvivalBounds} {t : U32} {e : LossEstimate}
    (run : certify m b t = ok (.Ok e)) :
    0 < e.denominator.val ∧ (e.numerator.val : ℝ) / e.denominator.val =
      units m m.total.val - units m b.tail_survival.val *
        units m (m.total.val - m.retained.val) / 2 := by
  have valid := ((accepts m b t).mp ⟨e, run⟩).1
  have hs := valid.1
  have hw := valid.2.2.2
  have le : b.tail_survival.val * (m.total.val - m.retained.val) ≤
      2 * m.scale.val * m.total.val := Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
  have h := certified run
  rw [h.denominator, h.numerator, Nat.cast_sub le]
  refine ⟨by positivity, ?_⟩
  unfold units
  push_cast
  field_simp

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- With contraction alone half is a safe coupling bound. -/
theorem contractive_cross (S : X →L[ℂ] X) (contract : ∀ z, ‖S z‖ ≤ ‖z‖)
    (x y : X) (orth : ⟪x, y⟫_ℂ = 0) :
    |(⟪S x, S y⟫_ℂ).re| ≤ 1 / 2 * ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  let u := (‖y‖ : ℂ) • x
  let v := (‖x‖ : ℂ) • y
  have uv : ⟪u, v⟫_ℂ = 0 := by
    simp only [u, v, inner_smul_left, inner_smul_right, orth, mul_zero]
  have h : (⟪S u, S v⟫_ℂ).re = ‖x‖ * ‖y‖ * (⟪S x, S y⟫_ℂ).re := by
    simp only [u, v, map_smul, inner_smul_left, inner_smul_right]
    simp
    ring
  have add := pow_le_pow_left₀ (norm_nonneg _) (contract (u + v)) 2
  have sub := pow_le_pow_left₀ (norm_nonneg _) (contract (u - v)) 2
  rw [map_add, norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), uv, map_zero] at add
  rw [map_sub, norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), uv, map_zero] at sub
  have plus := norm_add_sq (𝕜 := ℂ) (S u) (S v)
  have minus := norm_sub_sq (𝕜 := ℂ) (S u) (S v)
  have hu : ‖u‖ = ‖y‖ * ‖x‖ := by simp [u, norm_smul]
  have hv : ‖v‖ = ‖x‖ * ‖y‖ := by simp [v, norm_smul]
  rw [hu, hv] at add sub
  change RCLike.re ⟪S u, S v⟫_ℂ = _ at h
  apply le_of_mul_le_mul_left _ (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy))
  rw [← abs_of_pos (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)), ← abs_mul, ← h,
    abs_of_pos (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)), abs_le]
  constructor <;> linarith only [plus, minus, add, sub, sq_nonneg ‖S u + S v‖, sq_nonneg ‖S u - S v‖]

/-- Apply at each requested time with the same record and window bounds.
Identifying the norm deficit with physical dissipation needs energy balance. -/
theorem loss_bound {m : MassRecord} {b : SurvivalBounds} {t : U32} {e : LossEstimate}
    (run : certify m b t = ok (.Ok e)) (S : X →L[ℂ] X) (x y : X) (q : ℝ)
    (orth : ⟪x, y⟫_ℂ = 0) (mass : ‖x + y‖ ^ 2 = units m m.total.val)
    (low : ‖x‖ ^ 2 = units m m.retained.val)
    (model : |‖S x‖ ^ 2 - q| ≤ units m b.model_error.val * ‖x‖ ^ 2)
    (cross : |(⟪S x, S y⟫_ℂ).re| ≤ units m b.coupling.val * ‖x‖ * ‖y‖)
    (tail : ‖S y‖ ^ 2 ≤ units m b.tail_survival.val * ‖y‖ ^ 2) :
    |(‖x + y‖ ^ 2 - ‖S (x + y)‖ ^ 2) - ((e.numerator.val : ℝ) / e.denominator.val - q)| ≤
      units m t.val := by
  obtain ⟨valid, cost⟩ := (accepts_iff m b t).mp ⟨e, run⟩
  have high : units m (m.total.val - m.retained.val) = ‖y‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), orth, map_zero, mul_zero, add_zero, low] at mass
    unfold units at mass ⊢
    rw [Nat.cast_sub valid.2.2.1, sub_div, ← mass]
    ring
  apply le_trans _ cost
  rw [mass, (decoded run).2, map_add, norm_add_sq (𝕜 := ℂ), budget, high, ← low, radius,
    ← mul_pow, Real.sqrt_sq (by positivity)]
  change |(_ - (‖S x‖ ^ 2 + 2 * (⟪S x, S y⟫_ℂ).re + ‖S y‖ ^ 2)) - _| ≤ _
  obtain ⟨hl, hu⟩ := abs_le.mp model
  obtain ⟨cl, cu⟩ := abs_le.mp cross
  rw [abs_le]
  constructor <;> linarith only [hl, hu, cl, cu, tail, sq_nonneg ‖S y‖]

end

end Mhd.HallReversal.Omission
