import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Convex.Function
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-! # The perspective deficit and joint convexity of the physical action

For a `2 × 2` matrix `S`, `q(z) = zᵀ S z` and positive `m₁, m₂`,
`q(z₁)/m₁ + q(z₂)/m₂ - q(z₁ + z₂)/(m₁ + m₂) = (m₁ m₂/(m₁ + m₂)) q(z₁/m₁ - z₂/m₂)`.
The identity needs no symmetry; positive semidefiniteness of `S`, possibly singular, makes it a
deficit. Its weighted form gives joint convexity of `f(x, v) = Σᵢ vᵀ Sᵢ v / mᵢ(x)` on
`{mᵢ > 0}` for affine `mᵢ`, and the midpoint deficit vanishes exactly when every
`Sᵢ (v₁/mᵢ(x₁) - v₂/mᵢ(x₂))` does. This is the equality case the report combines with
ellipticity of `G` and a Gronwall argument for uniqueness of fixed-endpoint minimizers; that
step is not formalized here. The report's numerators are arbitrary positive semidefinite
matrices, not the fixed RT₀ forms of `PotentialLower.Cell`, so the statements take matrices.
-/

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison

open Matrix

/-- The perspective deficit of a quadratic form. -/
theorem perspective_deficit (S : Matrix (Fin 2) (Fin 2) ℝ) {m₁ m₂ : ℝ} (h₁ : 0 < m₁)
    (h₂ : 0 < m₂) (z₁ z₂ : Fin 2 → ℝ) :
    z₁ ⬝ᵥ S *ᵥ z₁ / m₁ + z₂ ⬝ᵥ S *ᵥ z₂ / m₂ - (z₁ + z₂) ⬝ᵥ S *ᵥ (z₁ + z₂) / (m₁ + m₂) =
      m₁ * m₂ / (m₁ + m₂) *
        ((m₁⁻¹ • z₁ - m₂⁻¹ • z₂) ⬝ᵥ S *ᵥ (m₁⁻¹ • z₁ - m₂⁻¹ • z₂)) := by
  have h₃ : 0 < m₁ + m₂ := add_pos h₁ h₂
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  field_simp
  ring

/-- The weighted form: weights `θ₁, θ₂ ≥ 0` with `θ₁ + θ₂ = 1`. -/
theorem perspective_weighted (S : Matrix (Fin 2) (Fin 2) ℝ) {m₁ m₂ θ₁ θ₂ : ℝ} (h₁ : 0 < m₁)
    (h₂ : 0 < m₂) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hθ : θ₁ + θ₂ = 1) (v₁ v₂ : Fin 2 → ℝ) :
    θ₁ * (v₁ ⬝ᵥ S *ᵥ v₁ / m₁) + θ₂ * (v₂ ⬝ᵥ S *ᵥ v₂ / m₂) -
        (θ₁ • v₁ + θ₂ • v₂) ⬝ᵥ S *ᵥ (θ₁ • v₁ + θ₂ • v₂) / (θ₁ * m₁ + θ₂ * m₂) =
      θ₁ * θ₂ * (m₁ * m₂ / (θ₁ * m₁ + θ₂ * m₂)) *
        ((m₁⁻¹ • v₁ - m₂⁻¹ • v₂) ⬝ᵥ S *ᵥ (m₁⁻¹ • v₁ - m₂⁻¹ • v₂)) := by
  have hm : 0 < θ₁ * m₁ + θ₂ * m₂ := by
    rcases eq_or_lt_of_le hθ₁ with h | h
    · rw [← h] at hθ ⊢; simp only [zero_mul, zero_add] at hθ ⊢; rw [hθ]; linarith
    · nlinarith [mul_nonneg hθ₂ h₂.le]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  field_simp
  have hθ' : θ₂ = 1 - θ₁ := by linarith
  subst hθ'
  ring

/-- `zᵀ S z ≥ 0` for positive semidefinite `S`. -/
theorem form_nonneg {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) (z : Fin 2 → ℝ) :
    0 ≤ z ⬝ᵥ S *ᵥ z := by
  simpa using hS.dotProduct_mulVec_nonneg z

/-- One cell: `vᵀ S v / m` is convex along a segment with positive masses. -/
theorem cell_convex {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) {m₁ m₂ θ₁ θ₂ : ℝ}
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hθ : θ₁ + θ₂ = 1)
    (v₁ v₂ : Fin 2 → ℝ) :
    (θ₁ • v₁ + θ₂ • v₂) ⬝ᵥ S *ᵥ (θ₁ • v₁ + θ₂ • v₂) / (θ₁ * m₁ + θ₂ * m₂) ≤
      θ₁ * (v₁ ⬝ᵥ S *ᵥ v₁ / m₁) + θ₂ * (v₂ ⬝ᵥ S *ᵥ v₂ / m₂) := by
  have hm : 0 < θ₁ * m₁ + θ₂ * m₂ := by
    rcases eq_or_lt_of_le hθ₁ with h | h
    · rw [← h] at hθ ⊢; simp only [zero_mul, zero_add] at hθ ⊢; rw [hθ]; linarith
    · nlinarith [mul_nonneg hθ₂ h₂.le]
  have := perspective_weighted S h₁ h₂ hθ₁ hθ₂ hθ v₁ v₂
  have hq := form_nonneg hS (m₁⁻¹ • v₁ - m₂⁻¹ • v₂)
  have hc : 0 ≤ θ₁ * θ₂ * (m₁ * m₂ / (θ₁ * m₁ + θ₂ * m₂)) := by positivity
  nlinarith [mul_nonneg hc hq]

/-- Joint convexity of `f(x, v) = Σᵢ vᵀ Sᵢ v / mᵢ(x)` on `{x : mᵢ(x) > 0 for all i}`, for
positive semidefinite `Sᵢ` and affine `mᵢ`. -/
theorem action_convexOn {ι : Type*} [Fintype ι] (S : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (hS : ∀ i, (S i).PosSemidef) (m : ι → (Fin 2 → ℝ) →ᵃ[ℝ] ℝ) :
    ConvexOn ℝ {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) | ∀ i, 0 < m i p.1}
      (fun p => ∑ i, p.2 ⬝ᵥ S i *ᵥ p.2 / m i p.1) := by
  have hm : ∀ i (x y : Fin 2 → ℝ) (θ₁ θ₂ : ℝ), θ₁ + θ₂ = 1 →
      m i (θ₁ • x + θ₂ • y) = θ₁ * m i x + θ₂ * m i y := fun i x y θ₁ θ₂ h => by
    rw [Convex.combo_affine_apply h, smul_eq_mul, smul_eq_mul]
  refine ⟨fun x hx y hy θ₁ θ₂ hθ₁ hθ₂ hθ => ?_, fun x hx y hy θ₁ θ₂ hθ₁ hθ₂ hθ => ?_⟩
  · intro i
    simp only [Prod.fst_add, Prod.smul_fst]
    rw [hm i _ _ _ _ hθ]
    rcases eq_or_lt_of_le hθ₁ with h | h
    · rw [← h] at hθ ⊢; simp only [zero_mul, zero_add] at hθ ⊢; rw [hθ, one_mul]; exact hy i
    · nlinarith [hx i, hy i, mul_nonneg hθ₂ (hy i).le]
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hm i _ _ _ _ hθ]
    exact cell_convex (hS i) (hx i) (hy i) hθ₁ hθ₂ hθ x.2 y.2

/-- The midpoint deficit of the action is a positive combination of the cell forms evaluated at
`v₁/mᵢ(x₁) - v₂/mᵢ(x₂)`. -/
theorem midpoint_deficit {ι : Type*} [Fintype ι] (S : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (m : ι → (Fin 2 → ℝ) →ᵃ[ℝ] ℝ) {x₁ x₂ v₁ v₂ : Fin 2 → ℝ} (hx₁ : ∀ i, 0 < m i x₁)
    (hx₂ : ∀ i, 0 < m i x₂) :
    (∑ i, v₁ ⬝ᵥ S i *ᵥ v₁ / m i x₁ + ∑ i, v₂ ⬝ᵥ S i *ᵥ v₂ / m i x₂) / 2 -
        ∑ i, ((1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂) ⬝ᵥ
          S i *ᵥ ((1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂) /
            m i ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) =
      ∑ i, m i x₁ * m i x₂ / (2 * (m i x₁ + m i x₂)) *
        (((m i x₁)⁻¹ • v₁ - (m i x₂)⁻¹ • v₂) ⬝ᵥ S i *ᵥ ((m i x₁)⁻¹ • v₁ - (m i x₂)⁻¹ • v₂)) := by
  rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Convex.combo_affine_apply (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1), smul_eq_mul,
    smul_eq_mul]
  have h := perspective_weighted (S i) (hx₁ i) (hx₂ i) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) v₁ v₂
  have hs : 0 < m i x₁ + m i x₂ := add_pos (hx₁ i) (hx₂ i)
  have e1 : 1 / 2 * m i x₁ + 1 / 2 * m i x₂ = (m i x₁ + m i x₂) / 2 := by ring
  rw [e1] at h ⊢
  have e2 : 1 / 2 * (1 / 2) * (m i x₁ * m i x₂ / ((m i x₁ + m i x₂) / 2)) =
      m i x₁ * m i x₂ / (2 * (m i x₁ + m i x₂)) := by
    field_simp
  rw [← e2, ← h]
  ring

/-- The midpoint deficit vanishes exactly when every `Sᵢ`-seminorm of `v₁/mᵢ(x₁) - v₂/mᵢ(x₂)`
does. -/
theorem midpoint_deficit_eq_zero_iff {ι : Type*} [Fintype ι] (S : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (hS : ∀ i, (S i).PosSemidef) (m : ι → (Fin 2 → ℝ) →ᵃ[ℝ] ℝ) {x₁ x₂ v₁ v₂ : Fin 2 → ℝ}
    (hx₁ : ∀ i, 0 < m i x₁) (hx₂ : ∀ i, 0 < m i x₂) :
    (∑ i, v₁ ⬝ᵥ S i *ᵥ v₁ / m i x₁ + ∑ i, v₂ ⬝ᵥ S i *ᵥ v₂ / m i x₂) / 2 -
        ∑ i, ((1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂) ⬝ᵥ
          S i *ᵥ ((1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂) /
            m i ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) = 0 ↔
      ∀ i, ((m i x₁)⁻¹ • v₁ - (m i x₂)⁻¹ • v₂) ⬝ᵥ
        S i *ᵥ ((m i x₁)⁻¹ • v₁ - (m i x₂)⁻¹ • v₂) = 0 := by
  rw [midpoint_deficit S m hx₁ hx₂]
  have hc : ∀ i, 0 < m i x₁ * m i x₂ / (2 * (m i x₁ + m i x₂)) := fun i => by
    have := hx₁ i; have := hx₂ i; positivity
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hc i).le (form_nonneg (hS i) _)]
  simp only [Finset.mem_univ, true_implies, mul_eq_zero, (hc _).ne', false_or]

/-- The same, read as `Sᵢ (v₁/mᵢ(x₁) - v₂/mᵢ(x₂)) = 0` for every `i`. -/
theorem midpoint_deficit_eq_zero_iff_mulVec {ι : Type*} [Fintype ι]
    (S : ι → Matrix (Fin 2) (Fin 2) ℝ) (hS : ∀ i, (S i).PosSemidef) (m : ι → (Fin 2 → ℝ) →ᵃ[ℝ] ℝ)
    {x₁ x₂ v₁ v₂ : Fin 2 → ℝ} (hx₁ : ∀ i, 0 < m i x₁) (hx₂ : ∀ i, 0 < m i x₂) :
    (∑ i, v₁ ⬝ᵥ S i *ᵥ v₁ / m i x₁ + ∑ i, v₂ ⬝ᵥ S i *ᵥ v₂ / m i x₂) / 2 -
        ∑ i, ((1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂) ⬝ᵥ
          S i *ᵥ ((1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂) /
            m i ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) = 0 ↔
      ∀ i, S i *ᵥ ((m i x₁)⁻¹ • v₁ - (m i x₂)⁻¹ • v₂) = 0 := by
  rw [midpoint_deficit_eq_zero_iff S hS m hx₁ hx₂]
  refine forall_congr' fun i => ?_
  simpa using (hS i).dotProduct_mulVec_zero_iff ((m i x₁)⁻¹ • v₁ - (m i x₂)⁻¹ • v₂)

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Comparison
