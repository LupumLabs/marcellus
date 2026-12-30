import Max.Hypotheses.PolyMax.Energy.Ratio.Smooth
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Controlling the gradient of the field-to-potential ratio

Completing another square in the Laplacian identity gives
‖∇ρ‖² ≤ 3ρ(Δρ + ρ³). The coefficient 3 is strictly less than 4,
so the chain rule for the power 3/4 retains a positive multiple
of the Laplacian after regularization.
-/

namespace Max.Hypotheses.PolyMax.Energy.Exact

open Electrostatics Filter Topology Laplacian Ratio
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space} {δ : ℝ}

def grad (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : Space :=
  ratio p q x • slope p q x

private theorem complete (u v : Space) :
    ‖u - v‖^2 ≤ 3/2 * ‖v - (2:ℝ) • u‖^2 + 3 * ‖u‖^2 := by
  have h := sq_nonneg ‖v - (4:ℝ) • u‖
  simp only [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, real_inner_comm u v] at h ⊢
  linarith

theorem kato (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0)
    (hv : 0 < Kelvin.potential p q x) :
    ‖grad p q x‖^2 ≤ 3 * ratio p q x * ((Δ (ratio p q)) x + ratio p q x ^ 3) := by
  have h := complete ((Kelvin.potential p q x)⁻¹ • field p q x) (level p q x)
  rw [smul_smul, ← div_eq_mul_inv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le),
    inv_mul_eq_div] at h
  change ‖slope p q x‖^2 ≤ _ + 3 * ratio p q x ^ 2 at h
  rw [grad, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, laplacian_ratio away nz hv.ne']
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (ratio p q x)),
    mul_nonneg (sq_nonneg (ratio p q x)) (defect_nonneg away nz)]

def power (p : Fin n → Space) (q : Fin n → ℝ) (δ : ℝ) (x : Space) : ℝ :=
  approx p q δ x ^ (3/4 : ℝ)

theorem approx_pos (p : Fin n → Space) (q : Fin n → ℝ) (hδ : 0 < δ) (x : Space) :
    0 < approx p q δ x :=
  smoothNorm_pos hδ _

theorem power_smooth (away : ∀ i, x ≠ p i) (hv : Kelvin.potential p q x ≠ 0) (hδ : 0 < δ) :
    ContDiffAt ℝ 2 (power p q δ) x :=
  (smooth away hv hδ).rpow_const_of_ne (approx_pos p q hδ x).ne'

private theorem power_rule {f : Space → ℝ} {g : Space → Space}
    (hg : ∀ᶠ y in 𝓝 x, HasGradientAt f (g y) y) (dg : DifferentiableAt ℝ g x)
    (pos : ∀ y, 0 < f y) :
    f x ^ (1/4 : ℝ) * (Δ fun y => f y ^ (3/4 : ℝ)) x =
      3/4 * (Δ f) x - 3/16 * (‖g x‖^2 / f x) := by
  let a : ℝ := 3/4
  let b := fun t : ℝ => a * t ^ (a-1)
  have db := compose_gradient
    ((Real.hasDerivAt_rpow_const (p := a-1) (Or.inl (pos x).ne')).const_mul a)
    hg.self_of_nhds
  have der : ∀ᶠ y in 𝓝 x, HasGradientAt (fun z => f z ^ a) (b (f y) • g y) y :=
    hg.mono fun y hy => compose_gradient (Real.hasDerivAt_rpow_const
      (p := a) (Or.inl (pos y).ne')) hy
  erw [laplacian_gradient der (db.differentiableAt.smul dg), laplacian_gradient hg dg,
    trace_smul db dg, real_inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [Function.comp_apply, Real.rpow_sub_one (pos x).ne' (a-1)]
  rw [show a-1 = -(1/4 : ℝ) by unfold a; norm_num, Real.rpow_neg (pos x).le]
  have hx := pos x
  unfold a
  field_simp
  ring

theorem chain (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0)
    (hv : Kelvin.potential p q x ≠ 0) (hδ : 0 < δ) :
    (Δ (approx p q δ)) x =
      ratio p q x / approx p q δ x * (Δ (ratio p q)) x +
        δ / (approx p q δ x)^2 * (‖grad p q x‖^2 / approx p q δ x) ∧
    (approx p q δ x) ^ (1/4 : ℝ) * (Δ (power p q δ)) x =
      3/4 * (Δ (approx p q δ)) x - 3/16 *
        ((ratio p q x / approx p q δ x)^2 * (‖grad p q x‖^2 / approx p q δ x)) := by
  have hg : ∀ᶠ y in 𝓝 x, HasGradientAt (ratio p q) (grad p q y) y :=
    (regular_near away nz hv).mono fun _ h => gradient h.1.1 h.1.2 h.2
  have dg : DifferentiableAt ℝ (grad p q) x :=
    hg.self_of_nhds.differentiableAt.smul (diff_slope away nz hv)
  have df := compose_gradient (factor_deriv hδ _) hg.self_of_nhds
  let g := fun y => factor δ (ratio p q y) • grad p q y
  have da : ∀ᶠ y in 𝓝 x, HasGradientAt (approx p q δ) (g y) y :=
    hg.mono fun _ h => compose_gradient (smoothNorm_deriv hδ _) h
  have diff : DifferentiableAt ℝ g x := df.differentiableAt.smul dg
  constructor
  · erw [laplacian_gradient hg dg, laplacian_gradient da diff, trace_smul df dg,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [approx, factor, Function.comp_apply, div_eq_mul_inv]
    ring
  erw [power_rule da diff (approx_pos p q hδ)]
  simp only [g, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, factor, approx,
    Function.comp_apply, mul_div_assoc]

end
end Max.Hypotheses.PolyMax.Energy.Exact
