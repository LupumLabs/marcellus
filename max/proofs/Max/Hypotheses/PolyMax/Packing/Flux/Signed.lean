import Max.Hypotheses.PolyMax.Energy.Mean
import Max.Hypotheses.PolyMax.Energy.Representation
import Max.Hypotheses.PolyMax.Packing.Flux.Local

/-! # Local square-root bounds for signed charges -/

namespace Max.Hypotheses.PolyMax.Packing

open Electrostatics Energy Energy.RootTest Metric MeasureTheory
open scoped Real

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x y : Space} {R : ℝ}

private theorem root_nn (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :
    0 ≤ root p q x := Real.sqrt_nonneg _

private theorem root_shift (hp : Function.Injective p) (hq : ∃ i, q i ≠ 0)
    (hr : 0 < R) (size : ∀ i, 2*R ≤ dist x (p i)) (hy : dist x y ≤ R/6) :
    ‖field p q y - field p q x‖ ≤ 256 * (dist x y / R) *
      (256 * Mean.average (root p q) x R * Mean.average (root p q) x R) := by
  have far (i) : R < dist x (p i) := by linarith [size i]
  have nn := Mean.average_nonneg (root_nn p q) x hr
  apply Mean.field_shift (root_law hp hq).locallyIntegrable (root_nn p q)
    hr far hy (by positivity)
  intro z hz
  have bound := Mean.interior (root_law hp hq) (root_nn p q) hr far hz
  refine le_trans ?_ (mul_le_mul_of_nonneg_right bound (root_nn p q z))
  rw [← sq, root, Real.sq_sqrt (norm_nonneg _)]

theorem root_mean_le (hp : Function.Injective p) (hq : ∃ i, q i ≠ 0)
    (eq : Equilibrium p q x) (hr : 0 < R) (size : ∀ i, 2*R ≤ dist x (p i)) :
    R * Mean.average (root p q) x R ≤ 2^20 * ballFlux (density p q) x R := by
  have nn := Mean.average_nonneg (root_nn p q) x hr
  rw [show (2:ℝ)^20 = 4 * 262144 by norm_num]
  apply pay_mean (root_law hp hq) hr (fun i => by linarith [size i]) (by norm_num)
  intro y hy
  have b := root_shift hp hq hr size (show dist x y ≤ R/6 by linarith)
  rw [eq.2, sub_zero] at b
  rw [root, Real.sqrt_le_iff]
  refine ⟨by positivity, b.trans ?_⟩
  have d := (div_le_iff₀ hr).mpr (show dist x y ≤ 1/262144 * R by linarith)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 256))
    (by positivity : 0 ≤ 256 * Mean.average (root p q) x R * Mean.average (root p q) x R)).trans_eq ?_
  ring

theorem root_derivative_le (hp : Function.Injective p) (hq : ∃ i, q i ≠ 0)
    (eq : Equilibrium p q x) (hr : 0 < R) (size : ∀ i, 2*R ≤ dist x (p i)) :
    R * √(R * ‖fderiv ℝ (field p q) x‖) ≤ 2^28 * ballFlux (density p q) x R := by
  have nn := Mean.average_nonneg (root_nn p q) x hr
  have d := derivative_le (F := field p q) hr
    (by positivity : 0 ≤ 256 * Mean.average (root p q) x R * Mean.average (root p q) x R)
    (fun _ => root_shift hp hq hr size)
  have sq : √(R * ‖fderiv ℝ (field p q) x‖) ≤ 256 * Mean.average (root p q) x R :=
    Real.sqrt_le_iff.mpr ⟨by positivity, d.trans_eq (by ring)⟩
  linarith only [mul_le_mul_of_nonneg_left sq hr.le, root_mean_le hp hq eq hr size]

theorem root_half_ball (hp : Function.Injective p) (hq : ∃ i, q i ≠ 0)
    (eq : Equilibrium p q x) (hr : 0 < R) (size : ∀ i, 2*R ≤ dist x (p i))
    (hy : dist x y ≤ R/2) :
    R * √‖field p q y‖ ≤ 2^28 * ballFlux (density p q) x R := by
  have small := Mean.interior (root_law hp hq) (root_nn p q) hr
    (fun i => by linarith [size i]) hy
  change R * root p q y ≤ _
  linarith only [mul_le_mul_of_nonneg_left small hr.le, root_mean_le hp hq eq hr size]

theorem Selection.signed_derivatives {Z : Finset Space} {r : Space → ℝ}
    (sel : Selection p q Z r) (hp : Function.Injective p) (hq : ∃ i, q i ≠ 0) :
    ∑ x ∈ Z, r x * √(r x * ‖fderiv ℝ (field p q) x‖) ≤
      2^28 * ((∑ i, √|q i|) - √|∑ i, q i|) := by
  obtain ⟨hi, eq⟩ := root_flux_of_nontrivial hp hq
  have h := sel.sum_le_of_local (w := fun x =>
    r x * √(r x * ‖fderiv ℝ (field p q) x‖)) hi (density_nonneg p q)
    (by positivity : (0:ℝ) ≤ 2^28)
    (fun x hx => root_derivative_le hp hq (sel.root x hx) (sel.pos x hx) (sel.size x hx))
  rwa [eq, mul_div_cancel_left₀ _ (by positivity : (4:ℝ)*π ≠ 0)] at h

end
end Max.Hypotheses.PolyMax.Packing
