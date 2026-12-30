import Max.Hypotheses.PolyMax.Energy.Mean
import Max.Hypotheses.PolyMax.Energy.Representation
import Max.Hypotheses.PolyMax.Packing.Flux.Local

/-! # A local derivative estimate for positive charges

Near a root, harmonic averaging of the field forces the inner mean of
the ratio to be small. The difference of means is paid by the flux
inside the original ball.
-/

namespace Max.Hypotheses.PolyMax.Packing

open Electrostatics Energy Metric MeasureTheory
open scoped Real

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x y : Space} {R : ℝ}

theorem potential_compare (pos : ∀ i, 0 < q i) (hr : 0 < R)
    (size : ∀ i, 2*R ≤ dist x (p i)) (hy : dist x y ≤ R/2) :
    4/5 * Kelvin.potential p q x ≤ Kelvin.potential p q y ∧
    Kelvin.potential p q y ≤ 4/3 * Kelvin.potential p q x := by
  have pair (i : Fin n) :
      4/5 * (q i / dist x (p i)) ≤ q i / dist y (p i) ∧
      q i / dist y (p i) ≤ 4/3 * (q i / dist x (p i)) := by
    have dx : 0 < dist x (p i) := by linarith [size i]
    have dy : 0 < dist y (p i) := by linarith [size i, dist_triangle x y (p i)]
    have lo := dist_triangle x y (p i)
    have hi := dist_triangle y x (p i)
    rw [dist_comm y x] at hi
    have := pos i
    constructor <;> field_simp <;> linarith [size i]
  simp only [Kelvin.potential, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (pair i).1, Finset.sum_le_sum fun i _ => (pair i).2⟩

variable [NeZero n]

private theorem shift (hp : Function.Injective p) (pos : ∀ i, 0 < q i)
    (hr : 0 < R) (size : ∀ i, 2*R ≤ dist x (p i)) (hy : dist x y ≤ R/6) :
    ‖field p q y - field p q x‖ ≤ 256 * (dist x y / R) *
      (4/3 * Kelvin.potential p q x * Mean.average (ratio p q) x R) := by
  have far (i) : R < dist x (p i) := by linarith [size i]
  have vx := potential_pos pos (fun i => dist_pos.mp (hr.trans (far i)))
  apply Mean.field_shift (ratio_law hp pos).locallyIntegrable (ratio_nonneg p pos)
    hr far hy (by positivity)
  intro z hz
  have vz := (potential_compare pos hr size hz)
  have nz : 0 < Kelvin.potential p q z := lt_of_lt_of_le (by positivity) vz.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right vz.2 (ratio_nonneg p pos z))
  rw [ratio, mul_div_cancel₀ _ nz.ne']

theorem ratio_mean_le (hp : Function.Injective p) (pos : ∀ i, 0 < q i)
    (eq : Equilibrium p q x) (hr : 0 < R) (size : ∀ i, 2*R ≤ dist x (p i)) :
    R * Mean.average (ratio p q) x R ≤ 2^12 * ballFlux (fluxDensity p q) x R := by
  have vx := potential_pos pos eq.1
  have nn := Mean.average_nonneg (ratio_nonneg p pos) x hr
  rw [show (2:ℝ)^12 = 4 * 1024 by norm_num]
  apply pay_mean (ratio_law hp pos) hr (fun i => by linarith [size i]) (by norm_num)
  intro y hy
  have b := shift hp pos hr size (show dist x y ≤ R/6 by linarith)
  rw [eq.2, sub_zero] at b
  have vz := (potential_compare pos hr size (show dist x y ≤ R/2 by linarith)).1
  rw [ratio, div_le_iff₀ (lt_of_lt_of_le (by positivity) vz)]
  refine b.trans ?_
  have d := (div_le_iff₀ hr).mpr (show dist x y ≤ 1/1024 * R by linarith)
  have c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 256))
    (show 0 ≤ 4/3 * Kelvin.potential p q x * Mean.average (ratio p q) x R by positivity)
  exact c.trans (by nlinarith only [mul_le_mul_of_nonneg_left vz nn, mul_nonneg vx.le nn])

theorem ratio_derivative_le (hp : Function.Injective p) (pos : ∀ i, 0 < q i)
    (eq : Equilibrium p q x) (hr : 0 < R) (size : ∀ i, 2*R ≤ dist x (p i)) :
    R^2 * ‖fderiv ℝ (field p q) x‖ / Kelvin.potential p q x ≤
      2^21 * ballFlux (fluxDensity p q) x R := by
  have v := potential_pos pos eq.1
  have nn := Mean.average_nonneg (ratio_nonneg p pos) x hr
  have d := derivative_le (F := field p q) hr (by positivity :
    0 ≤ 4/3 * Kelvin.potential p q x * Mean.average (ratio p q) x R)
    (fun _ => shift hp pos hr size)
  have b := ratio_mean_le hp pos eq hr size
  rw [div_le_iff₀ v]
  linarith only [mul_le_mul_of_nonneg_left d hr.le, mul_le_mul_of_nonneg_left b v.le,
    mul_nonneg (mul_nonneg v.le hr.le) nn]

theorem ratio_half_ball (hp : Function.Injective p) (pos : ∀ i, 0 < q i)
    (eq : Equilibrium p q x) (hr : 0 < R) (size : ∀ i, 2*R ≤ dist x (p i))
    (hy : dist x y ≤ R/2) :
    R * ratio p q y ≤ 2^20 * ballFlux (fluxDensity p q) x R := by
  have small := Mean.interior (ratio_law hp pos) (ratio_nonneg p pos) hr
    (fun i => by linarith [size i]) hy
  linarith only [mul_le_mul_of_nonneg_left small hr.le, ratio_mean_le hp pos eq hr size]

/-- No regularity of the equilibria or control of derivative variation is assumed. -/
theorem Selection.positive_derivatives {Z : Finset Space} {r : Space → ℝ}
    (sel : Selection p q Z r) (hp : Function.Injective p) (pos : ∀ i, 0 < q i) :
    ∑ x ∈ Z, r x ^ 2 * ‖fderiv ℝ (field p q) x‖ / Kelvin.potential p q x ≤
      2^21 * ((n:ℝ) - 1) := by
  have h := sel.sum_le_of_local (w := fun x =>
    r x ^ 2 * ‖fderiv ℝ (field p q) x‖ / Kelvin.potential p q x)
    (integrable_fluxDensity hp pos) (fluxDensity_nonneg pos p) (by positivity : (0:ℝ) ≤ 2^21)
    (fun x hx => ratio_derivative_le hp pos (sel.root x hx) (sel.pos x hx) (sel.size x hx))
  rwa [integral_fluxDensity hp pos, mul_div_cancel_left₀ _ (by positivity : (4:ℝ)*π ≠ 0)] at h

end
end Max.Hypotheses.PolyMax.Packing
