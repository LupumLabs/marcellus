import Max.Hypotheses.PolyMax.Energy.Scale.Signed
import Max.Hypotheses.PolyMax.Packing.Flux.Plane
import Max.Hypotheses.PolyMax.Packing.Flux.Signed

/-! # Linear packing in local Coulomb units

A positive reference configuration converts any square-root flux cost
to a dimensionless one. Taking absolute strengths cancels the charge
ratios, with the net charge still visible in the term at infinity.
-/

namespace Max.Hypotheses.PolyMax.Packing

open Electrostatics Energy Energy.Scale Metric MeasureTheory
open scoped Real

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q m : Fin n → ℝ}
  {x : Space} {R : ℝ} {Z : Finset Space} {r : Space → ℝ}

theorem ballFlux_scale (hp : Function.Injective p) (nz : ∃ i, q i ≠ 0)
    (pos : ∀ i, 0 < m i) (hr : 0 < R) (size : ∀ i, 2 * R ≤ dist x (p i)) :
    ballFlux (RootTest.density p q) x R * U p m x ≤
      3 * ballFlux (fun y => RootTest.density p q y * U p m y) x R := by
  have ig := (root_law hp nz).integrable
  have iw := (U_weight hp pos).integrable ig
  rw [ballFlux, ballFlux, div_mul_eq_mul_div, ← mul_div_assoc, ← integral_mul_const,
    ← integral_const_mul]
  refine div_le_div_of_nonneg_right (setIntegral_mono_on (ig.mul_const _).integrableOn
    (iw.const_mul _).integrableOn measurableSet_ball ?_) (by positivity)
  intro y hy
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (U_compare pos hr size
    ((dist_comm _ _).trans_le (mem_ball.mp hy).le)) (RootTest.density_nonneg p q y)

/-- The same change of units works for every local cost controlled
by the unweighted square-root flux. -/
theorem Selection.in_local_units (sel : Selection p q Z r)
    (hp : Function.Injective p) (nz : ∃ i, q i ≠ 0) (pos : ∀ i, 0 < m i)
    {w : Space → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (cost : ∀ x ∈ Z, w x ≤ C * ballFlux (RootTest.density p q) x (r x)) :
    ∑ x ∈ Z, w x * U p m x ≤
      3 * C * ((∫ y, RootTest.density p q y * U p m y) / (4*π)) := by
  have iw := (U_weight hp pos).integrable (root_law hp nz).integrable
  refine sel.sum_le_of_local iw (fun y => mul_nonneg (RootTest.density_nonneg p q y)
    (U_nonneg p m y)) (by positivity) ?_
  intro x hx
  have b := ballFlux_scale hp nz pos (sel.pos x hx) (sel.size x hx)
  refine (mul_le_mul_of_nonneg_right (cost x hx) (U_nonneg p m x)).trans ?_
  rw [mul_assoc, mul_comm 3 C, mul_assoc]
  exact mul_le_mul_of_nonneg_left b hc

theorem Selection.normalized_signed (sel : Selection p q Z r) (hp : Function.Injective p)
    (nz : ∀ i, q i ≠ 0) :
    ∑ x ∈ Z, r x * √(r x * ‖fderiv ℝ (field p q) x‖) * U p (fun i => |q i|) x ≤
      3 * 2^28 * (3/4 * (n - 1 : ℝ) + n - √|∑ i, q i| / √(∑ i, |q i|)) := by
  have a : ∃ i, q i ≠ 0 := ⟨0, nz 0⟩
  refine (sel.in_local_units hp a (fun i => abs_pos.mpr (nz i)) (by positivity : (0:ℝ) ≤ 2^28)
    (fun x hx => root_derivative_le hp a (sel.root x hx) (sel.pos x hx) (sel.size x hx))).trans ?_
  refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr ?_) (by positivity)
  rw [mul_comm _ (4 * π)]
  exact weighted_total_signed hp nz

theorem Selection.normalized_positive (sel : Selection p q Z r) (hp : Function.Injective p)
    (pos : ∀ i, 0 < q i) :
    ∑ x ∈ Z, r x * √(r x * ‖fderiv ℝ (field p q) x‖) * U p q x ≤
      3 * 2^28 * (7/4 * (n - 1 : ℝ)) := by
  have a : ∃ i, q i ≠ 0 := ⟨0, (pos 0).ne'⟩
  refine (sel.in_local_units hp a pos (by positivity : (0:ℝ) ≤ 2^28)
    (fun x hx => root_derivative_le hp a (sel.root x hx) (sel.pos x hx) (sel.size x hx))).trans ?_
  refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr ?_) (by positivity)
  exact (weighted_total hp pos).trans_eq (by ring)

/-- For coplanar positive charges the cost is (r/D)^(3/2), with
W = 1/D. No condition on the rank of the derivative is needed. -/
theorem Selection.coplanar_three_halves (sel : Selection p q Z r)
    (hp : Function.Injective p) (pos : ∀ i, 0 < q i) (plane : Coplanar ℝ (Set.range p)) :
    ∑ x ∈ Z, r x * W p q x * √(r x * W p q x) ≤ 3 * 2^28 * (7/4 * (n - 1 : ℝ)) := by
  refine le_trans (Finset.sum_le_sum fun x hx => ?_) (sel.normalized_positive hp pos)
  have eq := sel.root x hx
  have hr := sel.pos x hx
  have hw := W_pos pos eq.1
  have v := potential_pos pos eq.1
  have s : 0 < ∑ i, weight p q x i := moment_pos 3 pos eq.1
  have sq : W p q x ^ 2 = (∑ i, weight p q x i) / Kelvin.potential p q x :=
    Real.sq_sqrt (div_pos s v).le
  rw [U_eq q eq.1, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hr.le
  rw [← Real.sqrt_mul (by positivity : 0 ≤ r x * ‖fderiv ℝ (field p q) x‖)]
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  rw [mul_pow, Real.sq_sqrt (by positivity), sq]
  exact le_trans (le_of_eq (by ring) :
    (∑ i, weight p q x i) / Kelvin.potential p q x * (r x * W p q x) ≤
      r x * (∑ i, weight p q x i) * (W p q x / Kelvin.potential p q x))
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (weight_sum_le_derivative pos plane eq) hr.le) (by positivity))

end
end Max.Hypotheses.PolyMax.Packing
