import Navier.Analysis.ShearNonlinearTime
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Real-time seed and stress bounds for the nonlinear shear branch

The norm of a trajectory and the energy norm of its initial trace play
different roles. Normalize only by the latter. No complex-analytic
dependence of the normalization on parameters is asserted.
-/

namespace Navier.Shear.Nonlinear

open Real Set

set_option autoImplicit false
noncomputable section

/-- Signed Fourier pairs of the three free adjoint modes in the weighted
sum norm. Round 1+√2 and 2(1+√5)/√5 up to 3. -/
def adjointRow (s : ℝ) :=
  let x := exp (-s)
  2 * (3*x^2 + 12*(x-x^2) + 3*(x^2-x^5))

theorem adjointRow_le (s : ℝ) : adjointRow s ≤ 12 := by
  have h := exp_pos (-s)
  unfold adjointRow
  linarith only [sq_nonneg (exp (-s) - 1),
    pow_nonneg h.le 5]

/-- The whole timing window lies in this interval. -/
theorem initial_row {T : ℝ} (hT : T ∈ Icc (0 : ℝ) 0.7) (start : 0.598 ≤ T) :
    adjointRow T ≤ 10 ∧ (7/5 : ℝ)^2 ≤ G T := by
  have a := (abs_le.mp (exp_bound (x := -0.7) (n := 6) (by norm_num) (by decide))).1
  have b := (abs_le.mp (exp_bound (x := -0.598) (n := 6) (by norm_num) (by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at a b
  let x := exp (-T)
  have lo : 0.48 ≤ x := le_trans (by linarith only [a]) (exp_le_exp.mpr (neg_le_neg hT.2))
  have hi : x ≤ 0.56 := (exp_le_exp.mpr (neg_le_neg start)).trans (by linarith only [b])
  have pos : 0 ≤ x := by linarith
  constructor
  · change 2 * (3*x^2 + 12*(x-x^2) + 3*(x^2-x^5)) ≤ 10
    linarith only [sq_nonneg (x-1/2), pow_le_pow_left₀ pos hi 2, pow_nonneg pos 5]
  · have roll : 7/5 ≤ 6*(x-x^2) := by
      linarith only [hi, mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
    change _ ≤ gainSq x
    unfold gainSq
    linarith only [pow_le_pow_left₀ (by norm_num) roll 2, sq_nonneg (x^2),
      sq_nonneg (2*(x^2-x^5))]

/-- At the elementary linear rate five, the small strain of the physical
reference costs at most 0.001 in the squared-energy exponent. -/
theorem branch_stress {T : ℝ} (ht : T ≤ 0.7) :
    (∫ s in (0 : ℝ)..T, 18.2 * exp (10.001 * s)) ≤ 2000 := by
  have h := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 7
  rw [← exp_nat_mul] at h
  norm_num at h
  have e := mul_le_mul_of_nonneg_left (add_one_le_exp (7 - 10.001*T)) (exp_pos (10.001*T)).le
  rw [← exp_add, add_sub_cancel] at e
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left exp
    (by norm_num : (10.001 : ℝ) ≠ 0), integral_exp, mul_zero, exp_zero, smul_eq_mul]
  linarith only [e, h, mul_le_mul_of_nonneg_left ht (exp_pos (10.001*T)).le]

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Free evolution of an initial trace. The path space can encode a
symmetry subspace of the full energy space. -/
structure Propagation (X H : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  trace : X →ₗ[ℝ] H
  free : X →ₗ[ℝ] X
  p : X
  trace_le : ∀ z, ‖trace z‖ ≤ ‖z‖
  initial : ∀ z, trace (free z) = trace z
  free_le : ∀ z, ‖free z‖ ≤ 18 * ‖z‖
  size : ‖p‖ ≤ 12
  seed : ‖free p‖ ≤ 18 * 10
  energy : 7 / 5 ≤ ‖trace p‖

namespace Propagation

variable (d : Propagation X H) {x y : X}

/-- Use the exact linear row for the initial energy and bound just the
three free modes in the trajectory norm. -/
def of_row {T : ℝ} (hT : T ∈ Icc (0.598 : ℝ) 0.7)
    (trace : X →ₗ[ℝ] H) (free : X →ₗ[ℝ] X) (p : X)
    (weak : ∀ z, ‖trace z‖ ≤ ‖z‖) (initial : ∀ z, trace (free z) = trace z)
    (growth : ∀ z, ‖free z‖ ≤ 18 * ‖z‖)
    (row : ∀ M, (∀ s ∈ Icc (0 : ℝ) T, adjointRow s ≤ M) → ‖p‖ ≤ M)
    (start : ‖free p‖ ≤ 18 * adjointRow T) (exactRow : ‖trace p‖^2 = G T) :
    Propagation X H := by
  have h := initial_row ⟨by linarith [hT.1], hT.2⟩ hT.1
  exact ⟨trace, free, p, weak, initial, growth, row _ (fun s _ => adjointRow_le s),
    start.trans (mul_le_mul_of_nonneg_left h.1 (by norm_num)),
    le_of_sq_le_sq (by rw [exactRow]; exact h.2) (norm_nonneg _)⟩

def launch (x : X) : X := ‖d.trace x‖⁻¹ • d.free x

theorem floor (hx : ‖x - d.p‖ ≤ 0.4) : 1 ≤ ‖d.trace x‖ := by
  have near := d.trace_le (x - d.p)
  rw [map_sub] at near
  linarith only [near, hx, d.energy, (abs_le.mp (abs_norm_sub_norm_le (d.trace x) (d.trace d.p))).1]

theorem launch_initial (x : X) :
    d.trace (d.launch x) = NormedSpace.normalize (d.trace x) := by
  rw [launch, map_smul, d.initial]
  rfl

theorem launch_le (hx : ‖x - d.p‖ ≤ 0.4) : ‖d.launch x‖ ≤ 188 := by
  have m := d.floor hx
  have pos : 0 < ‖d.trace x‖ := by linarith
  have diff := d.free_le (x - d.p)
  rw [map_sub] at diff
  rw [launch, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ pos]
  linarith only [diff, hx, d.seed, m, le_abs_self (‖d.free x‖ - ‖d.free d.p‖),
    abs_norm_sub_norm_le (d.free x) (d.free d.p)]

theorem seed_le : ‖d.launch d.p‖ ≤ 150 := by
  have pos : 0 < ‖d.trace d.p‖ := by linarith [d.energy]
  rw [launch, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ pos]
  linarith only [d.seed, d.energy]

theorem launch_lip (hx : ‖x - d.p‖ ≤ 0.4) (hy : ‖y - d.p‖ ≤ 0.4) :
    ‖d.launch x - d.launch y‖ ≤ 206 * ‖x - y‖ := by
  have cancel (z : X) (hz : ‖z - d.p‖ ≤ 0.4) : ‖d.trace z‖ • d.launch z = d.free z := by
    rw [launch, smul_inv_smul₀ (by linarith [d.floor hz] : ‖d.trace z‖ ≠ 0)]
  have eq : ‖d.trace x‖ • (d.launch x - d.launch y) =
      d.free (x-y) + (‖d.trace y‖ - ‖d.trace x‖) • d.launch y := by
    rw [smul_sub, map_sub, sub_smul, cancel x hx, cancel y hy, sub_add_sub_cancel]
  have dist := d.trace_le (y-x)
  rw [map_sub, norm_sub_rev y] at dist
  have cost := mul_le_mul ((abs_norm_sub_norm_le _ _).trans dist) (d.launch_le hy)
    (norm_nonneg _) (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < ‖d.trace x‖ by linarith [d.floor hx])
  nth_rw 1 [← Real.norm_of_nonneg (norm_nonneg (d.trace x))]
  rw [← norm_smul, eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  linarith only [cost, d.free_le (x-y), mul_le_mul_of_nonneg_right (d.floor hx) (norm_nonneg (x-y)),
    norm_nonneg (x-y)]

end Propagation
end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.Propagation.of_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Propagation.of_row

/-- info: 'Navier.Shear.Nonlinear.Propagation.launch_lip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Propagation.launch_lip

/-- info: 'Navier.Shear.Nonlinear.branch_stress' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.branch_stress
