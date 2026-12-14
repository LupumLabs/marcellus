import Navier.CyclicTail.PeakLedger

/-!
# Two propagations for a moving height trial

Approximate G(t)v and G(-t)*v separately. Their difference at a fixed
anchor controls the Gram residual at a time-dependent threshold.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open ContinuousLinearMap Symmetry
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {t L : ℝ} {v f b : Lattice}

private theorem undo (fixed : candidate v = v) :
    adjoint (candidateFlow t) (adjoint (weightedFlow (-t)) v) = v := by
  have proj : adjoint candidate = candidate := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [adjoint_inner_left, candidate_inner]
  have eq : (weightedFlow (-t)).comp (weightedFlow t) = 1 := by
    change weightedFlow (-t) * weightedFlow t = 1
    rw [← weightedFlow_add, neg_add_cancel]
    simp [weightedFlow]
  rw [← comp_apply, ← adjoint_comp, candidateFlow, ← comp_assoc, eq,
    show (1 : Lattice →L[ℝ] Lattice).comp candidate = candidate from rfl, proj, fixed]

/-- The inverse-adjoint error enters only the residual, where it is squared.
The trial need not be normalized or solve an eigenproblem. -/
theorem height_residual (fixed : candidate v = v) (f b : Lattice) (a L t : ℝ) :
    ‖adjoint (candidateFlow t) (candidateFlow t v) - L • v‖ ≤
      ‖weightedFlow t‖ * (‖f - a • b‖ + (‖weightedFlow t v - f‖ +
        |a| * ‖b - adjoint (weightedFlow (-t)) v‖)) + |a - L| * ‖v‖ := by
  let y := adjoint (weightedFlow (-t)) v
  let G := candidateFlow t
  have eq : G v = weightedFlow t v := by simp only [G, candidateFlow, comp_apply, fixed]
  have split : adjoint G (G v) - L • v =
      adjoint G (G v - a • y) + (a - L) • v := by
    rw [map_sub, map_smul, show adjoint G y = v from undo fixed, sub_smul]
    abel
  have diff : G v - a • y = f - a • b + (weightedFlow t v - f + a • (b - y)) := by
    rw [eq, smul_sub]
    abel
  have cap : ‖adjoint G‖ ≤ ‖weightedFlow t‖ := by
    rw [adjoint.norm_map]
    exact restricted_le _ _ candidate_le
  rw [split]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs]
  apply add_le_add_left
  refine ((adjoint G).le_of_opNorm_le cap _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [diff]
  apply (norm_add_le _ _).trans
  apply add_le_add_right
  simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le (weightedFlow t v - f) (a • (b - y))

/-- A reference height only needs forward propagation. -/
theorem candidate_reference {H : ℝ} (fixed : candidate v = v) (pos : 0 < ‖v‖)
    (growth : ‖weightedFlow t‖ ≤ 1.03) (size : ‖v‖ ≤ 1.1)
    (forward : ‖weightedFlow t v - f‖ ≤ 8 / 10 ^ 15)
    (ref : H * ‖v‖ ^ 2 ≤ ‖f‖ ^ 2 - 2 / 10 ^ 14) : H ≤ candidateGainSq t := by
  have cap := ((weightedFlow t).le_of_opNorm_le growth v).trans
    (mul_le_mul_of_nonneg_left size (by norm_num))
  obtain ⟨lo, _⟩ := abs_le.mp ((abs_norm_sub_norm_le (weightedFlow t v) f).trans forward)
  have bound := pow_le_pow_left₀ (norm_nonneg _) ((candidateFlow t).le_opNorm v) 2
  rw [candidateFlow, comp_apply, fixed, mul_pow] at bound
  apply le_of_mul_le_mul_right _ (pow_pos pos 2)
  refine le_trans ?_ bound
  linarith only [ref, cap, lo, mul_le_mul_of_nonneg_right lo
    (add_nonneg (norm_nonneg (weightedFlow t v)) (norm_nonneg f))]

/-- Scalar polynomial test with the uniform error allowances used on both
outer intervals. The two approximations may vary with time and with v. -/
theorem HeightTest.of_defect {n g d : ℝ} {u : Lattice}
    (cap : ∀ x : Lattice, ⟪u, x⟫_ℝ = 0 → ‖candidateFlow t x‖ ^ 2 ≤ 0.966 * ‖x‖ ^ 2)
    (fixed : candidate v = v) (growth : ‖weightedFlow t‖ ≤ 1.03)
    (size : ‖v‖ ≤ 1.1) (floor : n ≤ ‖v‖ ^ 2)
    (forward : ‖weightedFlow t v - f‖ ≤ 8 / 10 ^ 15)
    (backward : ‖b - adjoint (weightedFlow (-t)) v‖ ≤ 5 / 10 ^ 11)
    (gain : ‖f‖ ^ 2 ≤ g) (defect : ‖f - (1.032202914547 : ℝ) • b‖ ^ 2 ≤ d)
    (gap : 0.966 < L)
    (test : 1.01 * 1.03 ^ 2 * d + 202 * (6 / 10 ^ 11) ^ 2 +
      202 * 1.21 * (L - 1.032202914547) ^ 2 <
        (L - 0.966) * (L * n - g - 2 / 10 ^ 14)) : HeightTest t L := by
  let a : ℝ := 1.032202914547
  let z := ‖f - a • b‖
  have energy : ‖candidateFlow t v‖ ^ 2 ≤ g + 2 / 10 ^ 14 := by
    rw [candidateFlow, comp_apply, fixed]
    have bound := ((weightedFlow t).le_of_opNorm_le growth v).trans
      (mul_le_mul_of_nonneg_left size (by norm_num))
    have le := (abs_le.mp (abs_norm_sub_norm_le (weightedFlow t v) f |>.trans forward)).2
    linarith only [gain, mul_le_mul_of_nonneg_right le
      (add_nonneg (norm_nonneg (weightedFlow t v)) (norm_nonneg f)), bound,
      (abs_le.mp ((abs_norm_sub_norm_le (weightedFlow t v) f).trans forward)).1]
  have res : ‖adjoint (candidateFlow t) (candidateFlow t v) - L • v‖ ≤
      1.03 * z + 6 / 10 ^ 11 + |a - L| * 1.1 := by
    refine (height_residual fixed f b a L t).trans (add_le_add ?_
      (mul_le_mul_of_nonneg_left size (abs_nonneg _)))
    have h := mul_le_mul growth (add_le_add_right
      (add_le_add forward (mul_le_mul_of_nonneg_left backward (abs_nonneg a))) z)
      (by positivity) (by norm_num)
    apply h.trans
    norm_num [a]
    linarith
  have sq : ‖adjoint (candidateFlow t) (candidateFlow t v) - L • v‖ ^ 2 ≤
      1.01 * 1.03 ^ 2 * d + 202 * (6 / 10 ^ 11) ^ 2 + 202 * 1.21 * (L - a) ^ 2 := by
    have young (x y w : ℝ) :
        (x + y + w) ^ 2 ≤ 1.01 * x ^ 2 + 202 * y ^ 2 + 202 * w ^ 2 := by
      linarith only [sq_nonneg (x - 100 * (y + w)), sq_nonneg (y - w)]
    refine (pow_le_pow_left₀ (norm_nonneg _) res 2).trans ((young _ _ _).trans ?_)
    rw [mul_pow, mul_pow, sq_abs, sub_sq_comm a L]
    change z ^ 2 ≤ d at defect
    linarith only [defect]
  refine ⟨gap, u, v, cap, ?_⟩
  have base := sub_le_sub energy (mul_le_mul_of_nonneg_left floor
    (by linarith only [gap] : 0 ≤ L))
  linarith only [sq.trans_lt test, mul_le_mul_of_nonneg_left base (sub_pos.mpr gap).le]

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.height_residual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.height_residual

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.HeightTest.of_defect' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.HeightTest.of_defect

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.candidate_reference' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.candidate_reference
