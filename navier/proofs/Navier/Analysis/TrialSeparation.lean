import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Separation from one trial direction

A quadratic form bound on the orthogonal complement of a trial vector
transfers to the complement of any eigenvector above that bound. The
argument needs no estimate on the angle between the two vectors.
-/

namespace Navier.Analysis

open ContinuousLinearMap Module.End
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : E →L[ℝ] E} {u v : E} {d b μ : ℝ}

/-- Subtract a multiple of the eigenvector to land in the trial complement.
The subtracted component has Rayleigh quotient above the cap. -/
theorem trial_complement_bound (sym : M.toLinearMap.IsSymmetric)
    (cap : ∀ x : E, ⟪u, x⟫_ℝ = 0 → ⟪x, M x⟫_ℝ ≤ d * ‖x‖ ^ 2)
    (hv : ‖v‖ = 1) (eig : M v = μ • v) (large : d < μ)
    (x : E) (hx : ⟪v, x⟫_ℝ = 0) : ⟪x, M x⟫_ℝ ≤ d * ‖x‖ ^ 2 := by
  have ne : ⟪u, v⟫_ℝ ≠ 0 := by
    intro h
    have bad := cap v h
    rw [eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow,
      mul_one, mul_one] at bad
    exact large.not_ge bad
  let c := ⟪u, x⟫_ℝ / ⟪u, v⟫_ℝ
  have h := cap (x - c • v) (by
    rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ ne, sub_self])
  have cross : ⟪v, M x⟫_ℝ = 0 := by
    rw [show ⟪v, M x⟫_ℝ = ⟪M v, x⟫_ℝ from (sym v x).symm, eig, real_inner_smul_left,
      hx, mul_zero]
  have orth : ⟪x, v⟫_ℝ = 0 := (real_inner_comm _ _).trans hx
  rw [map_sub, map_smul, eig, inner_sub_left, inner_sub_right, inner_sub_right,
    norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  simp only [real_inner_smul_right, real_inner_smul_left, cross, orth, real_inner_self_eq_norm_sq,
    hv, one_pow, mul_one, mul_zero, sub_zero, zero_sub] at h
  linarith only [h, mul_le_mul_of_nonneg_right large.le (sq_nonneg c)]

/-- A lower bound on the leading eigenvalue and a trial complement cap
give a coercivity constant for the reduced solve on the true complement. -/
theorem trial_coercive (sym : M.toLinearMap.IsSymmetric)
    (cap : ∀ x : E, ⟪u, x⟫_ℝ = 0 → ⟪x, M x⟫_ℝ ≤ d * ‖x‖ ^ 2)
    (hv : ‖v‖ = 1) (eig : M v = μ • v) (gap : d < b) (high : b ≤ μ)
    (x : E) (hx : ⟪v, x⟫_ℝ = 0) : (b - d) * ‖x‖ ^ 2 ≤ ⟪x, μ • x - M x⟫_ℝ := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sub_mul]
  exact sub_le_sub (mul_le_mul_of_nonneg_right high (sq_nonneg _))
    (trial_complement_bound sym cap hv eig (gap.trans_le high) x hx)

/-- All eigenvectors above the trial complement cap lie on a single line.
In particular the leading eigenvalue is simple when it exceeds the cap. -/
theorem trial_eigenvector_unique (sym : M.toLinearMap.IsSymmetric)
    (cap : ∀ x : E, ⟪u, x⟫_ℝ = 0 → ⟪x, M x⟫_ℝ ≤ d * ‖x‖ ^ 2)
    (hv : ‖v‖ = 1) (eig : M v = μ • v) (large : d < μ)
    {ν : ℝ} (high : d < ν) (x : E) (hx : M x = ν • x) :
    x = ⟪v, x⟫_ℝ • v := by
  let c := ⟪v, x⟫_ℝ
  let y := x - c • v
  have orth : ⟪v, y⟫_ℝ = 0 := by
    rw [show y = x - c • v from rfl, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hv, one_pow, mul_one, sub_self]
  have orth' : ⟪y, v⟫_ℝ = 0 := (real_inner_comm _ _).trans orth
  have self : ⟪y, x⟫_ℝ = ‖y‖ ^ 2 := by
    conv_lhs => rhs; rw [show x = y + c • v from (sub_add_cancel _ _).symm]
    rw [inner_add_right, real_inner_smul_right, orth', mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
  have eq : ⟪y, M y⟫_ℝ = ν * ‖y‖ ^ 2 := by
    conv_lhs => rhs; rw [show M y = M (x - c • v) from rfl, map_sub, map_smul, eig, hx]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      orth', self, mul_zero, mul_zero, sub_zero]
  have bound := trial_complement_bound sym cap hv eig large y orth
  rw [eq] at bound
  exact sub_eq_zero.mp (show y = 0 from by
    by_contra ne
    exact (mul_lt_mul_of_pos_right high (sq_pos_of_pos (norm_pos_iff.mpr ne))).not_ge bound)

private theorem quad_abs_le (T : E →L[ℝ] E) (x : E) :
    |⟪T x, x⟫_ℝ| ≤ ‖T‖ * ‖x‖ ^ 2 := by
  rw [sq, ← mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg _))

private theorem positive_norm_spectrum [Nontrivial E] {T : E →L[ℝ] E}
    (sym : T.toLinearMap.IsSymmetric) (pos : ∀ x : E, 0 ≤ ⟪T x, x⟫_ℝ) :
    ‖T‖ ∈ spectrum ℝ T := by
  by_contra bad
  obtain ⟨ε, he, le⟩ := T.rayleighQuotient_le_of_norm_mem_resolventSet
    (spectrum.mem_resolventSet_iff.mpr (spectrum.notMem_iff.mp bad))
  have bound (x : E) : |T.rayleighQuotient x| ≤ ‖T‖ - ε := by
    have h : 0 ≤ T.rayleighQuotient x :=
      div_nonneg (pos x) (sq_nonneg _)
    rw [abs_of_nonneg h]
    exact le x
  exact (sub_lt_self ‖T‖ he).not_ge ((T.norm_eq_iSup_rayleighQuotient sym).trans_le
    (ciSup_le bound))

/-- A trial above the scalar background guarantees attainment for a
self-adjoint compact perturbation. Shift by the operator norm to put the
upper spectral edge at the norm of a positive operator, then use the
Fredholm alternative after subtracting the shifted scalar background. -/
theorem trial_leading_eigenpair [CompleteSpace E] {r : ℝ} (sym : M.toLinearMap.IsSymmetric)
    (compact : IsCompactOperator (M - r • (1 : E →L[ℝ] E)))
    (hu : ‖u‖ = 1) (above : r < ⟪u, M u⟫_ℝ) :
    ∃ (μ : ℝ) (v : E), ‖v‖ = 1 ∧ M v = μ • v ∧ ⟪u, M u⟫_ℝ ≤ μ ∧
      ∀ x : E, ⟪x, M x⟫_ℝ ≤ μ * ‖x‖ ^ 2 := by
  letI : Nontrivial E := ⟨u, 0, fun h => by simp [h] at hu⟩
  let T := M + ‖M‖ • (1 : E →L[ℝ] E)
  let μ := ‖T‖ - ‖M‖
  have form (x : E) : ⟪T x, x⟫_ℝ = ⟪M x, x⟫_ℝ + ‖M‖ * ‖x‖ ^ 2 := by
    change ⟪M x + ‖M‖ • x, x⟫_ℝ = _
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have pos (x : E) : 0 ≤ ⟪T x, x⟫_ℝ := by
    rw [form]
    linarith only [(abs_le.mp (quad_abs_le M x)).1]
  have upper (x : E) : ⟪x, M x⟫_ℝ ≤ μ * ‖x‖ ^ 2 := by
    have h := (abs_le.mp (quad_abs_le T x)).2
    rw [form] at h
    rw [real_inner_comm, show μ = ‖T‖ - ‖M‖ from rfl, sub_mul]
    exact le_sub_iff_add_le.mpr h
  have lower : ⟪u, M u⟫_ℝ ≤ μ := by simpa only [hu, one_pow, mul_one] using upper u
  have symT : T.toLinearMap.IsSymmetric :=
    sym.add (LinearMap.IsSymmetric.smul (c := ‖M‖) rfl .id)
  have spec : μ - r ∈ spectrum ℝ (M - r • (1 : E →L[ℝ] E)) := by
    have h := positive_norm_spectrum symT pos
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at h ⊢
    convert h using 2
    simp only [μ, T, sub_smul]
    abel
  have ne := (sub_pos.mpr (above.trans_le lower)).ne'
  have eig := (compact.hasEigenvalue_iff_mem_spectrum ne).mpr spec
  obtain ⟨x, hx, nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hasEigenvalue_iff.mp eig)
  rw [mem_eigenspace_iff] at hx
  change M x - r • x = (μ - r) • x at hx
  rw [sub_smul, sub_left_inj] at hx
  refine ⟨μ, ‖x‖⁻¹ • x, ?_, ?_, lower, upper⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr nx)]
  rw [map_smul, hx, smul_comm]

end
end Navier.Analysis

/-- info: 'Navier.Analysis.trial_complement_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.trial_complement_bound

/-- info: 'Navier.Analysis.trial_coercive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.trial_coercive

/-- info: 'Navier.Analysis.trial_eigenvector_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.trial_eigenvector_unique

/-- info: 'Navier.Analysis.trial_leading_eigenpair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.trial_leading_eigenpair
