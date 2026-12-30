import Max.Hypotheses.PolyMax.Energy.Curvature.Laplacian

/-! # Gaussian curvature and the sharp subharmonicity defect

At a regular point of the potential put S = ‖F‖ and L = −∇ log S.
The divergence of L is twice the Gaussian curvature. The Laplacian of
√S vanishes precisely when the equipotential is umbilic and the
tangential part of L vanishes.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics Curvature Laplacian

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

/-- Curvature defect as a sum of nonnegative terms. -/
theorem gaussian_defect (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0) :
    ‖level p q x‖ ^ 2 / 2 - 2 * gaussian p q x =
      energy (deviator (normal p q x) (shape p q x)) +
        ‖tangent (normal p q x) (level p q x)‖ ^ 2 / 2 := by
  rw [level_eq_normalized q away, norm_neg, map_neg, norm_neg]
  exact defect (normal_unit nz) (normalized_symm q away) (normalized_trace q away)

theorem gaussian_le (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0) :
    gaussian p q x ≤ ‖level p q x‖ ^ 2 / 4 := by
  have h : 0 ≤ ‖level p q x‖ ^ 2 / 2 - 2 * gaussian p q x := by
    rw [gaussian_defect away nz]
    exact add_nonneg (energy_nonneg _) (by positivity)
  linarith

theorem laplacian_norm_rpow_nonneg (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0)
    {a : ℝ} (ha : 1 / 2 ≤ a) : 0 ≤ (Δ fun y => ‖field p q y‖ ^ a) x := by
  rw [laplacian_norm_rpow away nz]
  have h := mul_le_mul_of_nonneg_right ha (sq_nonneg ‖level p q x‖)
  exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg _) _))
    (by linarith [gaussian_le away nz])

theorem laplacian_sqrt_norm (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0) :
    (Δ fun y => Real.sqrt ‖field p q y‖) x =
      Real.sqrt ‖field p q x‖ / 2 *
        (energy (deviator (normal p q x) (shape p q x)) +
          ‖tangent (normal p q x) (level p q x)‖ ^ 2 / 2) := by
  simp only [Real.sqrt_eq_rpow]
  rw [laplacian_norm_rpow away nz, ← gaussian_defect away nz]
  ring

theorem laplacian_sqrt_norm_nonneg (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0) :
    0 ≤ (Δ fun y => Real.sqrt ‖field p q y‖) x := by
  simp only [Real.sqrt_eq_rpow]
  exact laplacian_norm_rpow_nonneg away nz le_rfl

theorem Curvature.energy_eq_zero {B : End} : energy B = 0 ↔ B = 0 := by
  constructor
  · intro h
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    have eq (i) : B (e i) = 0 := by
      have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h i
        (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hb)
    apply LinearMap.ext
    intro v
    have hv := congrArg B (e.sum_repr v)
    simpa [eq] using hv.symm
  rintro rfl
  simp [energy]

/-- Equality in the square-root inequality is the simultaneous vanishing
of the trace-free shape and tangential logarithmic gradient. -/
theorem laplacian_sqrt_norm_eq_zero (away : ∀ i, x ≠ p i) (nz : field p q x ≠ 0) :
    (Δ fun y => Real.sqrt ‖field p q y‖) x = 0 ↔
      shape p q x = (tr (shape p q x) / 2) • tangent (normal p q x) ∧
      tangent (normal p q x) (level p q x) = 0 := by
  have pos := div_pos (Real.sqrt_pos_of_pos (norm_pos_iff.mpr nz)) (by norm_num : (0 : ℝ) < 2)
  rw [laplacian_sqrt_norm away nz, mul_eq_zero, or_iff_right pos.ne',
    add_eq_zero_iff_of_nonneg (energy_nonneg _) (by positivity), energy_eq_zero,
    deviator, sub_eq_zero]
  simp

end
end Max.Hypotheses.PolyMax.Energy
