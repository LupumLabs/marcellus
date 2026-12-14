import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Abel

/-! Exact target errors and gain checks for a factor through the original residual. -/

namespace Max.ResidualTarget

set_option autoImplicit false

open LinearMap (BilinForm)

variable {K I R Z : Type*} [Field K] [AddCommGroup I] [Module K I]
  [AddCommGroup R] [Module K R] [AddCommGroup Z] [Module K Z]
  {D : I →ₗ[K] R} {T : I →ₗ[K] Z} {W : R →ₗ[K] Z}

theorem target_eq (factor : W.comp D = T) {b : R} {y : I} (solution : D y = b) : T y = W b := by
  rw [← solution]
  exact (LinearMap.congr_fun factor y).symm

/-- Existence of an exact target value still requires compatibility of the load. -/
theorem unique_target_iff_compatible (factor : W.comp D = T) (b : R) :
    (∃! value, ∃ y, D y = b ∧ T y = value) ↔ b ∈ LinearMap.range D := by
  constructor
  · rintro ⟨_, ⟨y, solution, _⟩, _⟩
    exact ⟨y, solution⟩
  · rintro ⟨y, solution⟩
    refine ⟨W b, ⟨y, solution, target_eq factor solution⟩, ?_⟩
    rintro value ⟨z, solves, observes⟩
    exact observes.symm.trans (target_eq factor solves)

theorem target_error_eq (factor : W.comp D = T) {b : R} {y : I} (solution : D y = b)
    (estimate : I) : T estimate - T y = W (D estimate - b) := by
  rw [target_eq factor solution, map_sub]
  exact congrArg (fun v => v - W b) (LinearMap.congr_fun factor estimate).symm

/-- A separately submitted output has its own discrepancy even at zero state residual. -/
theorem reported_error_eq (factor : W.comp D = T) {b : R} {y : I} (solution : D y = b)
    (estimate : I) (direct reported : Z) :
    reported - (direct + T y) =
      W (D estimate - b) + (reported - (direct + T estimate)) := by
  rw [← target_error_eq factor solution estimate]
  abel

variable [LinearOrder K] [IsStrictOrderedRing K]

private theorem energy_bound_of_adjoint (B : BilinForm K R) (C : BilinForm K Z)
    (hB : B.IsPosSemidef) (hC : C.IsPosSemidef) (W : R →ₗ[K] Z) (V : Z →ₗ[K] R)
    (adjoint : ∀ z x, B (V z) x = C z (W x)) {a : K} (nonnegative : 0 ≤ a)
    (bound : ∀ z, B (V z) (V z) ≤ a * C z z) (x : R) : C (W x) (W x) ≤ a * B x x := by
  by_cases zero : C (W x) (W x) = 0
  · rw [zero]
    exact mul_nonneg nonnegative (hB.isNonneg.nonneg x)
  have positive := lt_of_le_of_ne (hC.isNonneg.nonneg (W x)) (Ne.symm zero)
  have square : C (W x) (W x) ^ 2 ≤ C (W x) (W x) * (a * B x x) := calc
    _ = B (V (W x)) x ^ 2 := by rw [adjoint]
    _ ≤ B (V (W x)) (V (W x)) * B x x :=
      B.apply_sq_le_of_symm hB.isNonneg.nonneg (BilinForm.isSymm_iff.mp hB.isSymm) _ _
    _ ≤ (a * C (W x) (W x)) * B x x :=
      mul_le_mul_of_nonneg_right (bound (W x)) (hB.isNonneg.nonneg x)
    _ = _ := by ac_rfl
  exact le_of_mul_le_mul_left (by simpa only [pow_two] using square) positive

/-- With the adjoint identity checked, the squared gain can be verified on the target space. -/
theorem energy_bound_iff_adjoint (B : BilinForm K R) (C : BilinForm K Z)
    (hB : B.IsPosSemidef) (hC : C.IsPosSemidef) (W : R →ₗ[K] Z) (V : Z →ₗ[K] R)
    (adjoint : ∀ z x, B (V z) x = C z (W x)) {a : K} (nonnegative : 0 ≤ a) :
    (∀ x, C (W x) (W x) ≤ a * B x x) ↔ ∀ z, B (V z) (V z) ≤ a * C z z := by
  constructor
  · apply energy_bound_of_adjoint C B hC hB V W _ nonnegative
    intro x z
    rw [hC.isSymm.eq (W x) z, ← adjoint, hB.isSymm.eq (V z) x]
  · exact energy_bound_of_adjoint B C hB hC W V adjoint nonnegative

omit [IsStrictOrderedRing K] in
/-- The original-system quadratic inequality bounds a compatible correction directly. -/
theorem target_error_le (B : BilinForm K R) (C : BilinForm K Z) {a : K}
    (bound : ∀ x, C (T x) (T x) ≤ a * B (D x) (D x))
    {b : R} {y : I} (solution : D y = b) (estimate : I) :
    C (T estimate - T y) (T estimate - T y) ≤ a * B (D estimate - b) (D estimate - b) := by
  simpa only [map_sub, solution] using bound (estimate - y)

omit [IsStrictOrderedRing K] in
theorem annihilates_kernel_of_bound (B : BilinForm K R) (C : BilinForm K Z) {a : K}
    (positive : ∀ z, z ≠ 0 → 0 < C z z)
    (bound : ∀ x, C (T x) (T x) ≤ a * B (D x) (D x))
    {x : I} (hidden : D x = 0) : T x = 0 := by
  by_contra nonzero
  have inequality := bound x
  rw [hidden, BilinForm.zero_left, mul_zero] at inequality
  exact (not_lt_of_ge inequality) (positive _ nonzero)

end Max.ResidualTarget

/-- info: 'Max.ResidualTarget.unique_target_iff_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ResidualTarget.unique_target_iff_compatible

/-- info: 'Max.ResidualTarget.energy_bound_iff_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ResidualTarget.energy_bound_iff_adjoint
