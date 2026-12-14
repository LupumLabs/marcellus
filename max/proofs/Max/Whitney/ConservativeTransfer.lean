import Max.BackwardEuler.PeriodLift
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Conservative transfers with a squared energy budget

The observations of two state spaces take values in a shared space. The
dual criterion compares the energies of the metric representatives of each
observation functional.
-/

namespace Max.ConservativeTransfer

open LinearMap (BilinForm)
open Max.PeriodLift (IsMinimumLift minimum_lift_exists_iff)

set_option autoImplicit false

variable {𝕜 X Y P : Type*} [Field 𝕜] [LinearOrder 𝕜]
  [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]
  [AddCommGroup P] [Module 𝕜 P]

private theorem metric_nonnegative {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (metric : BilinForm 𝕜 V) (positive : ∀ v : V, v ≠ 0 → 0 < metric v v)
    (v : V) : 0 ≤ metric v v := by
  by_cases zero : v = 0
  · simp [zero]
  · exact (positive v zero).le

variable [IsStrictOrderedRing 𝕜]

private theorem dual_probe_le_of_transfer (M : BilinForm 𝕜 X) (N : BilinForm 𝕜 Y)
    (symmetricN : N.IsSymm) (positiveM : ∀ x : X, x ≠ 0 → 0 < M x x)
    (positiveN : ∀ y : Y, y ≠ 0 → 0 < N y y)
    (A : X →ₗ[𝕜] P) (B : Y →ₗ[𝕜] P) (φ : Module.Dual 𝕜 P) (a : X) (b : Y)
    (representsA : ∀ x, M a x = φ (A x)) (representsB : ∀ y, N b y = φ (B y))
    (g : 𝕜) (nonnegativeG : 0 ≤ g) (T : X →ₗ[𝕜] Y) (realizes : B.comp T = A)
    (bounded : ∀ x, N (T x) (T x) ≤ g * M x x) : M a a ≤ g * N b b := by
  by_cases zero : a = 0
  · rw [zero, BilinForm.zero_left]
    exact mul_nonneg nonnegativeG (metric_nonnegative N positiveN b)
  have paired : M a a = N b (T a) := by
    rw [representsA, representsB]
    exact congrArg φ (LinearMap.congr_fun realizes a).symm
  have squared : (M a a) ^ 2 ≤ M a a * (g * N b b) := calc
    (M a a) ^ 2 = (N b (T a)) ^ 2 := by rw [paired]
    _ ≤ N b b * N (T a) (T a) :=
      N.apply_sq_le_of_symm (metric_nonnegative N positiveN) (BilinForm.isSymm_iff.mp symmetricN)
        b (T a)
    _ ≤ N b b * (g * M a a) :=
      mul_le_mul_of_nonneg_left (bounded a) (metric_nonnegative N positiveN b)
    _ = M a a * (g * N b b) := by ac_rfl
  exact le_of_mul_le_mul_left (by simpa only [pow_two] using squared) (positiveM a zero)

/-- A single observation functional with a strict energy gap rules out every
transfer meeting the budget. Only its two metric representatives are needed. -/
theorem no_bounded_transfer_of_dual_probe (M : BilinForm 𝕜 X) (N : BilinForm 𝕜 Y)
    (symmetricN : N.IsSymm) (positiveM : ∀ x : X, x ≠ 0 → 0 < M x x)
    (positiveN : ∀ y : Y, y ≠ 0 → 0 < N y y)
    (A : X →ₗ[𝕜] P) (B : Y →ₗ[𝕜] P) (φ : Module.Dual 𝕜 P) (a : X) (b : Y)
    (representsA : ∀ x, M a x = φ (A x)) (representsB : ∀ y, N b y = φ (B y))
    (g : 𝕜) (nonnegativeG : 0 ≤ g) (exceeds : g * N b b < M a a) :
    ¬ ∃ T : X →ₗ[𝕜] Y, B.comp T = A ∧ ∀ x, N (T x) (T x) ≤ g * M x x := by
  rintro ⟨T, realizes, bounded⟩
  exact (not_lt_of_ge (dual_probe_le_of_transfer M N symmetricN positiveM positiveN A B φ a b
    representsA representsB g nonnegativeG T realizes bounded)) exceeds

/-- The dual inequality makes every requested observation attainable. The
minimum lift then meets the budget because each of its outputs is the metric
representative of some observation functional. -/
theorem exists_bounded_minimum_transfer [FiniteDimensional 𝕜 Y]
    (M : BilinForm 𝕜 X) (N : BilinForm 𝕜 Y) (symmetricM : M.IsSymm) (symmetricN : N.IsSymm)
    (positiveM : ∀ x : X, x ≠ 0 → 0 < M x x) (positiveN : ∀ y : Y, y ≠ 0 → 0 < N y y)
    (A : X →ₗ[𝕜] P) (B : Y →ₗ[𝕜] P)
    (adjointA : Module.Dual 𝕜 P →ₗ[𝕜] X) (adjointB : Module.Dual 𝕜 P →ₗ[𝕜] Y)
    (representsA : ∀ φ x, M (adjointA φ) x = φ (A x))
    (representsB : ∀ φ y, N (adjointB φ) y = φ (B y))
    (g : 𝕜) (nonnegativeG : 0 ≤ g)
    (dualBound : ∀ φ, M (adjointA φ) (adjointA φ) ≤ g * N (adjointB φ) (adjointB φ)) :
    ∃ T : X →ₗ[𝕜] Y, IsMinimumLift N B A T ∧ ∀ x, N (T x) (T x) ≤ g * M x x := by
  have attainable : LinearMap.range A ≤ LinearMap.range B := by
    rintro _ ⟨x, rfl⟩
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (LinearMap.range B) (A x)).1
    intro φ annihilates
    have zeroB : N (adjointB φ) (adjointB φ) = 0 := by
      rw [representsB]
      exact (Submodule.mem_dualAnnihilator _).1 annihilates _ ⟨adjointB φ, rfl⟩
    have zeroA : adjointA φ = 0 := by
      by_contra nonzero
      have bound := dualBound φ
      rw [zeroB, mul_zero] at bound
      exact (not_lt_of_ge bound) (positiveM _ nonzero)
    rw [← representsA, zeroA, BilinForm.zero_left]
  obtain ⟨T, minimum⟩ := (minimum_lift_exists_iff N symmetricN positiveN B A).2 attainable
  refine ⟨T, minimum, fun x => ?_⟩
  by_cases zero : T x = 0
  · rw [zero, BilinForm.zero_left]
    exact mul_nonneg nonnegativeG (metric_nonnegative M positiveM x)
  have inAnnihilator : N (T x) ∈ (LinearMap.ker B).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro z inKernel
    exact (symmetricN.eq (T x) z).trans (minimum.orthogonal x z (LinearMap.mem_ker.mp inKernel))
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at inAnnihilator
  obtain ⟨φ, factors⟩ := inAnnihilator
  have pairings (z : Y) : N (adjointB φ) z = N (T x) z :=
    (representsB φ z).trans (LinearMap.congr_fun factors z)
  have output : adjointB φ = T x := by
    apply sub_eq_zero.mp
    by_contra unequal
    have cost := positiveN _ unequal
    rw [BilinForm.sub_left, pairings, sub_self] at cost
    exact (lt_irrefl _) cost
  have paired : M (adjointA φ) x = N (T x) (T x) := by
    rw [representsA, ← minimum.period_eq x, ← representsB, output]
  have squared : (N (T x) (T x)) ^ 2 ≤ N (T x) (T x) * (g * M x x) := calc
    (N (T x) (T x)) ^ 2 = (M (adjointA φ) x) ^ 2 := by rw [paired]
    _ ≤ M (adjointA φ) (adjointA φ) * M x x :=
      M.apply_sq_le_of_symm (metric_nonnegative M positiveM) (BilinForm.isSymm_iff.mp symmetricM)
        (adjointA φ) x
    _ ≤ (g * N (T x) (T x)) * M x x :=
      mul_le_mul_of_nonneg_right (by simpa only [output] using dualBound φ)
        (metric_nonnegative M positiveM x)
    _ = N (T x) (T x) * (g * M x x) := by ac_rfl
  exact le_of_mul_le_mul_left (by simpa only [pow_two] using squared) (positiveN _ zero)

/-- Exact conservation under the budget is equivalent to the dual energy
inequality on all observation functionals. For finite-dimensional state
spaces, the representatives come from composing each observation dual map
with the inverse of the corresponding metric's `BilinForm.toDual`. -/
theorem exists_bounded_transfer_iff [FiniteDimensional 𝕜 Y]
    (M : BilinForm 𝕜 X) (N : BilinForm 𝕜 Y) (symmetricM : M.IsSymm) (symmetricN : N.IsSymm)
    (positiveM : ∀ x : X, x ≠ 0 → 0 < M x x) (positiveN : ∀ y : Y, y ≠ 0 → 0 < N y y)
    (A : X →ₗ[𝕜] P) (B : Y →ₗ[𝕜] P)
    (adjointA : Module.Dual 𝕜 P →ₗ[𝕜] X) (adjointB : Module.Dual 𝕜 P →ₗ[𝕜] Y)
    (representsA : ∀ φ x, M (adjointA φ) x = φ (A x))
    (representsB : ∀ φ y, N (adjointB φ) y = φ (B y))
    (g : 𝕜) (nonnegativeG : 0 ≤ g) :
    (∃ T : X →ₗ[𝕜] Y, B.comp T = A ∧ ∀ x, N (T x) (T x) ≤ g * M x x) ↔
      ∀ φ, M (adjointA φ) (adjointA φ) ≤ g * N (adjointB φ) (adjointB φ) := by
  constructor
  · rintro ⟨T, realizes, bounded⟩ φ
    exact dual_probe_le_of_transfer M N symmetricN positiveM positiveN A B φ (adjointA φ)
      (adjointB φ) (representsA φ) (representsB φ) g nonnegativeG T realizes bounded
  · intro dualBound
    obtain ⟨T, minimum, bounded⟩ := exists_bounded_minimum_transfer M N symmetricM symmetricN
      positiveM positiveN A B adjointA adjointB representsA representsB g nonnegativeG dualBound
    exact ⟨T, minimum.realizes, bounded⟩

end Max.ConservativeTransfer

/-- info: 'Max.ConservativeTransfer.exists_bounded_minimum_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ConservativeTransfer.exists_bounded_minimum_transfer

/-- info: 'Max.ConservativeTransfer.exists_bounded_transfer_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ConservativeTransfer.exists_bounded_transfer_iff

/-- info: 'Max.ConservativeTransfer.no_bounded_transfer_of_dual_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.ConservativeTransfer.no_bounded_transfer_of_dual_probe
