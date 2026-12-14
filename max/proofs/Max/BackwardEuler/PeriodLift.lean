import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Minimum lifts of attainable period defects

The domain of the period map is the allowed correction space. Its symmetric
positive definite form measures physical voltage energy in the chosen
coordinates. The target can retain redundant period coordinates.
-/

namespace Max.PeriodLift

open LinearMap (BilinForm)

set_option autoImplicit false

variable {𝕜 X U P Q : Type*} [Field 𝕜]
  [AddCommGroup X] [Module 𝕜 X] [AddCommGroup U] [Module 𝕜 U]
  [AddCommGroup P] [Module 𝕜 P]

/-- A lift realizes every actual defect and is orthogonal to the kernel of
the period map in the output metric. -/
structure IsMinimumLift (metric : BilinForm 𝕜 U) (A : U →ₗ[𝕜] P)
    (D : X →ₗ[𝕜] P) (K : X →ₗ[𝕜] U) : Prop where
  realizes : A.comp K = D
  orthogonal : ∀ x z, A z = 0 → metric z (K x) = 0

theorem IsMinimumLift.period_eq {metric : BilinForm 𝕜 U}
    {A : U →ₗ[𝕜] P} {D : X →ₗ[𝕜] P} {K : X →ₗ[𝕜] U}
    (minimum : IsMinimumLift metric A D K) (x : X) : A (K x) = D x :=
  LinearMap.congr_fun minimum.realizes x

/-- Every feasible lift adds the squared metric cost of its kernel component
to the perpendicular lift's squared cost. -/
theorem IsMinimumLift.pythagoras {metric : BilinForm 𝕜 U} (symmetric : metric.IsSymm)
    {A : U →ₗ[𝕜] P} {D : X →ₗ[𝕜] P} {K : X →ₗ[𝕜] U}
    (minimum : IsMinimumLift metric A D K) (x : X) {y : U}
    (period : A y = D x) :
    metric y y = metric (K x) (K x) + metric (y - K x) (y - K x) := by
  have inKernel : A (y - K x) = 0 := by rw [map_sub, period, minimum.period_eq, sub_self]
  have cross := minimum.orthogonal x (y - K x) inKernel
  have reverse : metric (K x) (y - K x) = 0 := by rw [symmetric.eq, cross]
  have decomposed : K x + (y - K x) = y := by abel
  calc
    metric y y = metric (K x + (y - K x)) (K x + (y - K x)) := by rw [decomposed]
    _ = metric (K x) (K x) + metric (y - K x) (y - K x) := by
      simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right, cross, reverse,
        add_zero, zero_add]

section Ordered

variable [LinearOrder 𝕜]

private theorem metric_nonnegative (metric : BilinForm 𝕜 U)
    (positive : ∀ u : U, u ≠ 0 → 0 < metric u u) (u : U) : 0 ≤ metric u u := by
  by_cases zero : u = 0
  · simp [zero]
  · exact (positive u zero).le

theorem IsMinimumLift.minimal [IsStrictOrderedRing 𝕜] {metric : BilinForm 𝕜 U} (symmetric : metric.IsSymm)
    (positive : ∀ u : U, u ≠ 0 → 0 < metric u u)
    {A : U →ₗ[𝕜] P} {D : X →ₗ[𝕜] P} {K : X →ₗ[𝕜] U}
    (minimum : IsMinimumLift metric A D K) (x : X) {y : U} (period : A y = D x) :
    metric (K x) (K x) ≤ metric y y := by
  rw [minimum.pythagoras symmetric x period]
  exact le_add_of_nonneg_right (metric_nonnegative metric positive _)

theorem IsMinimumLift.unique {metric : BilinForm 𝕜 U}
    (positive : ∀ u : U, u ≠ 0 → 0 < metric u u)
    {A : U →ₗ[𝕜] P} {D : X →ₗ[𝕜] P} {K J : X →ₗ[𝕜] U}
    (left : IsMinimumLift metric A D K) (right : IsMinimumLift metric A D J) :
    K = J := by
  ext x
  have inKernel : A (K x - J x) = 0 := by
    rw [map_sub, left.period_eq, right.period_eq, sub_self]
  apply sub_eq_zero.mp
  by_contra unequal
  have cost := positive (K x - J x) unequal
  rw [LinearMap.BilinForm.sub_right,
    left.orthogonal x (K x - J x) inKernel, right.orthogonal x (K x - J x) inKernel,
    sub_self] at cost
  exact (lt_irrefl _) cost

/-- Range inclusion is exactly the feasibility condition. The positive
metric supplies a rational or real linear minimum lift via the kernel's
orthogonal complement. No inverse on all period coordinates is needed. -/
theorem minimum_lift_exists_iff [FiniteDimensional 𝕜 U] (metric : BilinForm 𝕜 U)
    (symmetric : metric.IsSymm) (positive : ∀ u : U, u ≠ 0 → 0 < metric u u)
    (A : U →ₗ[𝕜] P) (D : X →ₗ[𝕜] P) :
    (∃ K, IsMinimumLift metric A D K) ↔ LinearMap.range D ≤ LinearMap.range A := by
  constructor
  · rintro ⟨K, minimum⟩ _ ⟨x, rfl⟩
    exact ⟨K x, minimum.period_eq x⟩
  · intro attainable
    let complement := metric.orthogonal (LinearMap.ker A)
    have orthogonalCompl : IsCompl (LinearMap.ker A) complement := by
      apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint symmetric.isRefl).2
      apply Submodule.disjoint_def.mpr
      intro y kernel orthogonal
      by_contra nonzero
      have perpendicular := (LinearMap.BilinForm.mem_orthogonal_iff.mp orthogonal) y kernel
      exact (ne_of_gt (positive y nonzero)) perpendicular
    let restrictA : complement →ₗ[𝕜] LinearMap.range A :=
      (A.comp complement.subtype).codRestrict (LinearMap.range A) (fun u => ⟨u.val, rfl⟩)
    have inj : Function.Injective restrictA := by
      apply (injective_iff_map_eq_zero restrictA).2
      intro u zero
      have inKernel : u.val ∈ LinearMap.ker A := by
        exact LinearMap.mem_ker.mpr (congrArg Subtype.val zero)
      exact Subtype.ext (Submodule.disjoint_def.mp orthogonalCompl.disjoint u.val inKernel u.property)
    have surj : Function.Surjective restrictA := by
      intro p
      obtain ⟨u, equation⟩ := p.property
      obtain ⟨z, y, kernel, allowed, decomposition⟩ :=
        Submodule.codisjoint_iff_exists_add_eq.mp orthogonalCompl.codisjoint u
      refine ⟨⟨y, allowed⟩, Subtype.ext ?_⟩
      change A y = p.val
      rw [← equation, ← decomposition, map_add, LinearMap.mem_ker.mp kernel, zero_add]
    let inverse := (LinearEquiv.ofBijective restrictA ⟨inj, surj⟩).symm
    let target := D.codRestrict (LinearMap.range A) (fun x => attainable ⟨x, rfl⟩)
    let K := complement.subtype.comp (inverse.toLinearMap.comp target)
    refine ⟨K, ⟨?_, ?_⟩⟩
    · ext x
      exact congrArg Subtype.val (inverse.symm_apply_apply (target x))
    · intro x z kernel
      exact (LinearMap.BilinForm.mem_orthogonal_iff.mp (inverse (target x)).property) z
        (LinearMap.mem_ker.mpr kernel)

/-- There exists a feasible lift meeting a squared threshold exactly when the
minimum lift meets it. This equivalence applies per mesh pair with the
same physical threshold under independent refinement. -/
theorem IsMinimumLift.bound_iff [IsStrictOrderedRing 𝕜] {metric : BilinForm 𝕜 U} (symmetric : metric.IsSymm)
    (positive : ∀ u : U, u ≠ 0 → 0 < metric u u)
    {A : U →ₗ[𝕜] P} {D : X →ₗ[𝕜] P} {K : X →ₗ[𝕜] U}
    (minimum : IsMinimumLift metric A D K) (inputMetric : BilinForm 𝕜 X) (boundSq : 𝕜) :
    (∃ J : X →ₗ[𝕜] U, A.comp J = D ∧
      ∀ x, metric (J x) (J x) ≤ boundSq * inputMetric x x) ↔
    (∀ x, metric (K x) (K x) ≤ boundSq * inputMetric x x) := by
  constructor
  · rintro ⟨J, realizes, bound⟩ x
    exact (minimum.minimal symmetric positive x (LinearMap.congr_fun realizes x)).trans (bound x)
  · exact fun bound => ⟨K, minimum.realizes, bound⟩

end Ordered

/-- An injective change of period coordinates, including adding dependent rows,
preserves the admissible lifts and their metric minimum. -/
theorem minimum_lift_change_coordinates [AddCommGroup Q] [Module 𝕜 Q]
    (T : P →ₗ[𝕜] Q) (injective : Function.Injective T) (metric : BilinForm 𝕜 U)
    (A : U →ₗ[𝕜] P) (D : X →ₗ[𝕜] P) (K : X →ₗ[𝕜] U) :
    IsMinimumLift metric (T.comp A) (T.comp D) K ↔ IsMinimumLift metric A D K := by
  constructor
  · intro minimum
    refine ⟨?_, ?_⟩
    · ext x
      exact injective (minimum.period_eq x)
    · intro x z kernel
      exact minimum.orthogonal x z (by simp [kernel])
  · intro minimum
    refine ⟨?_, ?_⟩
    · ext x
      exact congrArg T (minimum.period_eq x)
    · intro x z kernel
      apply minimum.orthogonal x z
      exact injective (kernel.trans (T.map_zero).symm)

end Max.PeriodLift

/-- info: 'Max.PeriodLift.minimum_lift_exists_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.PeriodLift.minimum_lift_exists_iff

/-- info: 'Max.PeriodLift.IsMinimumLift.pythagoras' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.PeriodLift.IsMinimumLift.pythagoras

/-- info: 'Max.PeriodLift.minimum_lift_change_coordinates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Max.PeriodLift.minimum_lift_change_coordinates
