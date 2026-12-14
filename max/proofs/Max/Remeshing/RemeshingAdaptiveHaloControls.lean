import Max.Remeshing.RemeshingAdaptiveHaloObservations

/-!
# Rational controls for exact and partially affordable observation groups

The first two coordinates are separate observation groups. The final coordinate
is an independent preference in their common kernel.
-/

namespace Max.RemeshingAdaptiveHalo.RationalControl

open LinearMap (BilinForm)
open PassiveFeedback (IsMetric productForm productForm_apply)

set_option autoImplicit false

abbrev State := ℚ × ℚ × ℚ

private def unit : BilinForm ℚ ℚ := LinearMap.mul ℚ ℚ
def mass : BilinForm ℚ State := productForm unit (productForm unit unit)

theorem metric : IsMetric mass where
  symm := ⟨fun x y => by
    change x.1*y.1 + (x.2.1*y.2.1 + x.2.2*y.2.2) = y.1*x.1 + (y.2.1*x.2.1 + y.2.2*x.2.2)
    ring⟩
  pos := by
    rintro ⟨a, b, c⟩ nonzero
    change 0 < a*a + (b*b + c*c)
    contrapose! nonzero
    have az : a * a = 0 := by linarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c]
    have bz : b * b = 0 := by linarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c]
    have cz : c * c = 0 := by linarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c]
    simp [mul_self_eq_zero.mp az, mul_self_eq_zero.mp bz, mul_self_eq_zero.mp cz]

private def first : State →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ (ℚ × ℚ)
private def second : State →ₗ[ℚ] ℚ := (LinearMap.fst ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ))
private def target : State := (1, 2, 1)

/-- Request coordinates one and two in order, then the remaining third coordinate. -/
noncomputable def output (b : ℚ) : State := select metric b [first, second] target target

/-- The certified minimum solves recover the coordinate increments of this example. -/
theorem output_formula (b : ℚ) :
    output b = allocate mass b [(1, 0, 0), (0, 2, 0), (0, 0, 1)] := by
  have r₁ : representative metric first.ker target = (1, 0, 0) := by
    apply representative_eq_of_orthogonal
    · change (1 : ℚ) - 1 = 0
      norm_num
    · intro z hz
      change 1*z.1 + (0*z.2.1 + 0*z.2.2) = 0
      simp [show z.1 = 0 from hz]
  have r₂ : representative metric (first.ker ⊓ second.ker) target = (1, 2, 0) := by
    apply representative_eq_of_orthogonal
    · constructor
      · change (1 : ℚ) - 1 = 0
        norm_num
      · change (2 : ℚ) - 2 = 0
        norm_num
    · intro z hz
      change 1*z.1 + (2*z.2.1 + 0*z.2.2) = 0
      simp [show z.1 = 0 from hz.1, show z.2.1 = 0 from hz.2]
  simp only [output, select, selectKernels, directions, List.map_cons, List.map_nil,
    increments, remainingKernel, List.foldl_cons, List.foldl_nil, top_inf_eq, representative_top,
    r₁, r₂, sub_zero, List.cons_append, List.nil_append]
  norm_num [target, Prod.mk_sub_mk]

/-- At budget two the first observation is exact. The clipped second coordinate
costs one quarter, leaving three quarters for the preferred third direction.
Budget five buys both observations, and budget six buys the full vector. -/
theorem budget_cases :
    output 2 = (1, 1/2, 3/4) ∧ mass (output 2) (output 2) = 29/16 ∧
    output 5 = (1, 2, 0) ∧ output 6 = (1, 2, 1) := by
  simp only [output_formula]
  norm_num [allocate, clip, mass, productForm_apply, unit, Prod.smul_mk, Prod.mk_add_mk]

end Max.RemeshingAdaptiveHalo.RationalControl

/-- info: 'Max.RemeshingAdaptiveHalo.RationalControl.budget_cases' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAdaptiveHalo.RationalControl.budget_cases
