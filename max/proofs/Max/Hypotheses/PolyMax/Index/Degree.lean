import Max.Hypotheses.PolyMax.Index.Degree.Local

/-! # Global index balance for a compact perturbation of the identity

For a twice continuously differentiable map on three-space, equal to the
identity off a compact set, the signed count of a regular zero fiber is
one. A small product test computes the count by change of variables on
local inverse branches. The Jacobian integral identity computes the same
number without any local information.
-/

namespace Max.Hypotheses.PolyMax.Index

open MeasureTheory Finset

set_option autoImplicit false
noncomputable section

variable {g : Space → Space}

/-- Each zero contributes the sign of its Jacobian determinant. -/
theorem signed_count (smooth : ContDiff ℝ 2 g) (compact : HasCompactSupport (g - id))
    (s : Finset Space) (zeros : ∀ x, x ∈ s ↔ g x = 0)
    (regular : ∀ x ∈ s, Function.Bijective (fderiv ℝ g x)) :
    ∑ x ∈ s, orientation (fderiv ℝ g x).det = 1 := by
  obtain ⟨U, dis, br⟩ := branches smooth zeros regular
  have proper := proper_of_compact smooth.continuous compact
  obtain ⟨V, hv, sub, cover⟩ := common_target proper.isClosedMap zeros br
  obtain ⟨b, support⟩ := test_near hv
  obtain ⟨int, total⟩ := integral_test b smooth compact
  let f (y : Space) := (fderiv ℝ g y).det * test b (g y)
  have small (y) (hy : y ∉ ⋃ x ∈ s, U x) : f y = 0 := by
    have z : test b (g y) = 0 := by_contra fun h => hy (cover (support h))
    simp [f, z]
  have hg := smooth.differentiable (by norm_num)
  apply mul_right_cancel₀ (test_positive b).ne'
  rw [one_mul, sum_mul]
  calc
    _ = ∑ x ∈ s, ∫ y in U x, f y :=
      sum_congr rfl fun x hx => ((br x hx).integral hg (support.trans (sub x hx))).symm
    _ = ∫ y in ⋃ x ∈ s, U x, f y :=
      (integral_biUnion_finset s (fun x hx => (br x hx).isOpen.measurableSet) dis
        (fun _ _ => int.integrableOn)).symm
    _ = ∫ y, f y := setIntegral_eq_integral_of_forall_compl_eq_zero small
    _ = ∫ y, test b y := total

/-- There is one more orientation-preserving zero than orientation-reversing zero. -/
theorem balance (smooth : ContDiff ℝ 2 g) (compact : HasCompactSupport (g - id))
    (s : Finset Space) (zeros : ∀ x, x ∈ s ↔ g x = 0)
    (regular : ∀ x ∈ s, Function.Bijective (fderiv ℝ g x)) :
    (s.filter fun x => (fderiv ℝ g x).det < 0).card + 1 =
      (s.filter fun x => 0 < (fderiv ℝ g x).det).card := by
  have eq := signed_count smooth compact s zeros regular
  simp only [orientation, sum_sub_distrib, sum_boole] at eq
  exact_mod_cast (sub_eq_iff_eq_add'.mp eq).symm

end
end Max.Hypotheses.PolyMax.Index
