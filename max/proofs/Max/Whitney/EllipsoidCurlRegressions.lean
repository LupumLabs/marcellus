import Max.Whitney.EllipsoidCurlAdmission
import Mathlib.Tactic.NormNum

/-! Exact controls for two ways of losing correlation during reduction. -/

namespace Max.EllipsoidCurlRegressions

set_option autoImplicit false

open LinearMap (BilinForm)
open WorkCurlCondensation (StationarySection sumForm sumForm_isPosSemidef)
open EllipsoidCurlAdmission (upperPencil admits_of_upperPencil image_iff)

private def squareForm : BilinForm ℚ ℚ := LinearMap.mul ℚ ℚ

private theorem squareForm_psd : squareForm.IsPosSemidef :=
  ⟨⟨mul_comm⟩, ⟨mul_self_nonneg⟩⟩

private def diskForm : BilinForm ℚ (ℚ × ℚ) := sumForm squareForm squareForm

private def visible : ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ

private def diagonal : ℚ →ₗ[ℚ] ℚ × ℚ := LinearMap.id.prod LinearMap.id

private def axisSection : StationarySection diskForm visible where
  lift := LinearMap.inl ℚ ℚ ℚ
  project _ := rfl
  stationary w k hk := by
    change k.1 = 0 at hk
    change w * k.1 + 0 * k.2 = 0
    simp only [hk, mul_zero, zero_mul, add_zero]

/-- A right inverse can report its own metric exactly and still miss a true
boundary point of the projected ellipsoid. -/
theorem right_inverse_misses_boundary :
    visible.comp diagonal = LinearMap.id ∧
      1 < diskForm (diagonal 1) (diagonal 1) ∧
      ∃ z, visible z = 1 ∧ diskForm z z ≤ 1 := by
  refine ⟨LinearMap.ext fun _ => rfl, ?_, ?_⟩
  · change (1 : ℚ) < 1 * 1 + 1 * 1
    norm_num
  · apply (image_iff axisSection (sumForm_isPosSemidef squareForm_psd squareForm_psd) 1).mpr
    change (1 : ℚ) * 1 + 0 * 0 ≤ 1
    norm_num

private def sharedFrame : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ :=
  let constant := LinearMap.snd ℚ ℚ ℚ
  (constant + visible).prod (constant - visible)

private theorem shared_pencil : (upperPencil squareForm diskForm sharedFrame 4 2).IsNonneg := by
  constructor
  rintro ⟨z, s⟩
  change 0 ≤ 2 * (z * z) + (4 - 2) * (s * s) -
    ((s + z) * (s + z) + (s - z) * (s - z))
  ring_nf
  exact le_rfl

/-- Both patch objectives reach their own maximum. The shared parameter
prevents those maxima from being reached together. -/
theorem separate_parameter_copies_lose_budget :
    (∀ z : ℚ, z ^ 2 ≤ 1 → (1 + z) ^ 2 + (1 - z) ^ 2 ≤ 4) ∧
      ∃ z₁ z₂ : ℚ, z₁ ^ 2 ≤ 1 ∧ z₂ ^ 2 ≤ 1 ∧ (1 + z₁) ^ 2 + (1 - z₂) ^ 2 = 8 := by
  constructor
  · intro z inside
    have within : squareForm z z ≤ 1 := by
      change z * z ≤ 1
      simpa only [pow_two] using inside
    obtain ⟨v, work, bound⟩ :=
      admits_of_upperPencil (T := LinearMap.id) (LinearMap.id_comp sharedFrame)
        (by norm_num : (0 : ℚ) ≤ 2) shared_pencil within rfl
    change v = (1 + z, 1 - z) at work
    subst v
    change (1 + z) * (1 + z) + (1 - z) * (1 - z) ≤ 4 at bound
    simpa only [pow_two] using bound
  · refine ⟨1, -1, ?_, ?_, ?_⟩ <;> norm_num

end Max.EllipsoidCurlRegressions

/-- info: 'Max.EllipsoidCurlRegressions.right_inverse_misses_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlRegressions.right_inverse_misses_boundary

/-- info: 'Max.EllipsoidCurlRegressions.separate_parameter_copies_lose_budget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlRegressions.separate_parameter_copies_lose_budget
