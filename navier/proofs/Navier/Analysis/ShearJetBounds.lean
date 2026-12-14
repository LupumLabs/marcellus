import Navier.Analysis.ShearJet
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# A fifth-order real amplitude enclosure from finite jets

The center h + ε z of the comparison is generally outside the energy
ball. Complete the square there, retaining both the distance and the
unused budget. For a lower bound, normalize this same center. Its
distance to the sphere is quadratic because z is tangent.
-/

namespace Navier.Shear.Nonlinear

open Set NormedSpace
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {v f g ψ : ℝ → H} {h k z : H} {t ε a C R M D d : ℝ}

/-- The tangent corrected direction, normalized to spend the full budget. -/
def jetInput (h z : H) (ε : ℝ) := normalize (h + ε • z)

/-- The frozen cubic amplitude plus the gain after the normalization cost. -/
def jetBeta (a D : ℝ) (z : H) := D + a / 2 * ‖z‖^2

/-- Uniform fifth-order amplitude coefficient for Z = ‖z‖. -/
def jetError (a C R M Z : ℝ) :=
  4 * M * R^2 + 6 * M^2 * R + M^3 + 36 * M^4 * C^2 / a + a * Z^4 / 4

private theorem center_sq (unit : ‖h‖ = 1) (orth : ⟪h, z⟫_ℝ = 0) (ε : ℝ) :
    ‖h + ε • z‖^2 = 1 + ε^2 * ‖z‖^2 := by
  rw [norm_add_sq_real, real_inner_smul_right, orth, unit, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

private theorem center_ge_one (unit : ‖h‖ = 1) (orth : ⟪h, z⟫_ℝ = 0) (ε : ℝ) :
    1 ≤ ‖h + ε • z‖ := by
  nlinarith only [center_sq unit orth ε, norm_nonneg (h + ε • z),
    mul_nonneg (sq_nonneg ε) (sq_nonneg ‖z‖)]

theorem jetInput_norm (unit : ‖h‖ = 1) (orth : ⟪h, z⟫_ℝ = 0) (ε : ℝ) :
    ‖jetInput h z ε‖ = 1 := by
  have pos := zero_lt_one.trans_le (center_ge_one unit orth ε)
  exact norm_normalize (norm_pos_iff.mp pos)

theorem jetInput_distance (unit : ‖h‖ = 1) (orth : ⟪h, z⟫_ℝ = 0) (ε : ℝ) :
    ‖jetInput h z ε - (h + ε • z)‖^2 ≤ ε^4 * ‖z‖^4 / 4 := by
  have one := center_ge_one unit orth ε
  have pos := zero_lt_one.trans_le one
  have dist : ‖jetInput h z ε - (h + ε • z)‖ = ‖h + ε • z‖ - 1 := by
    have eq : jetInput h z ε - (h + ε • z) =
        (‖h + ε • z‖⁻¹ - 1) • (h + ε • z) := by rw [jetInput, NormedSpace.normalize, sub_smul, one_smul]
    have ab (x : ℝ) : |x| * ‖h + ε • z‖ = |x * ‖h + ε • z‖| := by
      rw [abs_mul, abs_of_pos pos]
    rw [eq, norm_smul, Real.norm_eq_abs, ab, sub_mul,
      inv_mul_cancel₀ pos.ne', one_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr one)]
  have hi : ‖h + ε • z‖ - 1 ≤ ε^2 * ‖z‖^2 / 2 := by
    linarith only [center_sq unit orth ε, sq_nonneg (‖h + ε • z‖ - 1)]
  rw [dist]
  exact (pow_le_pow_left₀ (sub_nonneg.mpr one) hi 2).trans_eq (by ring)

private theorem absorb (hε : ε ∈ Icc (0 : ℝ) 1) (ha : 0 < a)
    (hM : 0 ≤ M) (small : 16 * M * C^2 * ε ≤ a) (d : ℝ) :
    let E := C * ε * d + R * ε^3
    2 * M * E^2 + 6 * M^2 * ε^2 * E + ε^5 * M^3 ≤
      ε * a / 2 * d^2 + (4 * M * R^2 + 6 * M^2 * R + M^3 + 36 * M^4 * C^2 / a) * ε^5 := by
  dsimp only
  have h₀ := hε.1
  have young : 6 * M^2 * C * ε^3 * d ≤
      ε * a / 4 * d^2 + (36 * M^4 * C^2 / a) * ε^5 := by
    field_simp
    linarith only [mul_nonneg h₀ (sq_nonneg (a * d - 12 * M^2 * C * ε^2))]
  have quad := mul_le_mul_of_nonneg_right small (show 0 ≤ ε * d^2 by positivity)
  have tail := mul_le_mul_of_nonneg_left hε.2 (show 0 ≤ M * R^2 * ε^5 by positivity)
  have split := mul_nonneg (show 0 ≤ M by positivity) (sq_nonneg (C * ε * d - R * ε^3))
  linarith only [young, quad, tail, split]

private theorem JetComparison.enclosure (j : JetComparison v f g ψ t ε C R M D k h z)
    (hε : ε ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (small : 16 * M * C^2 * ε ≤ a)
    (unit : ‖h‖ = 1) (orth : ⟪h, z⟫_ℝ = 0) (radial : ψ 0 = a • (h + ε • z)) :
    let d := ‖k - (h + ε • z)‖
    |⟪ψ t, v t⟫_ℝ - (ε * a + ε^3 * jetBeta a D z - ε * a / 2 * (d^2 + (1 - ‖k‖^2)))| ≤
      ε * a / 2 * d^2 + (4 * M * R^2 + 6 * M^2 * R + M^3 + 36 * M^4 * C^2 / a) * ε^5 := by
  intro d
  have geom : ε * a + ε^3 * jetBeta a D z - ε * a / 2 * (d^2 + (1 - ‖k‖^2)) =
      ε * ⟪ψ 0, k⟫_ℝ + ε^3 * D := by
    unfold d jetBeta
    rw [norm_sub_sq_real, center_sq unit orth, real_inner_comm k, radial, real_inner_smul_right]
    ring
  rw [geom, ← sub_sub]
  exact (j.endpoint hε).trans (absorb hε ha j.nonneg.2.2 small d)

/-- Every weak competitor from the ball obeys the upper bound. -/
theorem JetComparison.upper (j : JetComparison v f g ψ t ε C R M D k h z)
    (hε : ε ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (small : 16 * M * C^2 * ε ≤ a)
    (unit : ‖h‖ = 1) (orth : ⟪h, z⟫_ℝ = 0) (radial : ψ 0 = a • (h + ε • z))
    (ball : ‖k‖ ≤ 1) :
    ⟪ψ t, v t⟫_ℝ ≤ ε * a + ε^3 * jetBeta a D z + jetError a C R M ‖z‖ * ε^5 := by
  have hi := (abs_le.mp (j.enclosure hε ha small unit orth radial)).2
  have := hε.1
  have slack := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg k) ball (n := 2))
  unfold jetError
  linarith only [hi, mul_nonneg (mul_nonneg hε.1 ha.le) slack,
    show 0 ≤ a * ‖z‖^4 * ε^5 by positivity]

/-- Any admissible solution from the normalized jet supplies the matching
lower bound. The jet trajectory itself need not be admissible. -/
theorem JetComparison.lower (j : JetComparison v f g ψ t ε C R M D (jetInput h z ε) h z)
    (hε : ε ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (small : 16 * M * C^2 * ε ≤ a)
    (unit : ‖h‖ = 1) (orth : ⟪h, z⟫_ℝ = 0) (radial : ψ 0 = a • (h + ε • z)) :
    ε * a + ε^3 * jetBeta a D z - jetError a C R M ‖z‖ * ε^5 ≤ ⟪ψ t, v t⟫_ℝ := by
  have lo := (abs_le.mp (j.enclosure hε ha small unit orth radial)).1
  rw [jetInput_norm unit orth] at lo
  unfold jetError
  linarith only [lo, mul_le_mul_of_nonneg_left (jetInput_distance unit orth ε)
    (mul_nonneg hε.1 ha.le)]

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.jetInput_norm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.jetInput_norm

/-- info: 'Navier.Shear.Nonlinear.jetInput_distance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.jetInput_distance

/-- info: 'Navier.Shear.Nonlinear.JetComparison.upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.JetComparison.upper

/-- info: 'Navier.Shear.Nonlinear.JetComparison.lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.JetComparison.lower
