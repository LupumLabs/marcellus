import Navier.Channel3.Certificate.PressureGap
import Navier.Channel3.Certificate.Counted

/-! Counted orthogonal projection and minimum-norm continuity lifting.
The inverse and projections are mathematical witnesses, not numerical solvers. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.Projection

open FaceTable PressureGraph
noncomputable section

def Q (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) : (Faces grid → ℝ) →ₗ[ℝ] (Faces grid → ℝ) :=
  (-gradientMap grid admitted c).comp ((Lplus grid admitted c positive).comp (divergenceMap grid admitted c))

def P (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) : (Faces grid → ℝ) →ₗ[ℝ] (Faces grid → ℝ) :=
  LinearMap.id - Q grid admitted c positive

theorem Q_apply (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (x : Faces grid → ℝ) :
    Q grid admitted c positive x = -gradientMap grid admitted c (Lplus grid admitted c positive (divergenceMap grid admitted c x)) := rfl

theorem P_apply (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (x : Faces grid → ℝ) :
    P grid admitted c positive x = x - Q grid admitted c positive x := rfl

theorem divergence_meanZero (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x : Faces grid → ℝ) : divergenceMap grid admitted c x ∈ MeanZero grid :=
  divergence_total grid admitted c x

theorem divergence_Q (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (x : Faces grid → ℝ) :
    divergenceMap grid admitted c (Q grid admitted c positive x) = divergenceMap grid admitted c x := by
  rw [Q_apply, map_neg]
  change laplacianMap grid admitted c (Lplus grid admitted c positive (divergenceMap grid admitted c x)) = _
  rw [L_Lplus]
  exact center_of_meanZero grid admitted ⟨divergenceMap grid admitted c x, divergence_meanZero grid admitted c x⟩

theorem divergence_P (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (x : Faces grid → ℝ) :
    divergenceMap grid admitted c (P grid admitted c positive x) = 0 := by
  rw [P_apply, map_sub, divergence_Q, sub_self]

theorem P_source_solenoidal (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (x : Faces grid → ℝ) :
    SourceSolenoidal grid admitted c (P grid admitted c positive x) :=
  fun cell => congrFun (divergence_P grid admitted c positive x) cell

theorem projected_strain (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (x e : Faces grid → ℝ) :
    pair grid (P grid admitted c positive e)
        (linearPart grid admitted c x (P grid admitted c positive e)) =
      H grid admitted c x (P grid admitted c positive e) + 1 / 2 *
        ∑ face, P grid admitted c positive e face ^ 2 * CenteredTransport.dualDivergence grid admitted c x face :=
  strain grid admitted c x (P grid admitted c positive e) (P_source_solenoidal grid admitted c positive e)

theorem Q_solenoidal (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (x : Faces grid → ℝ)
    (closed : SourceSolenoidal grid admitted c x) : Q grid admitted c positive x = 0 := by
  have zero : divergenceMap grid admitted c x = 0 := funext closed
  simp only [Q_apply, zero, map_zero, neg_zero]

theorem P_solenoidal (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (x : Faces grid → ℝ)
    (closed : SourceSolenoidal grid admitted c x) : P grid admitted c positive x = x := by
  rw [P_apply, Q_solenoidal grid admitted c positive x closed, sub_zero]

theorem Q_gradient (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (q : Cells grid → ℝ) :
    Q grid admitted c positive (gradientMap grid admitted c q) = gradientMap grid admitted c q := by
  rw [Q_apply]
  have dg : divergenceMap grid admitted c (gradientMap grid admitted c q) = -laplacianMap grid admitted c q := by
    simp only [laplacianMap, LinearMap.neg_apply, LinearMap.comp_apply, neg_neg]
  rw [dg, map_neg, Lplus_L, map_neg, neg_neg]
  exact Semantics.PressureBounds.gradient_centered (FaceTable.model grid admitted c) q

theorem Q_idempotent (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (x : Faces grid → ℝ) :
    Q grid admitted c positive (Q grid admitted c positive x) = Q grid admitted c positive x := by
  nth_rw 2 [Q_apply]
  rw [map_neg, Q_gradient]
  rfl

theorem Q_P_zero (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (x : Faces grid → ℝ) :
    Q grid admitted c positive (P grid admitted c positive x) = 0 :=
  Q_solenoidal grid admitted c positive _ (P_source_solenoidal grid admitted c positive x)

theorem P_Q_zero (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (x : Faces grid → ℝ) :
    P grid admitted c positive (Q grid admitted c positive x) = 0 := by
  rw [P_apply, Q_idempotent, sub_self]

theorem P_idempotent (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (x : Faces grid → ℝ) :
    P grid admitted c positive (P grid admitted c positive x) = P grid admitted c positive x := by
  rw [P_apply, Q_P_zero, sub_zero]

theorem split (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (x : Faces grid → ℝ) :
    P grid admitted c positive x + Q grid admitted c positive x = x := by
  rw [P_apply, sub_add_cancel]

theorem range_P (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) :
    (P grid admitted c positive).range = S grid admitted c := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact divergence_P grid admitted c positive y
  · intro h
    exact ⟨x, P_solenoidal grid admitted c positive x ((mem_S grid admitted c x).mp h)⟩

theorem range_Q (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) :
    (Q grid admitted c positive).range = (gradientMap grid admitted c).range := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨-Lplus grid admitted c positive (divergenceMap grid admitted c y), ?_⟩
    rw [map_neg]
    rfl
  · rintro ⟨q, rfl⟩
    exact ⟨gradientMap grid admitted c q, Q_gradient grid admitted c positive q⟩

theorem pair_comm (grid : ChannelLayout3) (x y : Faces grid → ℝ) : pair grid x y = pair grid y x := by
  simp only [pair, mul_comm]

theorem pair_add_left (grid : ChannelLayout3) (x y z : Faces grid → ℝ) :
    pair grid (x + y) z = pair grid x z + pair grid y z := by
  simp only [pair, Pi.add_apply, add_mul, sum_add_distrib]

theorem pair_add_right (grid : ChannelLayout3) (x y z : Faces grid → ℝ) :
    pair grid x (y + z) = pair grid x y + pair grid x z := by
  simp only [pair, Pi.add_apply, mul_add, sum_add_distrib]

theorem solenoidal_gradient_orthogonal (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (x : Faces grid → ℝ) (closed : SourceSolenoidal grid admitted c x) (q : Cells grid → ℝ) :
    pair grid x (gradientMap grid admitted c q) = 0 := by
  have identity := adjoint grid admitted c q x
  change ∀ cell, (FaceTable.model grid admitted c).divergence x cell = 0 at closed
  simp only [closed, mul_zero, sum_const_zero] at identity
  change (∑ face, x face * (FaceTable.model grid admitted c).gradient q face) = 0
  simpa only [mul_comm] using neg_eq_zero.mp identity.symm

theorem orthogonal (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (x y : Faces grid → ℝ) :
    pair grid (P grid admitted c positive x) (Q grid admitted c positive y) = 0 := by
  have identity := solenoidal_gradient_orthogonal grid admitted c (P grid admitted c positive x)
    (P_source_solenoidal grid admitted c positive x) (-Lplus grid admitted c positive (divergenceMap grid admitted c y))
  rw [map_neg] at identity
  exact identity

theorem Q_self_adjoint (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (x y : Faces grid → ℝ) :
    pair grid x (Q grid admitted c positive y) = pair grid (Q grid admitted c positive x) y := by
  calc
    _ = pair grid (P grid admitted c positive x + Q grid admitted c positive x) (Q grid admitted c positive y) :=
      congrArg (fun u => pair grid u (Q grid admitted c positive y)) (split grid admitted c positive x).symm
    _ = pair grid (Q grid admitted c positive x) (Q grid admitted c positive y) := by
      rw [pair_add_left, orthogonal, zero_add]
    _ = pair grid (Q grid admitted c positive x) (P grid admitted c positive y + Q grid admitted c positive y) := by
      rw [pair_add_right, pair_comm grid _ (P grid admitted c positive y), orthogonal, zero_add]
    _ = _ := congrArg (pair grid (Q grid admitted c positive x)) (split grid admitted c positive y)

theorem P_self_adjoint (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (x y : Faces grid → ℝ) :
    pair grid x (P grid admitted c positive y) = pair grid (P grid admitted c positive x) y := by
  have same := Q_self_adjoint grid admitted c positive x y
  simp only [P_apply, pair, Pi.sub_apply, mul_sub, sub_mul, sum_sub_distrib] at same ⊢
  rw [same]

theorem pythagoras (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (x : Faces grid → ℝ) :
    squaredNorm grid x = squaredNorm grid (P grid admitted c positive x) + squaredNorm grid (Q grid admitted c positive x) := by
  have identity := squared_add grid (P grid admitted c positive x) (Q grid admitted c positive x)
  rw [split, orthogonal, mul_zero, add_zero] at identity
  exact identity

theorem P_nonincreasing (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (x : Faces grid → ℝ) :
    countedNorm grid (P grid admitted c positive x) ≤ countedNorm grid x := by
  apply counted_le_of_squared grid _ _ (counted_nonnegative grid x)
  rw [counted_squared, pythagoras grid admitted c positive x]
  exact le_add_of_nonneg_right (squared_nonnegative grid _)

theorem lifting_energy (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (x : Faces grid → ℝ) :
    squaredNorm grid (Q grid admitted c positive x) =
      ∑ cell, divergenceMap grid admitted c x cell * Lplus grid admitted c positive (divergenceMap grid admitted c x) cell := by
  rw [Q_apply]
  simp only [squaredNorm, Pi.neg_apply, neg_sq]
  change (∑ face, (FaceTable.model grid admitted c).gradient
    (Lplus grid admitted c positive (divergenceMap grid admitted c x)) face ^ 2) = _
  rw [← (FaceTable.model grid admitted c).laplacian_energy]
  have solved := L_Lplus grid admitted c positive (divergenceMap grid admitted c x)
  rw [center_of_meanZero grid admitted ⟨divergenceMap grid admitted c x, divergence_meanZero grid admitted c x⟩] at solved
  simp only [laplacianMap_apply] at solved
  rw [solved]
  apply sum_congr rfl
  intro cell _
  ring

theorem continuity_lift_squared (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (x : Faces grid → ℝ) :
    PressureGap.ell grid c * squaredNorm grid (Q grid admitted c positive x) ≤
      Semantics.PressureBounds.squareSum (divergenceMap grid admitted c x) := by
  let psi := Lplus grid admitted c positive (divergenceMap grid admitted c x)
  let energy := squaredNorm grid (Q grid admitted c positive x)
  let residual := Semantics.PressureBounds.squareSum (divergenceMap grid admitted c x)
  have ep : 0 < PressureGap.ell grid c := PressureGap.ell_positive grid admitted c positive
  have en : 0 ≤ energy := squared_nonnegative grid _
  have rn : 0 ≤ residual := Semantics.PressureBounds.squareSum_nonnegative _
  have gap := PressureGap.mean_zero_coercivity grid admitted c positive psi ((meanZero_iff grid psi).mp (Lplus_meanZero grid admitted c positive _))
  have es : energy = ∑ face, (FaceTable.model grid admitted c).gradient psi face ^ 2 := by
    simp only [energy, Q_apply, squaredNorm, Pi.neg_apply, neg_sq]
    rfl
  rw [← es] at gap
  have cs := sum_mul_sq_le_sq_mul_sq univ (divergenceMap grid admitted c x) psi
  rw [← lifting_energy grid admitted c positive x] at cs
  change energy ^ 2 ≤ residual * Semantics.PressureBounds.squareSum psi at cs
  by_cases zero : energy = 0
  · change PressureGap.ell grid c * energy ≤ residual
    rw [zero, mul_zero]
    exact rn
  · have epos : 0 < energy := lt_of_le_of_ne en (Ne.symm zero)
    have first := mul_le_mul_of_nonneg_left cs (le_of_lt ep)
    have second := mul_le_mul_of_nonneg_right gap rn
    change PressureGap.ell grid c * energy ≤ residual
    apply (mul_le_mul_iff_left₀ epos).mp
    nlinarith

theorem lifting_radius (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (x : Faces grid → ℝ) (a : ℝ) (nonnegative : 0 ≤ a)
    (check : Semantics.PressureBounds.squareSum (divergenceMap grid admitted c x) ≤ PressureGap.ell grid c * a ^ 2) :
    countedNorm grid (x - P grid admitted c positive x) ≤ a := by
  have identity : x - P grid admitted c positive x = Q grid admitted c positive x := by rw [P_apply]; abel
  rw [identity]
  apply counted_le_of_squared grid _ a nonnegative
  exact (mul_le_mul_iff_right₀ (PressureGap.ell_positive grid admitted c positive)).mp
    ((continuity_lift_squared grid admitted c positive x).trans check)

theorem minimum_norm_squared (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (x correction : Faces grid → ℝ)
    (same : divergenceMap grid admitted c correction = divergenceMap grid admitted c x) :
    squaredNorm grid (Q grid admitted c positive x) ≤ squaredNorm grid correction := by
  let difference := correction - Q grid admitted c positive x
  have closed : SourceSolenoidal grid admitted c difference := by
    have zero : divergenceMap grid admitted c difference = 0 := by
      rw [show difference = correction - Q grid admitted c positive x from rfl, map_sub, divergence_Q, same, sub_self]
    exact fun cell => congrFun zero cell
  have orth := solenoidal_gradient_orthogonal grid admitted c difference closed
    (-Lplus grid admitted c positive (divergenceMap grid admitted c x))
  rw [map_neg] at orth
  change pair grid difference (Q grid admitted c positive x) = 0 at orth
  have identity := squared_add grid difference (Q grid admitted c positive x)
  have reconstruct : difference + Q grid admitted c positive x = correction := sub_add_cancel _ _
  rw [reconstruct, orth, mul_zero, add_zero] at identity
  rw [identity]
  exact le_add_of_nonneg_left (squared_nonnegative grid difference)

theorem minimum_norm (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (x correction : Faces grid → ℝ)
    (same : divergenceMap grid admitted c correction = divergenceMap grid admitted c x) :
    countedNorm grid (Q grid admitted c positive x) ≤ countedNorm grid correction := by
  apply counted_le_of_squared grid _ _ (counted_nonnegative grid correction)
  rw [counted_squared]
  exact minimum_norm_squared grid admitted c positive x correction same

end
end Navier.Channel3.Certificate.Projection
