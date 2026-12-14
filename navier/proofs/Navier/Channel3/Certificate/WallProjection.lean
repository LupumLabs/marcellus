import Navier.Channel3.Certificate.WallCommutator

/-! Counted cross-projection bounds for the source wall operator. -/

open Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.WallProjection

open FaceTable PressureGraph Projection WallOperators WallGap
noncomputable section

theorem Q_nonincreasing (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (x : Faces grid → ℝ) :
    countedNorm grid (Q grid admitted c positive x) ≤ countedNorm grid x := by
  apply counted_le_of_squared grid _ _ (counted_nonnegative grid x)
  rw [counted_squared, pythagoras grid admitted c positive x]
  exact le_add_of_nonneg_left (squared_nonnegative grid _)

theorem squared_eq_zero (grid : ChannelLayout3) (u : Faces grid → ℝ) :
    squaredNorm grid u = 0 → u = 0 := by
  intro zero
  have each := (sum_eq_zero_iff_of_nonneg (fun face (_ : face ∈ (univ : Finset (Faces grid))) =>
    sq_nonneg (u face))).mp zero
  funext face
  exact sq_eq_zero_iff.mp (each face (mem_univ face))

theorem reverse_cross_zero (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c)
    (T : (Faces grid → ℝ) →ₗ[ℝ] (Faces grid → ℝ))
    (symmetric : ∀ x y, pair grid x (T y) = pair grid (T x) y)
    (forward : ∀ x, Q grid admitted c positive (T (P grid admitted c positive x)) = 0)
    (x : Faces grid → ℝ) : P grid admitted c positive (T (Q grid admitted c positive x)) = 0 := by
  let v := P grid admitted c positive (T (Q grid admitted c positive x))
  apply squared_eq_zero grid
  change squaredNorm grid v = 0
  rw [← pair_self]
  change pair grid v (P grid admitted c positive (T (Q grid admitted c positive x))) = 0
  rw [P_self_adjoint, P_idempotent, symmetric, Q_self_adjoint, forward]
  simp only [pair, Pi.zero_apply, zero_mul, sum_const_zero]

theorem Q_horizontal_P (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0) (x : Faces grid → ℝ) :
    Q grid admitted c positive (viscousMap grid admitted (horizontalRate rate) (P grid admitted c positive x)) = 0 :=
  Q_solenoidal grid admitted c positive _
    (WallCommutator.horizontal_closed grid admitted c rate _ (P_source_solenoidal grid admitted c positive x))

theorem P_horizontal_Q (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0) (x : Faces grid → ℝ) :
    P grid admitted c positive (viscousMap grid admitted (horizontalRate rate) (Q grid admitted c positive x)) = 0 :=
  reverse_cross_zero grid admitted c positive _ (viscous_symmetric grid admitted (horizontalRate rate))
    (Q_horizontal_P grid admitted c positive rate) x

theorem Q_viscous_P_centered (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0) (x : Faces grid → ℝ) :
    Q grid admitted c positive (viscousMap grid admitted rate (P grid admitted c positive x)) =
      Q grid admitted c positive (viscousMap grid admitted (verticalRate rate) (P grid admitted c positive x) -
        midpoint grid rate • P grid admitted c positive x) := by
  nth_rw 1 [viscous_split]
  rw [map_add, Q_horizontal_P, zero_add, map_sub, map_smul, Q_P_zero, smul_zero, sub_zero]

theorem P_viscous_Q_centered (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0) (x : Faces grid → ℝ) :
    P grid admitted c positive (viscousMap grid admitted rate (Q grid admitted c positive x)) =
      P grid admitted c positive (viscousMap grid admitted (verticalRate rate) (Q grid admitted c positive x) -
        midpoint grid rate • Q grid admitted c positive x) := by
  nth_rw 1 [viscous_split]
  rw [map_add, P_horizontal_Q, zero_add, map_sub, map_smul, P_Q_zero, smul_zero, sub_zero]

theorem Q_viscous_P_bound (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0) (x : Faces grid → ℝ) :
    countedNorm grid (Q grid admitted c positive (viscousMap grid admitted rate (P grid admitted c positive x))) ≤
      delta grid rate * countedNorm grid (P grid admitted c positive x) := by
  rw [Q_viscous_P_centered]
  exact (Q_nonincreasing grid admitted c positive _).trans (vertical_centered_norm grid admitted rate _)

theorem P_viscous_Q_bound (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0) (x : Faces grid → ℝ) :
    countedNorm grid (P grid admitted c positive (viscousMap grid admitted rate (Q grid admitted c positive x))) ≤
      delta grid rate * countedNorm grid (Q grid admitted c positive x) := by
  rw [P_viscous_Q_centered]
  exact (P_nonincreasing grid admitted c positive _).trans (vertical_centered_norm grid admitted rate _)

theorem Q_viscous_P_global (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0) (x : Faces grid → ℝ) :
    countedNorm grid (Q grid admitted c positive (viscousMap grid admitted rate (P grid admitted c positive x))) ≤
      delta grid rate * countedNorm grid x :=
  (Q_viscous_P_bound grid admitted c positive rate x).trans
    (mul_le_mul_of_nonneg_left (P_nonincreasing grid admitted c positive x) (delta_nonnegative grid admitted rate))

theorem P_viscous_Q_global (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0) (x : Faces grid → ℝ) :
    countedNorm grid (P grid admitted c positive (viscousMap grid admitted rate (Q grid admitted c positive x))) ≤
      delta grid rate * countedNorm grid x :=
  (P_viscous_Q_bound grid admitted c positive rate x).trans
    (mul_le_mul_of_nonneg_left (Q_nonincreasing grid admitted c positive x) (delta_nonnegative grid admitted rate))

theorem thin_cross_zero (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (rate : Axis3 → ℝ≥0) (thin : ny grid = 1) (x : Faces grid → ℝ) :
    Q grid admitted c positive (viscousMap grid admitted rate (P grid admitted c positive x)) = 0 ∧
    P grid admitted c positive (viscousMap grid admitted rate (Q grid admitted c positive x)) = 0 := by
  have first := Q_viscous_P_global grid admitted c positive rate x
  have second := P_viscous_Q_global grid admitted c positive rate x
  rw [thin_delta_zero grid rate thin, zero_mul] at first second
  constructor
  · apply squared_eq_zero grid
    have zero := le_antisymm first (counted_nonnegative grid _)
    have square := counted_squared grid (Q grid admitted c positive (viscousMap grid admitted rate (P grid admitted c positive x)))
    rw [zero, zero_pow (by decide : 2 ≠ 0)] at square
    exact square.symm
  · apply squared_eq_zero grid
    have zero := le_antisymm second (counted_nonnegative grid _)
    have square := counted_squared grid (P grid admitted c positive (viscousMap grid admitted rate (Q grid admitted c positive x)))
    rw [zero, zero_pow (by decide : 2 ≠ 0)] at square
    exact square.symm

end
end Navier.Channel3.Certificate.WallProjection
