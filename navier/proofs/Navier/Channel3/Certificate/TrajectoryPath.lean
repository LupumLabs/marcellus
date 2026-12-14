import Navier.Channel3.Certificate.TrajectoryAlgebra

/-! Counted paths and interpolation at declared absolute knots. -/

open Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.TrajectoryPath

open FaceTable PressureGraph
noncomputable section

abbrev Field (grid : ChannelLayout3) := Faces grid → ℝ
abbrev Vector (grid : ChannelLayout3) := EuclideanSpace ℝ (Faces grid)

def pack (grid : ChannelLayout3) : Field grid ≃L[ℝ] Vector grid :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Faces grid => ℝ)).symm

theorem pack_apply (grid : ChannelLayout3) (u : Field grid) (face : Faces grid) :
    pack grid u face = u face := rfl

theorem pack_squared (grid : ChannelLayout3) (u : Field grid) :
    ‖pack grid u‖ ^ 2 = squaredNorm grid u := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

theorem pack_norm (grid : ChannelLayout3) (u : Field grid) :
    ‖pack grid u‖ = countedNorm grid u := by
  apply (sq_eq_sq₀ (norm_nonneg _) (counted_nonnegative grid u)).mp
  rw [pack_squared, counted_squared]

theorem pack_pair (grid : ChannelLayout3) (u v : Field grid) :
    inner ℝ (pack grid u) (pack grid v) = pair grid u v := by
  rw [PiLp.inner_apply]
  change (∑ face, v face * u face) = ∑ face, u face * v face
  simp only [mul_comm]

theorem counted_eq_zero (grid : ChannelLayout3) (u : Field grid) :
    countedNorm grid u = 0 ↔ u = 0 := by
  rw [← pack_norm, norm_eq_zero]
  exact (pack grid).map_eq_zero_iff

theorem counted_neg (grid : ChannelLayout3) (u : Field grid) :
    countedNorm grid (-u) = countedNorm grid u := by
  rw [← pack_norm, map_neg, norm_neg, pack_norm]

def projection (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) : Field grid →L[ℝ] Field grid :=
  (Projection.P grid admitted c positive).toContinuousLinearMap

theorem projection_apply (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (u : Field grid) :
    projection grid admitted c positive u = Projection.P grid admitted c positive u := rfl

theorem projected_derivative (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : Positive c) (w : ℝ → Field grid) (wdot : Field grid)
    (t : ℝ) (derivative : HasDerivWithinAt w wdot (Set.Ici t) t) :
    HasDerivWithinAt (fun q => Projection.P grid admitted c positive (w q))
      (Projection.P grid admitted c positive wdot) (Set.Ici t) t := by
  exact (projection grid admitted c positive).hasFDerivAt.comp_hasDerivWithinAt t derivative

theorem packed_derivative (grid : ChannelLayout3) (w : ℝ → Field grid) (wdot : Field grid)
    (t : ℝ) (derivative : HasDerivWithinAt w wdot (Set.Ici t) t) :
    HasDerivWithinAt (fun q => pack grid (w q)) (pack grid wdot) (Set.Ici t) t :=
  (pack grid).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t derivative

theorem component_derivative (grid : ChannelLayout3) (w : ℝ → Field grid) (wdot : Field grid)
    (t : ℝ) (derivative : HasDerivWithinAt w wdot (Set.Ici t) t) (face : Faces grid) :
    HasDerivWithinAt (fun q => w q face) (wdot face) (Set.Ici t) t := by
  exact (ContinuousLinearMap.proj face : Field grid →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t derivative

theorem squared_derivative (grid : ChannelLayout3) (w : ℝ → Field grid) (wdot : Field grid)
    (t : ℝ) (derivative : HasDerivWithinAt w wdot (Set.Ici t) t) :
    HasDerivWithinAt (fun q => squaredNorm grid (w q))
      (2 * pair grid (w t) wdot) (Set.Ici t) t := by
  have each := fun (face : Faces grid) => (component_derivative grid w wdot t derivative face).pow 2
  have total := HasDerivWithinAt.fun_sum (u := (univ : Finset (Faces grid))) (fun face _ => each face)
  convert! total using 1
  simp only [pair, mul_sum, mul_assoc]
  apply sum_congr rfl
  intro face _
  ring

theorem norm_derivative_of_nonzero (grid : ChannelLayout3) (w : ℝ → Field grid) (wdot : Field grid)
    (t : ℝ) (derivative : HasDerivWithinAt w wdot (Set.Ici t) t)
    (nonzero : countedNorm grid (w t) ≠ 0) :
    HasDerivWithinAt (fun q => countedNorm grid (w q))
      (pair grid (w t) wdot / countedNorm grid (w t)) (Set.Ici t) t := by
  have square_nonzero : squaredNorm grid (w t) ≠ 0 := by
    intro zero
    apply nonzero
    simp only [countedNorm, zero, Real.sqrt_zero]
  have root := (squared_derivative grid w wdot t derivative).sqrt square_nonzero
  change HasDerivWithinAt (fun q => √(squaredNorm grid (w q))) _ _ _
  convert! root using 1
  change pair grid (w t) wdot / countedNorm grid (w t) =
    (2 * pair grid (w t) wdot) / (2 * countedNorm grid (w t))
  field_simp

def affine (grid : ChannelLayout3) (t0 t1 : ℝ) (u0 u1 : Field grid) (t : ℝ) : Field grid :=
  u0 + ((t - t0) / (t1 - t0)) • (u1 - u0)

def affineDot (grid : ChannelLayout3) (t0 t1 : ℝ) (u0 u1 : Field grid) : Field grid :=
  (1 / (t1 - t0)) • (u1 - u0)

theorem affine_start (grid : ChannelLayout3) (t0 t1 : ℝ) (u0 u1 : Field grid) :
    affine grid t0 t1 u0 u1 t0 = u0 := by simp [affine]

theorem affine_end (grid : ChannelLayout3) (t0 t1 : ℝ) (u0 u1 : Field grid) (order : t0 < t1) :
    affine grid t0 t1 u0 u1 t1 = u1 := by
  simp only [affine, div_self (sub_ne_zero.mpr (ne_of_gt order)), one_smul]
  abel

theorem affine_derivative (grid : ChannelLayout3) (t0 t1 : ℝ) (u0 u1 : Field grid) (t : ℝ) :
    HasDerivAt (affine grid t0 t1 u0 u1) (affineDot grid t0 t1 u0 u1) t := by
  convert! (hasDerivAt_const t u0).add
    ((((hasDerivAt_id t).sub_const t0).div_const (t1 - t0)).smul_const (u1 - u0)) using 1
  simp only [affineDot, one_div, zero_add]

def lagrange1 (t0 t1 t2 t : ℝ) : ℝ := (t - t0) * (t - t2) / ((t1 - t0) * (t1 - t2))
def lagrange2 (t0 t1 t2 t : ℝ) : ℝ := (t - t0) * (t - t1) / ((t2 - t0) * (t2 - t1))

def quadratic (grid : ChannelLayout3) (t0 t1 t2 : ℝ) (u0 u1 u2 : Field grid) (t : ℝ) : Field grid :=
  u0 + lagrange1 t0 t1 t2 t • (u1 - u0) + lagrange2 t0 t1 t2 t • (u2 - u0)

def quadraticDot (grid : ChannelLayout3) (t0 t1 t2 : ℝ) (u0 u1 u2 : Field grid) (t : ℝ) : Field grid :=
  ((2 * t - t0 - t2) / ((t1 - t0) * (t1 - t2))) • (u1 - u0) +
  ((2 * t - t0 - t1) / ((t2 - t0) * (t2 - t1))) • (u2 - u0)

theorem quadratic_start (grid : ChannelLayout3) (t0 t1 t2 : ℝ) (u0 u1 u2 : Field grid) :
    quadratic grid t0 t1 t2 u0 u1 u2 t0 = u0 := by simp [quadratic, lagrange1, lagrange2]

theorem quadratic_middle (grid : ChannelLayout3) (t0 t1 t2 : ℝ) (u0 u1 u2 : Field grid)
    (first : t0 < t1) (second : t1 < t2) : quadratic grid t0 t1 t2 u0 u1 u2 t1 = u1 := by
  have h1 := sub_ne_zero.mpr (ne_of_gt first)
  have h2 := sub_ne_zero.mpr (ne_of_lt second)
  simp only [quadratic, lagrange1, lagrange2, div_self (mul_ne_zero h1 h2), sub_self, mul_zero,
    zero_div, one_smul, zero_smul, add_zero]
  abel

theorem quadratic_end (grid : ChannelLayout3) (t0 t1 t2 : ℝ) (u0 u1 u2 : Field grid)
    (first : t0 < t1) (second : t1 < t2) : quadratic grid t0 t1 t2 u0 u1 u2 t2 = u2 := by
  have h1 := sub_ne_zero.mpr (ne_of_gt (first.trans second))
  have h2 := sub_ne_zero.mpr (ne_of_gt second)
  simp only [quadratic, lagrange1, lagrange2, div_self (mul_ne_zero h1 h2), sub_self, mul_zero,
    zero_div, one_smul, zero_smul, add_zero]
  abel

theorem lagrange1_derivative (t0 t1 t2 t : ℝ) : HasDerivAt (lagrange1 t0 t1 t2)
    ((2 * t - t0 - t2) / ((t1 - t0) * (t1 - t2))) t := by
  convert! (((hasDerivAt_id t).sub_const t0).mul ((hasDerivAt_id t).sub_const t2)).div_const
    ((t1 - t0) * (t1 - t2)) using 1
  simp only [id_eq]
  ring

theorem lagrange2_derivative (t0 t1 t2 t : ℝ) : HasDerivAt (lagrange2 t0 t1 t2)
    ((2 * t - t0 - t1) / ((t2 - t0) * (t2 - t1))) t := by
  convert! (((hasDerivAt_id t).sub_const t0).mul ((hasDerivAt_id t).sub_const t1)).div_const
    ((t2 - t0) * (t2 - t1)) using 1
  simp only [id_eq]
  ring

theorem quadratic_derivative (grid : ChannelLayout3) (t0 t1 t2 : ℝ) (u0 u1 u2 : Field grid) (t : ℝ) :
    HasDerivAt (quadratic grid t0 t1 t2 u0 u1 u2) (quadraticDot grid t0 t1 t2 u0 u1 u2 t) t := by
  convert! ((hasDerivAt_const t u0).add ((lagrange1_derivative t0 t1 t2 t).smul_const (u1 - u0))).add
    ((lagrange2_derivative t0 t1 t2 t).smul_const (u2 - u0)) using 1
  simp only [quadraticDot, zero_add]

end
end Navier.Channel3.Certificate.TrajectoryPath
