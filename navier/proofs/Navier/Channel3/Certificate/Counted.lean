import Navier.Channel3.Certificate.Strain

/-! Counted Euclidean quantities, separate from the function supremum norm. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate

open FaceTable
noncomputable section
local instance : DecidableEq Axis3 := Classical.decEq _

def squaredNorm (grid : ChannelLayout3) (u : Faces grid → ℝ) : ℝ := ∑ face, u face ^ 2

def countedNorm (grid : ChannelLayout3) (u : Faces grid → ℝ) : ℝ := Real.sqrt (squaredNorm grid u)

def componentSquared (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Faces grid → ℝ) (direction : Axis3) : ℝ :=
  ∑ face, if axis grid admitted face = direction then u face ^ 2 else 0

theorem squared_nonnegative (grid : ChannelLayout3) (u : Faces grid → ℝ) : 0 ≤ squaredNorm grid u :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem counted_nonnegative (grid : ChannelLayout3) (u : Faces grid → ℝ) : 0 ≤ countedNorm grid u := Real.sqrt_nonneg _

theorem counted_squared (grid : ChannelLayout3) (u : Faces grid → ℝ) : countedNorm grid u ^ 2 = squaredNorm grid u :=
  Real.sq_sqrt (squared_nonnegative grid u)

theorem counted_zero (grid : ChannelLayout3) : countedNorm grid (0 : Faces grid → ℝ) = 0 := by
  simp [countedNorm, squaredNorm]

theorem pair_cauchy (grid : ChannelLayout3) (v w : Faces grid → ℝ) :
    |pair grid v w| ≤ countedNorm grid v * countedNorm grid w := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (counted_nonnegative grid v) (counted_nonnegative grid w))).mp
  rw [sq_abs, mul_pow, counted_squared, counted_squared]
  exact sum_mul_sq_le_sq_mul_sq univ v w

theorem squared_add (grid : ChannelLayout3) (v w : Faces grid → ℝ) :
    squaredNorm grid (v + w) = squaredNorm grid v + 2 * pair grid v w + squaredNorm grid w := by
  simp only [squaredNorm, pair, Pi.add_apply, add_sq, sum_add_distrib, mul_assoc, ← mul_sum]

theorem counted_add (grid : ChannelLayout3) (v w : Faces grid → ℝ) :
    countedNorm grid (v + w) ≤ countedNorm grid v + countedNorm grid w := by
  apply (sq_le_sq₀ (counted_nonnegative grid _) (add_nonneg (counted_nonnegative grid v) (counted_nonnegative grid w))).mp
  rw [counted_squared, squared_add]
  have bound := (le_abs_self (pair grid v w)).trans (pair_cauchy grid v w)
  nlinarith [counted_squared grid v, counted_squared grid w]

theorem counted_smul (grid : ChannelLayout3) (scalar : ℝ) (u : Faces grid → ℝ) :
    countedNorm grid (scalar • u) = |scalar| * countedNorm grid u := by
  apply (sq_eq_sq₀ (counted_nonnegative grid _) (mul_nonneg (abs_nonneg scalar) (counted_nonnegative grid u))).mp
  rw [counted_squared, mul_pow, sq_abs, counted_squared]
  simp only [squaredNorm, Pi.smul_apply, smul_eq_mul, mul_pow, mul_sum]

theorem counted_sum (grid : ChannelLayout3) {ι : Type*} (set : Finset ι) (u : ι → Faces grid → ℝ) :
    countedNorm grid (∑ index ∈ set, u index) ≤ ∑ index ∈ set, countedNorm grid (u index) := by
  classical
  induction set using Finset.induction_on with
  | empty => simp only [sum_empty, counted_zero, le_refl]
  | @insert index set missing ih =>
    simp only [sum_insert missing]
    exact (counted_add grid _ _).trans (add_le_add le_rfl ih)

theorem counted_le_of_squared (grid : ChannelLayout3) (u : Faces grid → ℝ) (bound : ℝ)
    (nonnegative : 0 ≤ bound) (squares : squaredNorm grid u ≤ bound ^ 2) : countedNorm grid u ≤ bound := by
  apply (sq_le_sq₀ (counted_nonnegative grid _) nonnegative).mp
  rw [counted_squared]
  exact squares

theorem component_nonnegative (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Faces grid → ℝ) (direction : Axis3) : 0 ≤ componentSquared grid admitted u direction := by
  apply sum_nonneg
  intro face _
  split_ifs <;> positivity

theorem component_point (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Faces grid → ℝ) (direction : Axis3) (face : Faces grid)
    (same : axis grid admitted face = direction) : u face ^ 2 ≤ componentSquared grid admitted u direction := by
  have single := Finset.single_le_sum (fun index (_ : index ∈ (univ : Finset (Faces grid))) =>
    show 0 ≤ if axis grid admitted index = direction then u index ^ 2 else 0 by split_ifs <;> positivity)
      (Finset.mem_univ face)
  simpa only [componentSquared, same, ↓reduceIte] using single

theorem components_total (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (u : Faces grid → ℝ) :
    (∑ direction : Fin 3, componentSquared grid admitted u (SourceBridge.axisOf direction)) = squaredNorm grid u := by
  simp only [componentSquared]
  rw [sum_comm]
  apply sum_congr rfl
  intro face _
  simp only [Fin.sum_univ_three, SourceBridge.axisOf_number, Fin.val_zero, Fin.val_one]
  cases axis grid admitted face <;> simp

theorem component_average (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Faces grid → ℝ) (direction : Axis3) (first second : Faces grid)
    (first_axis : axis grid admitted first = direction) (second_axis : axis grid admitted second = direction) :
    ((u first + u second) / 2) ^ 2 ≤ componentSquared grid admitted u direction := by
  have first_bound := component_point grid admitted u direction first first_axis
  have second_bound := component_point grid admitted u direction second second_axis
  nlinarith [sq_nonneg (u first - u second)]

end
end Navier.Channel3.Certificate
