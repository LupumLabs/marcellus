import Navier.Channel3.Certificate.PressureGraph
import Navier.Channel3.Certificate.PathPoincare

/-! The report's rational pressure gap on the actual compact channel graph. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.PressureGap

open FaceTable PressureCoordinates
open Navier.Semantics PressureBounds
noncomputable section

def productPressure (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (q : Cells grid → ℝ) :
    Fin (nx grid) → Fin (ny grid) → Fin (nz grid) → ℝ := fun x y z => q (flatten grid admitted (x, y, z))

theorem gradientX (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (q : Cells grid → ℝ) (p : Product grid) :
    (FaceTable.model grid admitted c).gradient q (faceX grid admitted (flatten grid admitted p)) =
      (c .X : ℝ) * (q (flatten grid admitted (nextX grid p)) - q (flatten grid admitted p)) := by
  change (c (axis grid admitted _) : ℝ) * (q (head grid admitted _) - q (tail grid admitted _)) = _
  rw [(faceX_axis_tail grid admitted _).1, (faceX_axis_tail grid admitted _).2, faceX_head]

theorem gradientZ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (q : Cells grid → ℝ) (p : Product grid) :
    (FaceTable.model grid admitted c).gradient q (faceZ grid admitted (flatten grid admitted p)) =
      (c .Z : ℝ) * (q (flatten grid admitted (nextZ grid p)) - q (flatten grid admitted p)) := by
  change (c (axis grid admitted _) : ℝ) * (q (head grid admitted _) - q (tail grid admitted _)) = _
  rw [(faceZ_axis_tail grid admitted _).1, (faceZ_axis_tail grid admitted _).2, faceZ_head]

theorem gradientY (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (q : Cells grid → ℝ) (p : NormalProduct grid) :
    (FaceTable.model grid admitted c).gradient q (normalFace grid admitted p) =
      (c .Y : ℝ) * (q (normalHead grid admitted p) - q (normalTail grid admitted p)) := by
  change (c (axis grid admitted _) : ℝ) * (q (head grid admitted _) - q (tail grid admitted _)) = _
  rw [(normal_axis_tail grid admitted _).1, (normal_axis_tail grid admitted _).2, normal_head]

theorem path_sum {n : Nat} (positive : 0 < n) (q : Fin n → ℝ) :
    (∑ i : Fin (n - 1), (q ⟨i.val + 1, by have := i.isLt; omega⟩ - q ⟨i.val, by have := i.isLt; omega⟩) ^ 2) =
      ∑ i, (q (PathPoincare.next i) - q i) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  rw [Fin.sum_univ_castSucc]
  simp only [PathPoincare.next_castSucc,
    PathPoincare.next_last, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]
  rfl

theorem gradient_energy_product (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (q : Cells grid → ℝ) :
    (∑ face, (FaceTable.model grid admitted c).gradient q face ^ 2) =
      ∑ x : Fin (nx grid), ∑ y : Fin (ny grid), ∑ z : Fin (nz grid),
        ((c .X : ℝ) ^ 2 * (productPressure grid admitted q (finRotate (nx grid) x) y z - productPressure grid admitted q x y z) ^ 2 +
          (c .Y : ℝ) ^ 2 * (productPressure grid admitted q x (PathPoincare.next y) z - productPressure grid admitted q x y z) ^ 2 +
          (c .Z : ℝ) ^ 2 * (productPressure grid admitted q x y (finRotate (nz grid) z) - productPressure grid admitted q x y z) ^ 2) := by
  rw [face_sum grid admitted, cell_sum grid admitted, cell_sum grid admitted]
  simp_rw [gradientX, gradientY, gradientZ, mul_pow]
  have normal_sum :
      (∑ x : Fin (nx grid), ∑ y : Fin (ny grid - 1), ∑ z : Fin (nz grid),
        (c .Y : ℝ) ^ 2 * (q (normalHead grid admitted (x, y, z)) - q (normalTail grid admitted (x, y, z))) ^ 2) =
      ∑ x : Fin (nx grid), ∑ y : Fin (ny grid), ∑ z : Fin (nz grid),
        (c .Y : ℝ) ^ 2 * (productPressure grid admitted q x (PathPoincare.next y) z - productPressure grid admitted q x y z) ^ 2 := by
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    calc
      _ = ∑ z : Fin (nz grid), ∑ y : Fin (ny grid),
          (c .Y : ℝ) ^ 2 * (productPressure grid admitted q x (PathPoincare.next y) z - productPressure grid admitted q x y z) ^ 2 := by
        apply sum_congr rfl
        intro z _
        rw [← mul_sum, ← mul_sum]
        congr 1
        exact path_sum (by have := admitted.ny_min; omega) (fun y => productPressure grid admitted q x y z)
      _ = _ := sum_comm
  rw [normal_sum]
  simp only [sum_add_distrib, productPressure, nextX, nextZ]

theorem product_mean (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (q : Cells grid → ℝ) :
    ProductPoincare.globalMean (productPressure grid admitted q) = mean q := by
  simp only [ProductPoincare.globalMean, productPressure, mean, cell_sum grid admitted q,
    admitted.cells_exact, Nat.cast_mul]

def ellX (grid : ChannelLayout3) (c : Axis3 → ℝ≥0) : ℝ := 16 * (c .X : ℝ) ^ 2 / (nx grid : ℝ) ^ 2
def ellY (grid : ChannelLayout3) (c : Axis3 → ℝ≥0) : ℝ := 4 * (c .Y : ℝ) ^ 2 / (ny grid : ℝ) ^ 2
def ellZ (grid : ChannelLayout3) (c : Axis3 → ℝ≥0) : ℝ := 16 * (c .Z : ℝ) ^ 2 / (nz grid : ℝ) ^ 2

def ell (grid : ChannelLayout3) (c : Axis3 → ℝ≥0) : ℝ :=
  if ny grid = 1 then min (ellX grid c) (ellZ grid c) else min (ellX grid c) (min (ellY grid c) (ellZ grid c))

theorem ell_positive (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) : 0 < ell grid c := by
  have px : 0 < (nx grid : ℝ) := by exact_mod_cast (show 0 < nx grid by have := admitted.nx_min; omega)
  have py : 0 < (ny grid : ℝ) := by exact_mod_cast (show 0 < ny grid by have := admitted.ny_min; omega)
  have pz : 0 < (nz grid : ℝ) := by exact_mod_cast (show 0 < nz grid by have := admitted.nz_min; omega)
  have cx : 0 < (c .X : ℝ) := positive .X
  have cy : 0 < (c .Y : ℝ) := positive .Y
  have cz : 0 < (c .Z : ℝ) := positive .Z
  unfold ell ellX ellY ellZ
  split_ifs <;> positivity

theorem ell_le_X (grid : ChannelLayout3) (c : Axis3 → ℝ≥0) :
    ell grid c ≤ (c .X : ℝ) ^ 2 * (16 / (nx grid : ℝ) ^ 2) := by
  have bound : ell grid c ≤ ellX grid c := by unfold ell; split_ifs <;> exact min_le_left _ _
  simpa only [ellX, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using bound

theorem ell_le_Z (grid : ChannelLayout3) (c : Axis3 → ℝ≥0) :
    ell grid c ≤ (c .Z : ℝ) ^ 2 * (16 / (nz grid : ℝ) ^ 2) := by
  have bound : ell grid c ≤ ellZ grid c := by
    unfold ell
    split_ifs
    · exact min_le_right _ _
    · exact (min_le_right _ _).trans (min_le_right _ _)
  simpa only [ellZ, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using bound

theorem ell_le_Y (grid : ChannelLayout3) (c : Axis3 → ℝ≥0) (thick : ny grid ≠ 1) :
    ell grid c ≤ (c .Y : ℝ) ^ 2 * (4 / (ny grid : ℝ) ^ 2) := by
  have bound : ell grid c ≤ ellY grid c := by
    simp only [ell, thick, ↓reduceIte]
    exact (min_le_right _ _).trans (min_le_left _ _)
  simpa only [ellY, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using bound

theorem centered_coercivity (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) (q : Cells grid → ℝ) :
    ell grid c * squareSum (centered q) ≤ ∑ face, (FaceTable.model grid admitted c).gradient q face ^ 2 := by
  have px : 0 < nx grid := by have := admitted.nx_min; omega
  have py : 0 < ny grid := by have := admitted.ny_min; omega
  have pz : 0 < nz grid := by have := admitted.nz_min; omega
  letI : NeZero (nx grid) := ⟨Nat.ne_of_gt px⟩
  letI : NeZero (nz grid) := ⟨Nat.ne_of_gt pz⟩
  let byWeight : ℝ := if ny grid = 1 then 1 else (c .Y : ℝ) ^ 2
  let ly : ℝ := if ny grid = 1 then ell grid c else 4 / (ny grid : ℝ) ^ 2
  have lineX (p : Fin (nx grid) → ℝ) : (16 / (nx grid : ℝ) ^ 2) * ProductPoincare.variance p ≤ ProductPoincare.edgeEnergy (finRotate (nx grid)) p := by
    simpa only [ProductPoincare.variance, ProductPoincare.mean, ProductPoincare.edgeEnergy, Fintype.card_fin] using CyclicPoincare.poincare p
  have lineZ (p : Fin (nz grid) → ℝ) : (16 / (nz grid : ℝ) ^ 2) * ProductPoincare.variance p ≤ ProductPoincare.edgeEnergy (finRotate (nz grid)) p := by
    simpa only [ProductPoincare.variance, ProductPoincare.mean, ProductPoincare.edgeEnergy, Fintype.card_fin] using CyclicPoincare.poincare p
  have lineY (p : Fin (ny grid) → ℝ) : ly * ProductPoincare.variance p ≤ ProductPoincare.edgeEnergy PathPoincare.next p := by
    by_cases thin : ny grid = 1
    · have same : p = fun _ => p ⟨0, py⟩ := by
        funext y
        congr 1
        apply Fin.ext
        have := y.isLt
        omega
      rw [same]
      simp [ProductPoincare.variance, ProductPoincare.mean, ProductPoincare.edgeEnergy, thin]
    · simpa only [ly, thin, ↓reduceIte] using PathPoincare.poincare py p
  have yweight : 0 ≤ byWeight := by unfold byWeight; split_ifs <;> positivity
  have yle : ell grid c ≤ byWeight * ly := by
    by_cases thin : ny grid = 1
    · simp only [byWeight, ly, thin, ↓reduceIte, one_mul, le_refl]
    · simpa only [byWeight, ly, thin, ↓reduceIte] using ell_le_Y grid c thin
  have bound := ProductPoincare.weighted_three_factor (nx grid) (ny grid) (nz grid) px py pz
    (finRotate (nx grid)) PathPoincare.next (finRotate (nz grid)) (ell grid c)
    ((c .X : ℝ) ^ 2) byWeight ((c .Z : ℝ) ^ 2)
    (16 / (nx grid : ℝ) ^ 2) ly (16 / (nz grid : ℝ) ^ 2)
    (le_of_lt (ell_positive grid admitted c positive)) (sq_nonneg _) yweight (sq_nonneg _)
    (ell_le_X grid c) yle (ell_le_Z grid c) lineX lineY lineZ (productPressure grid admitted q)
  have weight_identity (x : Fin (nx grid)) (y : Fin (ny grid)) (z : Fin (nz grid)) :
      byWeight * (productPressure grid admitted q x (PathPoincare.next y) z - productPressure grid admitted q x y z) ^ 2 =
      (c .Y : ℝ) ^ 2 * (productPressure grid admitted q x (PathPoincare.next y) z - productPressure grid admitted q x y z) ^ 2 := by
    by_cases thin : ny grid = 1
    · have last : ¬y.val + 1 < ny grid := by have := y.isLt; omega
      simp only [PathPoincare.next, last, ↓reduceDIte, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
    · simp only [byWeight, thin, ↓reduceIte]
  simp_rw [weight_identity] at bound
  rw [product_mean, ← gradient_energy_product] at bound
  simpa only [squareSum, centered, cell_sum grid admitted, productPressure] using bound

theorem mean_zero_coercivity (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PressureGraph.Positive c) :
    MeanZeroCoercivity (FaceTable.model grid admitted c) (ell grid c) := by
  intro q zero_sum
  have same : centered q = q := by
    funext cell
    simp only [centered, mean, zero_sum, zero_div, sub_zero]
  simpa only [same] using centered_coercivity grid admitted c positive q

end
end Navier.Channel3.Certificate.PressureGap
