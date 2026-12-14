import Navier.Grid3.VortexStretching

/-! Signed omission bounds for an exact-real face field and a retained field
evaluated on the same periodic MAC grid with the same inverse spacings. -/

namespace Navier.Grid3.VortexStretching

open Aeneas Aeneas.Std Finset
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open FaceTable
open scoped NNReal

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable (grid : Layout3) (admitted : AdmittedIntegerLayout grid) (s : Axis3 → ℝ≥0)

theorem centeredGradient_add (v w : Faces grid → ℝ) (i j : Fin 3) (cell : Cells grid) :
    centeredGradient grid admitted s (v + w) i j cell =
      centeredGradient grid admitted s v i j cell + centeredGradient grid admitted s w i j cell := by
  by_cases diagonal : i = j <;>
    simp only [centeredGradient, diagonal, if_true, if_false, edgeAverage,
      Grid3Source.StressIncidence.difference, Pi.add_apply] <;> ring

theorem centeredCurl_add (v w : Faces grid → ℝ) (i : Fin 3) (cell : Cells grid) :
    centeredCurl grid admitted s (v + w) i cell =
      centeredCurl grid admitted s v i cell + centeredCurl grid admitted s w i cell := by
  fin_cases i <;> simp only [centeredCurl, centeredGradient_add] <;> ring

/-- Symmetric part of the common-cell velocity gradient. -/
def centeredStrain (v : Faces grid → ℝ) (i j : Fin 3) (cell : Cells grid) : ℝ :=
  (centeredGradient grid admitted s v i j cell + centeredGradient grid admitted s v j i cell) / 2

theorem centeredStrain_add (v w : Faces grid → ℝ) (i j : Fin 3) (cell : Cells grid) :
    centeredStrain grid admitted s (v + w) i j cell =
      centeredStrain grid admitted s v i j cell + centeredStrain grid admitted s w i j cell := by
  simp only [centeredStrain, centeredGradient_add]
  ring

def bilinearContraction (left : Fin 3 → ℝ) (strain : Fin 3 → Fin 3 → ℝ)
    (right : Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j, left i * strain i j * right j

def cellAverage (values : Cells grid → ℝ) : ℝ :=
  (∑ cell, values cell) / (grid.cells.val : ℝ)

private theorem cellAverage_add (f g : Cells grid → ℝ) :
    cellAverage grid (fun cell => f cell + g cell) = cellAverage grid f + cellAverage grid g := by
  rw [cellAverage, sum_add_distrib, add_div]
  rfl

private theorem cellAverage_sub (f g : Cells grid → ℝ) :
    cellAverage grid (fun cell => f cell - g cell) = cellAverage grid f - cellAverage grid g := by
  rw [cellAverage, sum_sub_distrib, sub_div]
  rfl

private theorem cellAverage_mono (f g : Cells grid → ℝ) (bound : ∀ cell, f cell ≤ g cell) :
    cellAverage grid f ≤ cellAverage grid g := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun cell _ => bound cell) (Nat.cast_nonneg _)

private theorem abs_cellAverage_le (f g : Cells grid → ℝ) (bound : ∀ cell, |f cell| ≤ g cell) :
    |cellAverage grid f| ≤ cellAverage grid g := by
  simp only [cellAverage, abs_div, abs_of_nonneg (Nat.cast_nonneg grid.cells.val :
    (0 : ℝ) ≤ grid.cells.val)]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun cell _ => bound cell)) (Nat.cast_nonneg _)

private theorem density_eq_strain (v : Faces grid → ℝ) (cell : Cells grid) :
    density grid admitted s v cell =
      contraction (fun i => centeredCurl grid admitted s v i cell)
        (fun i j => centeredStrain grid admitted s v i j cell) :=
  contraction_symmetric _ _

/-- Exact polarization at each cell. The first term keeps the retained curl
and inserts the omitted strain. The second term accounts for the changed curl. -/
theorem density_add_sub_eq_omission (v w : Faces grid → ℝ) (cell : Cells grid) :
    density grid admitted s (v + w) cell - density grid admitted s v cell =
      contraction (fun i => centeredCurl grid admitted s v i cell)
          (fun i j => centeredStrain grid admitted s w i j cell) +
        bilinearContraction (fun i => centeredCurl grid admitted s w i cell)
          (fun i j => centeredStrain grid admitted s (v + w) i j cell)
          (fun j => 2 * centeredCurl grid admitted s v j cell + centeredCurl grid admitted s w j cell) := by
  simp only [density_eq_strain, contraction, bilinearContraction, Fin.sum_univ_three,
    centeredCurl_add, centeredStrain, centeredGradient_add]
  ring

theorem mean_add_sub_eq_omission (v w : Faces grid → ℝ) :
    mean grid admitted s (v + w) - mean grid admitted s v =
      cellAverage grid fun cell =>
        contraction (fun i => centeredCurl grid admitted s v i cell)
            (fun i j => centeredStrain grid admitted s w i j cell) +
          bilinearContraction (fun i => centeredCurl grid admitted s w i cell)
            (fun i j => centeredStrain grid admitted s (v + w) i j cell)
            (fun j => 2 * centeredCurl grid admitted s v j cell + centeredCurl grid admitted s w j cell) := by
  simp only [mean, cellAverage, ← sub_div, ← sum_sub_distrib, density_add_sub_eq_omission]

/-- An omitted field with zero centered curl can still change the signed mean
through the alignment of its strain with the retained curl. -/
theorem mean_add_sub_of_centeredCurl_eq_zero (v w : Faces grid → ℝ)
    (hidden : ∀ i cell, centeredCurl grid admitted s w i cell = 0) :
    mean grid admitted s (v + w) - mean grid admitted s v =
      cellAverage grid fun cell =>
        contraction (fun i => centeredCurl grid admitted s v i cell)
          (fun i j => centeredStrain grid admitted s w i j cell) := by
  simp only [mean_add_sub_eq_omission, hidden, bilinearContraction, zero_mul, sum_const_zero, add_zero]

/-- Componentwise outward bounds on the discarded strain and curl. -/
structure OmissionBounds (grid : Layout3) where
  strainLower : Fin 3 → Fin 3 → Cells grid → ℝ
  strainUpper : Fin 3 → Fin 3 → Cells grid → ℝ
  curlAbs : Fin 3 → Cells grid → ℝ

/-- The radius for the curl correction in the polarization identity. -/
def curlErrorRadius (v : Faces grid → ℝ) (bounds : OmissionBounds grid) : ℝ :=
  cellAverage grid fun cell => ∑ i, ∑ j,
    bounds.curlAbs i cell * (|centeredStrain grid admitted s v i j cell| +
      max |bounds.strainLower i j cell| |bounds.strainUpper i j cell|) *
      (2 * |centeredCurl grid admitted s v j cell| + bounds.curlAbs j cell)

/-- Signed lower endpoint using the retained curl correlations. -/
def omissionLower (v : Faces grid → ℝ) (bounds : OmissionBounds grid) : ℝ :=
  (cellAverage grid fun cell => ∑ i, ∑ j,
    let p := centeredCurl grid admitted s v i cell * centeredCurl grid admitted s v j cell
    min (p * bounds.strainLower i j cell) (p * bounds.strainUpper i j cell)) -
      curlErrorRadius grid admitted s v bounds

/-- Signed upper endpoint using the retained curl correlations. -/
def omissionUpper (v : Faces grid → ℝ) (bounds : OmissionBounds grid) : ℝ :=
  (cellAverage grid fun cell => ∑ i, ∑ j,
    let p := centeredCurl grid admitted s v i cell * centeredCurl grid admitted s v j cell
    max (p * bounds.strainLower i j cell) (p * bounds.strainUpper i j cell)) +
      curlErrorRadius grid admitted s v bounds

variable (v w : Faces grid → ℝ) (bounds : OmissionBounds grid)
  (strainLower : ∀ i j cell, bounds.strainLower i j cell ≤ centeredStrain grid admitted s w i j cell)
  (strainUpper : ∀ i j cell, centeredStrain grid admitted s w i j cell ≤ bounds.strainUpper i j cell)
  (curlBound : ∀ i cell, |centeredCurl grid admitted s w i cell| ≤ bounds.curlAbs i cell)

private theorem mul_mem_endpoints (coefficient lower value upper : ℝ)
    (lowerBound : lower ≤ value) (upperBound : value ≤ upper) :
    min (coefficient * lower) (coefficient * upper) ≤ coefficient * value ∧
      coefficient * value ≤ max (coefficient * lower) (coefficient * upper) := by
  rcases le_total 0 coefficient with nonneg | nonpos
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left lowerBound nonneg),
      (mul_le_mul_of_nonneg_left upperBound nonneg).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left upperBound nonpos),
      (mul_le_mul_of_nonpos_left lowerBound nonpos).trans (le_max_left _ _)⟩

include strainLower strainUpper in
private theorem alignment_entry_interval (i j : Fin 3) (cell : Cells grid) :
    let p := centeredCurl grid admitted s v i cell * centeredCurl grid admitted s v j cell
    let entry := centeredCurl grid admitted s v i cell * centeredStrain grid admitted s w i j cell *
      centeredCurl grid admitted s v j cell
    min (p * bounds.strainLower i j cell) (p * bounds.strainUpper i j cell) ≤ entry ∧
      entry ≤ max (p * bounds.strainLower i j cell) (p * bounds.strainUpper i j cell) := by
  dsimp only
  rw [mul_right_comm (centeredCurl grid admitted s v i cell) (centeredStrain grid admitted s w i j cell)]
  exact mul_mem_endpoints _ _ _ _ (strainLower i j cell) (strainUpper i j cell)

include strainLower strainUpper in
private theorem strain_abs_le (i j : Fin 3) (cell : Cells grid) :
    |centeredStrain grid admitted s (v + w) i j cell| ≤ |centeredStrain grid admitted s v i j cell| +
      max |bounds.strainLower i j cell| |bounds.strainUpper i j cell| := by
  rw [centeredStrain_add]
  refine (abs_add_le ..).trans (add_le_add (le_refl _) (abs_le.mpr ⟨?_, ?_⟩))
  · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (strainLower i j cell))
  · exact (strainUpper i j cell).trans ((le_abs_self _).trans (le_max_right _ _))

include strainLower strainUpper curlBound in
private theorem abs_curl_correction_le (cell : Cells grid) :
    |bilinearContraction (fun i => centeredCurl grid admitted s w i cell)
      (fun i j => centeredStrain grid admitted s (v + w) i j cell)
      (fun j => 2 * centeredCurl grid admitted s v j cell + centeredCurl grid admitted s w j cell)| ≤
    ∑ i, ∑ j, bounds.curlAbs i cell * (|centeredStrain grid admitted s v i j cell| +
      max |bounds.strainLower i j cell| |bounds.strainUpper i j cell|) *
      (2 * |centeredCurl grid admitted s v j cell| + bounds.curlAbs j cell) := by
  unfold bilinearContraction
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
  have nonnegCurl (axis : Fin 3) : 0 ≤ bounds.curlAbs axis cell :=
    (abs_nonneg _).trans (curlBound axis cell)
  have doubled : |2 * centeredCurl grid admitted s v j cell + centeredCurl grid admitted s w j cell| ≤
      2 * |centeredCurl grid admitted s v j cell| + bounds.curlAbs j cell := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact add_le_add (le_refl _) (curlBound j cell)
  rw [abs_mul, abs_mul]
  refine mul_le_mul (mul_le_mul (curlBound i cell)
    (strain_abs_le grid admitted s v w bounds strainLower strainUpper i j cell)
    (abs_nonneg _) (nonnegCurl i)) doubled (abs_nonneg _) ?_
  exact mul_nonneg (nonnegCurl i) (add_nonneg (abs_nonneg _) ((abs_nonneg _).trans (le_max_left _ _)))

include strainLower strainUpper curlBound in
/-- A finite signed interval for the mean error. Curl-free omissions can use
zero curl caps and retain all the signed alignment terms in the endpoints. -/
theorem mean_add_sub_mem_omissionInterval :
    mean grid admitted s (v + w) - mean grid admitted s v ∈
      Set.Icc (omissionLower grid admitted s v bounds) (omissionUpper grid admitted s v bounds) := by
  rw [mean_add_sub_eq_omission, cellAverage_add]
  let alignment cell := contraction (fun i => centeredCurl grid admitted s v i cell)
    (fun i j => centeredStrain grid admitted s w i j cell)
  let curlCorrection cell := bilinearContraction (fun i => centeredCurl grid admitted s w i cell)
    (fun i j => centeredStrain grid admitted s (v + w) i j cell)
    (fun j => 2 * centeredCurl grid admitted s v j cell + centeredCurl grid admitted s w j cell)
  have correctionBound : |cellAverage grid curlCorrection| ≤ curlErrorRadius grid admitted s v bounds :=
    abs_cellAverage_le grid _ _ (abs_curl_correction_le grid admitted s v w bounds strainLower strainUpper
      curlBound)
  have correction := abs_le.mp correctionBound
  change cellAverage grid alignment + cellAverage grid curlCorrection ∈ Set.Icc _ _
  constructor
  · unfold omissionLower
    rw [sub_eq_add_neg]
    refine add_le_add (cellAverage_mono grid _ _ (fun cell => ?_)) correction.1
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      (alignment_entry_interval grid admitted s v w bounds strainLower strainUpper i j cell).1
  · unfold omissionUpper
    refine add_le_add (cellAverage_mono grid _ _ (fun cell => ?_)) correction.2
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      (alignment_entry_interval grid admitted s v w bounds strainLower strainUpper i j cell).2

include strainLower strainUpper curlBound in
/-- Both interval endpoints may meet the absolute tolerance exactly. -/
theorem abs_mean_add_sub_le_of_omissionInterval (tolerance : ℝ)
    (lowerOK : -tolerance ≤ omissionLower grid admitted s v bounds)
    (upperOK : omissionUpper grid admitted s v bounds ≤ tolerance) :
    |mean grid admitted s (v + w) - mean grid admitted s v| ≤ tolerance := by
  have interval := mean_add_sub_mem_omissionInterval grid admitted s v w bounds strainLower strainUpper
    curlBound
  exact abs_le.mpr ⟨lowerOK.trans interval.1, interval.2.trans upperOK⟩

section Blocks

variable {Block : Type*} [Fintype Block] [DecidableEq Block] (block : Cells grid → Block)

private def blockWeightedSum (weight : Fin 3 → Fin 3 → Cells grid → ℝ)
    (coefficient : Fin 3 → Fin 3 → Block → ℝ) : ℝ :=
  (∑ region, ∑ i, ∑ j, (∑ cell ∈ univ with block cell = region, weight i j cell) *
    coefficient i j region) / (grid.cells.val : ℝ)

private theorem blockWeightedSum_eq_cellAverage (weight : Fin 3 → Fin 3 → Cells grid → ℝ)
    (coefficient : Fin 3 → Fin 3 → Block → ℝ) :
    blockWeightedSum grid block weight coefficient = cellAverage grid fun cell =>
      ∑ i, ∑ j, weight i j cell * coefficient i j (block cell) := by
  unfold blockWeightedSum cellAverage
  congr 1
  calc
    _ = ∑ region, ∑ cell ∈ univ with block cell = region, ∑ i, ∑ j,
        weight i j cell * coefficient i j (block cell) := by
      refine sum_congr rfl fun region _ => ?_
      simp only [sum_mul]
      calc
        _ = ∑ i, ∑ cell ∈ univ with block cell = region, ∑ j,
            weight i j cell * coefficient i j region := sum_congr rfl fun _ _ => sum_comm
        _ = ∑ cell ∈ univ with block cell = region, ∑ i, ∑ j,
            weight i j cell * coefficient i j region := sum_comm
        _ = _ := sum_congr rfl fun _ cell_mem => by rw [(mem_filter.mp cell_mem).2]
    _ = _ := sum_fiberwise univ block _

/-- Contract each block's signed retained curl second moment with its nominal
omitted strain and divide by the whole grid's cell count. -/
def blockAlignment (v : Faces grid → ℝ) (nominal : Fin 3 → Fin 3 → Block → ℝ) : ℝ :=
  blockWeightedSum grid block
    (fun i j cell => centeredCurl grid admitted s v i cell * centeredCurl grid admitted s v j cell) nominal

/-- Bound the cost of within-block strain variation with the moment of the
absolute curl products. -/
def blockAlignmentRadius (v : Faces grid → ℝ) (variationCap : Fin 3 → Fin 3 → Block → ℝ) : ℝ :=
  blockWeightedSum grid block
    (fun i j cell => |centeredCurl grid admitted s v i cell * centeredCurl grid admitted s v j cell|)
    variationCap

/-- For curl-free omissions, coarse nominal strains and block curl moments
enclose the signed correction given outward bounds on the strain variation. -/
theorem abs_mean_add_sub_sub_blockAlignment_le (v w : Faces grid → ℝ)
    (nominal variationCap : Fin 3 → Fin 3 → Block → ℝ)
    (hidden : ∀ i cell, centeredCurl grid admitted s w i cell = 0)
    (variation : ∀ i j cell, |centeredStrain grid admitted s w i j cell - nominal i j (block cell)| ≤
      variationCap i j (block cell)) :
    |mean grid admitted s (v + w) - mean grid admitted s v - blockAlignment grid admitted s block v nominal| ≤
      blockAlignmentRadius grid admitted s block v variationCap := by
  rw [mean_add_sub_of_centeredCurl_eq_zero grid admitted s v w hidden, blockAlignment, blockAlignmentRadius,
    blockWeightedSum_eq_cellAverage, blockWeightedSum_eq_cellAverage, ← cellAverage_sub]
  refine abs_cellAverage_le grid _ _ fun cell => ?_
  let p i j := centeredCurl grid admitted s v i cell * centeredCurl grid admitted s v j cell
  have regrouped :
      contraction (fun i => centeredCurl grid admitted s v i cell)
          (fun i j => centeredStrain grid admitted s w i j cell) -
        (∑ i, ∑ j, p i j * nominal i j (block cell)) =
      ∑ i, ∑ j, p i j * (centeredStrain grid admitted s w i j cell - nominal i j (block cell)) := by
    simp only [contraction, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp [p]
    ring
  rw [regrouped]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (variation i j cell) (abs_nonneg _)

/-- The signed block moments give the exact correction when the omitted strain
is constant within each block and the omitted centered curl vanishes. -/
theorem mean_add_sub_eq_blockAlignment_of_centeredCurl_eq_zero (v w : Faces grid → ℝ)
    (nominal : Fin 3 → Fin 3 → Block → ℝ)
    (hidden : ∀ i cell, centeredCurl grid admitted s w i cell = 0)
    (constant : ∀ i j cell, centeredStrain grid admitted s w i j cell = nominal i j (block cell)) :
    mean grid admitted s (v + w) - mean grid admitted s v = blockAlignment grid admitted s block v nominal := by
  have bound := abs_mean_add_sub_sub_blockAlignment_le grid admitted s block v w nominal
    (fun _ _ _ => 0) hidden (by
      intro i j cell
      simp only [constant i j cell, sub_self, abs_zero, le_refl])
  simp only [blockAlignmentRadius, blockWeightedSum, mul_zero, sum_const_zero, zero_div,
    abs_nonpos_iff] at bound
  exact sub_eq_zero.mp bound

end Blocks

end

end Navier.Grid3.VortexStretching
