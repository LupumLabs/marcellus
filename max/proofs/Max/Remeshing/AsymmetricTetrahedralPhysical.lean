import Max.Remeshing.AsymmetricTetrahedralGeometry
import Max.Remeshing.AsymmetricTetrahedralTransfer
import Max.Remeshing.TetrahedronMoments
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Exact integration and a full-space sixth-moment estimate for the asymmetric tetrahedra. -/

namespace Max.AsymmetricTetrahedralPhysical

open MeasureTheory TetrahedronMoments TraceRegionTransfer
open scoped BigOperators ENNReal InnerProductSpace

set_option autoImplicit false

noncomputable section

abbrev Vec := EuclideanSpace ℝ (Fin 3)
abbrev Corners := Fin 4 → Fin 3 → ℝ

/-- The restriction of Lebesgue measure to the reference cell, weighted by the physical Jacobian. -/
def referenceMeasure (d : ℝ) : Measure Point := ENNReal.ofReal d • volume.restrict reference

private theorem integral_referenceMeasure (d : ℝ) (hd : 0 ≤ d) (f : Point → ℝ) :
    (∫ p, f p ∂referenceMeasure d) = d * ∫ p in reference, f p := by
  rw [referenceMeasure, integral_smul_measure, ENNReal.toReal_ofReal hd, smul_eq_mul]

/-- Integrating with the Jacobian weight gives the Lebesgue integral on the affine image. -/
theorem affine_image_integral (A : Point ≃L[ℝ] Point) (o : Point) (f : Point → ℝ) :
    (∫ q in (fun p => A p + o) '' reference, f q) =
      ∫ p, f (A p + o) ∂referenceMeasure |A.toContinuousLinearMap.det| := by
  rw [integral_referenceMeasure _ (abs_nonneg _), integral_affine_image]

private def interpolate (b : Corners) (p : Point) : Vec :=
  ∑ i, barycentric p i • WithLp.toLp 2 (b i)

private theorem continuous_weight (i : Fin 4) : Continuous (fun p => barycentric p i) :=
  (continuous_apply i).comp continuous_barycentric

private theorem continuous_interpolate (b : Corners) : Continuous (interpolate b) :=
  continuous_finsetSum _ fun i _ => (continuous_weight i).smul continuous_const

private theorem interpolate_coordinate (b : Corners) (p : Point) (k : Fin 3) :
    interpolate b p k = ∑ i, barycentric p i * b i k := by
  simp only [interpolate, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem interpolate_norm_sq (b : Corners) (p : Point) :
    ‖interpolate b p‖ ^ 2 = ∑ k : Fin 3, (∑ i, barycentric p i * b i k) ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, interpolate_coordinate]

private def referenceCell (d : ℝ) (b : Corners) (c : Fin 3 → ℝ) : CellReconstruction (referenceMeasure d) Vec where
  field := interpolate b
  curl := fun _ => WithLp.toLp 2 c
  integrable :=
    ⟨(integrableOn_reference ((continuous_interpolate b).norm.pow 2)).smul_measure ENNReal.ofReal_ne_top,
     (integrableOn_reference continuous_const).smul_measure ENNReal.ofReal_ne_top,
     (integrableOn_reference ((continuous_interpolate b).norm.pow 6)).smul_measure ENNReal.ofReal_ne_top⟩

private theorem integral_weight_mul (i j : Fin 4) :
    (∫ p in reference, barycentric p i * barycentric p j) = (if i = j then 2 else 1) / 120 := by
  let exponent (k : Fin 4) : ℕ := (if i = k then 1 else 0) + (if j = k then 1 else 0)
  have product (p : Point) : barycentric p i * barycentric p j =
      monomial (exponent 0) (exponent 1) (exponent 2) (exponent 3) p := by
    fin_cases i <;> fin_cases j <;> simp [exponent, barycentric, monomial, pow_two, mul_comm]
  simp_rw [product, integral_monomial]
  fin_cases i <;> fin_cases j <;> norm_num [exponent, Nat.factorial_succ, Fin.ext_iff]

private theorem integral_scalar_product (v w : Fin 4 → ℝ) :
    (∫ p in reference, (∑ i, barycentric p i * v i) * (∑ j, barycentric p j * w j)) =
      ((∑ i, v i * w i) + (∑ i, v i) * (∑ j, w j)) / 120 := by
  have product (p : Point) : (∑ i, barycentric p i * v i) * (∑ j, barycentric p j * w j) =
      ∑ i, ∑ j, (v i * w j) * (barycentric p i * barycentric p j) := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have productContinuous (i j : Fin 4) :
      Continuous (fun p => (v i * w j) * (barycentric p i * barycentric p j)) :=
    continuous_const.mul ((continuous_weight i).mul (continuous_weight j))
  calc
    _ = ∑ i, ∑ j, (v i * w j) * ((if i = j then 2 else 1) / 120) := by
      simp_rw [product]
      rw [integral_finsetSum _ (fun i _ => integrableOn_reference
        (continuous_finsetSum _ (fun j _ => productContinuous i j)))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => integrableOn_reference (productContinuous i j))]
      simp_rw [integral_const_mul, integral_weight_mul]
    _ = _ := by
      simp only [Fin.sum_univ_four]
      norm_num [Fin.ext_iff]
      ring

private theorem reference_inner (d : ℝ) (hd : 0 ≤ d) (b c : Corners) :
    (∫ p, ⟪interpolate b p, interpolate c p⟫_ℝ ∂referenceMeasure d) =
      (d / 120) * ((∑ i, ∑ k, b i k * c i k) + ∑ k, (∑ i, b i k) * (∑ j, c j k)) := by
  rw [integral_referenceMeasure d hd]
  simp_rw [PiLp.inner_apply, Real.inner_apply, interpolate_coordinate]
  have component (a : Corners) (k : Fin 3) : Continuous (fun p => ∑ i, barycentric p i * a i k) :=
    continuous_finsetSum _ (fun i _ => (continuous_weight i).mul continuous_const)
  have product (k : Fin 3) : IntegrableOn
      (fun p => (∑ i, barycentric p i * b i k) * (∑ j, barycentric p j * c j k)) reference :=
    integrableOn_reference ((component b k).mul (component c k))
  rw [integral_finsetSum _ (fun k _ => product k)]
  simp_rw [integral_scalar_product]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_comm (f := fun k i => b i k * c i k)]
  ring

/-- The exact affine-field mass Gram on a cell of Jacobian `d`. -/
private theorem reference_mass (d : ℝ) (hd : 0 ≤ d) (b : Corners) :
    MaskedPairing.volumeEnergy (referenceMeasure d) (interpolate b) =
      (d / 120) * ((∑ i, ∑ k, (b i k) ^ 2) + ∑ k, (∑ i, b i k) ^ 2) := by
  simpa only [MaskedPairing.volumeEnergy, real_inner_self_eq_norm_sq, ← pow_two] using reference_inner d hd b b

private theorem reference_integral_const (x : ℝ) : (∫ _ in reference, x) = x / 6 := by
  have one : (∫ _ in reference, (1 : ℝ)) = 1 / 6 := by
    simpa [monomial, Nat.factorial_succ] using integral_monomial 0 0 0 0
  calc
    _ = ∫ _ in reference, x * (1 : ℝ) := by simp
    _ = _ := by rw [integral_const_mul, one]; ring

private theorem reference_curl (d : ℝ) (hd : 0 ≤ d) (c : Fin 3 → ℝ) :
    MaskedPairing.volumeEnergy (referenceMeasure d) (fun _ => (WithLp.toLp 2 c : Vec)) =
      (d / 6) * ∑ k, (c k) ^ 2 := by
  unfold MaskedPairing.volumeEnergy
  rw [integral_referenceMeasure d hd, reference_integral_const, EuclideanSpace.real_norm_sq_eq]
  change d * ((∑ k, (c k) ^ 2) / 6) = _
  ring

private theorem weight_nonneg {p : Point} (hp : p ∈ reference) (i : Fin 4) : 0 ≤ barycentric p i := by
  obtain ⟨h₁, h₂, h₃, hsum⟩ := hp
  fin_cases i <;> simp [barycentric] <;> linarith

private theorem weight_sum (p : Point) : ∑ i, barycentric p i = 1 := by
  simp [Fin.sum_univ_four, barycentric]
  ring

private theorem norm_sq_le_corner_sum (b : Corners) {p : Point} (hp : p ∈ reference) :
    ‖interpolate b p‖ ^ 2 ≤ ∑ i, ∑ k, (b i k) ^ 2 := by
  have convex : ConvexOn ℝ (Set.univ : Set Vec) (fun x => ‖x‖ ^ 2) :=
    (convexOn_norm convex_univ).pow (fun x _ => norm_nonneg x) 2
  have weight_le (i : Fin 4) : barycentric p i ≤ 1 := by
    rw [← weight_sum p]
    exact Finset.single_le_sum (fun j _ => weight_nonneg hp j) (Finset.mem_univ i)
  calc
    _ ≤ ∑ i : Fin 4, barycentric p i * ‖(WithLp.toLp 2 (b i) : Vec)‖ ^ 2 := by
      simpa only [interpolate, smul_eq_mul] using convex.map_sum_le
        (p := fun i => (WithLp.toLp 2 (b i) : Vec)) (fun i _ => weight_nonneg hp i)
        (weight_sum p) (fun _ _ => Set.mem_univ _)
    _ ≤ ∑ i : Fin 4, ‖(WithLp.toLp 2 (b i) : Vec)‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (weight_le i)
    _ = _ := by simp only [EuclideanSpace.real_norm_sq_eq]

private theorem referenceCell_moment_le (d : ℝ) (hd : (1 / 2 : ℝ) ≤ d) (b : Corners)
    (c : Fin 3 → ℝ) : (referenceCell d b c).moment ≤ 57600 * (referenceCell d b c).energy 1 ^ 3 := by
  let cell := referenceCell d b c
  have positive : 0 < d := lt_of_lt_of_le (by norm_num) hd
  have mass := reference_mass d positive.le b
  have mass_le := MaskedPairing.volumeEnergy_le_graphEnergy (referenceMeasure d) 1 cell.field cell.curl
  have corners_le : (d / 120) * (∑ i, ∑ k, (b i k) ^ 2) ≤ cell.energy 1 := calc
    _ ≤ MaskedPairing.volumeEnergy (referenceMeasure d) (interpolate b) := by
      rw [mass]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    _ ≤ cell.energy 1 := mass_le
  have corners_bound : (∑ i, ∑ k, (b i k) ^ 2) ≤ (120 / d) * cell.energy 1 := calc
    _ = (120 / d) * ((d / 120) * (∑ i, ∑ k, (b i k) ^ 2)) := by field_simp [positive.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left corners_le (by positivity)
  have supported : ∀ᵐ p ∂referenceMeasure d, p ∈ reference :=
    Measure.ae_smul_measure (ae_restrict_mem reference_measurable) (ENNReal.ofReal d)
  have evaluation : ∀ᵐ p ∂referenceMeasure d, ‖cell.field p‖ ^ 2 ≤ (120 / d) * cell.energy 1 := by
    filter_upwards [supported] with p hp
    exact (norm_sq_le_corner_sum b hp).trans corners_bound
  have quotient : 120 / d ≤ (240 : ℝ) := (div_le_iff₀ positive).mpr (by linarith only [hd])
  have energy_nonneg : 0 ≤ cell.energy 1 :=
    (MaskedPairing.volumeEnergy_nonnegative (referenceMeasure d) cell.field).trans mass_le
  calc
    _ ≤ (120 / d) ^ 2 * cell.energy 1 ^ 3 := sixthMoment_le_of_evaluation cell.integrable evaluation
    _ ≤ 57600 * cell.energy 1 ^ 3 := by
      have square := pow_le_pow_left₀ (by positivity : 0 ≤ 120 / d) quotient 2
      norm_num at square
      exact mul_le_mul_of_nonneg_right square (pow_nonneg energy_nonneg _)

private def thinCoefficients (a b : ℝ) : Fin 7 → ℝ :=
  ![b ^ 3, -6 * a * b ^ 2, 3 * a * b ^ 2 + 12 * a ^ 2 * b, -12 * a ^ 2 * b - 8 * a ^ 3,
    3 * a ^ 2 * b + 12 * a ^ 3, -6 * a ^ 3, a ^ 3]

private theorem reference_thin_moment (β a : ℝ) :
    (∫ p in reference, (β * (barycentric p 2) ^ 2 + a * (barycentric p 0 - barycentric p 2) ^ 2) ^ 3) =
      (a ^ 3 / 84 + 3 * β * a ^ 2 / 140 + 11 * β ^ 2 * a / 420 + β ^ 3 / 84) / 6 := by
  have expansion (p : Point) :
      (β * (barycentric p 2) ^ 2 + a * (barycentric p 0 - barycentric p 2) ^ 2) ^ 3 =
        ∑ i : Fin 7, thinCoefficients a (β + a) i * monomial i.val 0 (6 - i.val) 0 p := by
    simp [thinCoefficients, Fin.sum_univ_succ, monomial, barycentric]
    ring
  have terms (i : Fin 7) : IntegrableOn
      (fun p => thinCoefficients a (β + a) i * monomial i.val 0 (6 - i.val) 0 p) reference :=
    (integrableOn_reference (f := monomial i.val 0 (6 - i.val) 0) (by unfold monomial; fun_prop)).const_mul _
  simp_rw [expansion]
  rw [integral_finsetSum _ (fun i _ => terms i)]
  simp_rw [integral_const_mul, integral_monomial]
  norm_num [Fin.sum_univ_succ, Nat.factorial_succ, thinCoefficients]
  ring

open AsymmetricTetrahedralGeometry AsymmetricTetrahedralTransfer

/-- The oriented Whitney reconstruction on the cell's affine chart. The
reference measure carries the absolute determinant of the actual displacement columns. -/
def cellReconstruction (side : Side) (cell : Cell) (e : Circulation) :
    CellReconstruction (referenceMeasure (absDet side cell)) Vec :=
  referenceCell (absDet side cell) (fieldVertex side cell e) (curlVector side cell e)

/-- The integrated graph energy gives the exact mass and curl assembly of the geometry. -/
theorem cell_energy_eq (side : Side) (cell : Cell) (e : Circulation) :
    (cellReconstruction side cell e).energy 1 = cellEnergy side cell e := by
  have hd := (absDet_pos side cell).le
  simp only [cellReconstruction, CellReconstruction.energy, MaskedPairing.graphEnergy, referenceCell,
    one_pow, one_mul]
  rw [reference_mass _ hd, reference_curl _ hd]
  simp only [cellEnergy, cellMass, vertexMassGram, AsymmetricTetrahedralGeometry.volume, pointDot,
    Finset.sum_apply, ← pow_two]
  ring

private theorem thin_norm_sq (side : Side) (e : Circulation) (p : Point) :
    ‖(cellReconstruction side 0 e).field p‖ ^ 2 = (e 0) ^ 2 *
      ((if side = 0 then 2 else 17 / 16) * (barycentric p 2) ^ 2 +
        (100000 : ℝ) ^ 2 * (barycentric p 0 - barycentric p 2) ^ 2) := by
  change ‖interpolate (fieldVertex side 0 e) p‖ ^ 2 = _
  rw [interpolate_norm_sq]
  simpa only [affineField, pointDot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← pow_two] using
    thin_field_sq side e (barycentric p)

/-- The sixth moment on each actual thin cell is the reported monomial in the shared circulation. -/
theorem thin_moment_eq (side : Side) (e : Circulation) :
    (cellReconstruction side 0 e).moment = (if side = 0 then (b1 : ℝ) else (b4 : ℝ)) * (e 0) ^ 6 := by
  have density (p : Point) :
      ‖(cellReconstruction side 0 e).field p‖ ^ 6 = (e 0) ^ 6 *
        ((if side = 0 then 2 else 17 / 16) * (barycentric p 2) ^ 2 +
          (100000 : ℝ) ^ 2 * (barycentric p 0 - barycentric p 2) ^ 2) ^ 3 := by
    calc
      _ = (‖(cellReconstruction side 0 e).field p‖ ^ 2) ^ 3 := pow_mul _ 2 3
      _ = _ := by rw [thin_norm_sq]; ring
  rw [CellReconstruction.moment, sixthMoment, integral_referenceMeasure _ (absDet_pos side 0).le]
  simp_rw [density, integral_const_mul, reference_thin_moment]
  fin_cases side <;> norm_num [thin_absDet, b1_exact, b4_exact, Fin.ext_iff] <;> ring

/-- The uniform remainder estimate applies to every circulation on each nonthin cell. -/
theorem remainder_moment_le (side : Side) (cell : Cell) (nonthin : cell ≠ 0) (e : Circulation) :
    (cellReconstruction side cell e).moment ≤ 57600 * (cellReconstruction side cell e).energy 1 ^ 3 := by
  have h := remainder_volume_lower side cell nonthin
  unfold AsymmetricTetrahedralGeometry.volume at h
  exact referenceCell_moment_le _ (by linarith only [h]) _ _

def traceCoordinates (e : Circulation) : Trace := ![e 0, e 1]

private def withTrace (e : Circulation) (z : Trace) : Circulation :=
  fun i => if i = 0 then z 0 else if i = 1 then z 1 else e i

private theorem withTrace_zero (e : Circulation) (z : Trace) : withTrace e z 0 = z 0 := by
  simp [withTrace]

private theorem withTrace_trace (e : Circulation) : withTrace e (traceCoordinates e) = e := by
  funext i
  by_cases h₀ : i = 0
  · simp [h₀, withTrace, traceCoordinates]
  · by_cases h₁ : i = 1
    · simp [h₁, withTrace, traceCoordinates]
    · simp [h₀, h₁, withTrace]

private theorem thin_cell_same_trace (side : Side) (e f : Circulation) (h : e 0 = f 0) :
    cellReconstruction side 0 e = cellReconstruction side 0 f := by
  unfold cellReconstruction
  congr 1
  · funext i
    simp only [thin_fieldVertex, h]
  · simp only [thin_curlVector, h]

/-- Each physical region has one trace-only cell and five remainder cells. -/
def patch (side : Side) : Patch Trace Circulation :=
  Patch.ofCells 1 57600 (fun _ : Fin 1 => referenceMeasure (absDet side 0))
    (fun j : Fin 5 => referenceMeasure (absDet side j.succ))
    (fun z _ => cellReconstruction side 0 (withTrace 0 z))
    (fun e z j => cellReconstruction side j.succ (withTrace e z))
    (by norm_num) (fun e z j => remainder_moment_le side j.succ j.succ_ne_zero (withTrace e z))

private theorem patch_trace_energy (side : Side) (z : Trace) :
    (patch side).traceEnergy z = (if side = 0 then (a1 : ℝ) else (a4 : ℝ)) * (z 0) ^ 2 := by
  simp only [patch, Patch.ofCells, Fin.sum_univ_one, cell_energy_eq, thin_cellEnergy, withTrace_zero]
  norm_num [a1_exact, a4_exact]

private theorem patch_trace_moment (side : Side) (z : Trace) :
    (patch side).traceMoment z = (if side = 0 then (b1 : ℝ) else (b4 : ℝ)) * (z 0) ^ 6 := by
  simp only [patch, Patch.ofCells, Fin.sum_univ_one, thin_moment_eq, withTrace_zero]

/-- The thin-pair hypotheses are certified by integrating the twelve registered cell fields. -/
theorem physicalThinPair : ThinPair (patch 0) (patch 1) where
  leftEnergy z := by simpa [thinEnergy] using patch_trace_energy 0 z
  rightEnergy z := by simpa [thinEnergy, Fin.ext_iff] using patch_trace_energy 1 z
  leftMoment z := by simpa [thinMoment] using patch_trace_moment 0 z
  rightMoment z := by simpa [thinMoment, Fin.ext_iff] using patch_trace_moment 1 z
  leftLimit := by norm_num [patch, Patch.ofCells, remainderLimit]
  rightLimit := by norm_num [patch, Patch.ofCells, remainderLimit]

abbrev CellTag := Side × Cell
abbrev TaggedPoint := CellTag × Point

/-- Each tag carries the Jacobian-weighted measure of its own affine chart. -/
def taggedMeasure (tag : CellTag) : Measure TaggedPoint :=
  (referenceMeasure (absDet tag.1 tag.2)).map (Prod.mk tag)

/-- The disjoint union of the twelve registered chart measures. -/
def meshMeasure : Measure TaggedPoint := ∑ tag : CellTag, taggedMeasure tag

def meshField (e : Circulation) (p : TaggedPoint) : Vec :=
  (cellReconstruction p.1.1 p.1.2 e).field p.2

def meshCurl (e : Circulation) (p : TaggedPoint) : Vec :=
  (cellReconstruction p.1.1 p.1.2 e).curl p.2

private theorem tag_embedding (tag : CellTag) : MeasurableEmbedding (Prod.mk tag : Point → TaggedPoint) :=
  measurableEmbedding_prodMk_left tag

private def taggedCell (e : Circulation) (tag : CellTag) : CellReconstruction (taggedMeasure tag) Vec := by
  let embed := tag_embedding tag
  have cell := (cellReconstruction tag.1 tag.2 e).integrable
  exact ⟨meshField e, meshCurl e, ⟨embed.integrable_map_iff.mpr cell.fieldSquare,
    embed.integrable_map_iff.mpr cell.curlSquare, embed.integrable_map_iff.mpr cell.fieldSixth⟩⟩

private theorem taggedCell_energy (e : Circulation) (tag : CellTag) :
    (taggedCell e tag).energy 1 = (cellReconstruction tag.1 tag.2 e).energy 1 := by
  simp only [taggedCell, CellReconstruction.energy, taggedMeasure, MaskedPairing.graphEnergy,
    MaskedPairing.volumeEnergy, (tag_embedding tag).integral_map, meshField, meshCurl]

private theorem taggedCell_moment (e : Circulation) (tag : CellTag) :
    (taggedCell e tag).moment = (cellReconstruction tag.1 tag.2 e).moment := by
  simp only [taggedCell, CellReconstruction.moment, taggedMeasure, sixthMoment,
    (tag_embedding tag).integral_map, meshField]

private theorem patch_energy_eq_sum (side : Side) (e : Circulation) :
    (patch side).energy e (traceCoordinates e) = ∑ cell : Cell, (cellReconstruction side cell e).energy 1 := by
  have thin := thin_cell_same_trace side (withTrace 0 (traceCoordinates e)) e (by
    simp [withTrace_zero, traceCoordinates])
  simpa only [patch, Patch.energy, Patch.ofCells, Fin.sum_univ_one, withTrace_trace, thin] using
    (Fin.sum_univ_succ (fun cell : Cell => (cellReconstruction side cell e).energy 1)).symm

private theorem patch_moment_eq_sum (side : Side) (e : Circulation) :
    (patch side).moment e (traceCoordinates e) = ∑ cell : Cell, (cellReconstruction side cell e).moment := by
  have thin := thin_cell_same_trace side (withTrace 0 (traceCoordinates e)) e (by
    simp [withTrace_zero, traceCoordinates])
  simpa only [patch, Patch.moment, Patch.ofCells, Fin.sum_univ_one, withTrace_trace, thin] using
    (Fin.sum_univ_succ (fun cell : Cell => (cellReconstruction side cell e).moment)).symm

/-- The finite assembled field and curl use the same twelve cells as the patch split. -/
theorem mesh_integrals (e : Circulation) :
    ReconstructionIntegrals meshMeasure 1 (meshField e) (meshCurl e)
      ((patch 0).energy e (traceCoordinates e) + (patch 1).energy e (traceCoordinates e))
      ((patch 0).moment e (traceCoordinates e) + (patch 1).moment e (traceCoordinates e)) := by
  have assembled := reconstruction_integrals (μ := meshMeasure) taggedMeasure rfl 1 (taggedCell e)
    (w := meshField e) (curl := meshCurl e) (fun _ => Filter.EventuallyEq.rfl) (fun _ => Filter.EventuallyEq.rfl)
  refine ⟨assembled.integrable, assembled.energy_agrees.trans ?_, assembled.moment_agrees.trans ?_⟩
  · simp only [taggedCell_energy, Fintype.sum_prod_type, Fin.sum_univ_two, patch_energy_eq_sum]
  · simp only [taggedCell_moment, Fintype.sum_prod_type, Fin.sum_univ_two, patch_moment_eq_sum]

/-- The height-four transfer bounds the physical sixth moment on the entire reconstructed space. -/
theorem graph_bound_on_mesh (e : Circulation) :
    sixthMoment meshMeasure (meshField e) ≤
      (K : ℝ) * MaskedPairing.graphEnergy meshMeasure 1 (meshField e) (meshCurl e) ^ 3 :=
  physicalThinPair.graph_bound (mesh_integrals e)

private def pointCoordinates : Point ≃ₗ[ℝ] PointVec where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv _ := rfl
  right_inv v := by funext k; fin_cases k <;> rfl
  map_add' p q := by funext k; fin_cases k <;> rfl
  map_smul' a p := by funext k; fin_cases k <;> rfl

private def cellMatrix (side : Side) (cell : Cell) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun k j => cellPoint side cell j.succ k - cellPoint side cell 0 k

private theorem cellMatrix_det_ne_zero (side : Side) (cell : Cell) : (cellMatrix side cell).det ≠ 0 := by
  have h := absDet_pos side cell
  rw [absDet_eq_matrix_det] at h
  exact abs_pos.mp h

private def cellLinear (side : Side) (cell : Cell) : PointVec ≃ₗ[ℝ] PointVec :=
  letI := Matrix.invertibleOfIsUnitDet (cellMatrix side cell) (isUnit_iff_ne_zero.mpr (cellMatrix_det_ne_zero side cell))
  (cellMatrix side cell).toLinearEquiv' inferInstance

/-- The linear part of the affine map from the reference tetrahedron to the registered cell. -/
def cellChart (side : Side) (cell : Cell) : Point ≃L[ℝ] Point :=
  (pointCoordinates.trans ((cellLinear side cell).trans pointCoordinates.symm)).toContinuousLinearEquiv

theorem cellChart_abs_det (side : Side) (cell : Cell) :
    |(cellChart side cell).toContinuousLinearMap.det| = absDet side cell := by
  rw [absDet_eq_matrix_det]
  congr 1
  change LinearMap.det (pointCoordinates.symm.toLinearMap ∘ₗ
    (cellLinear side cell).toLinearMap ∘ₗ pointCoordinates.toLinearMap) = (cellMatrix side cell).det
  calc
    _ = (cellLinear side cell).toLinearMap.det := by
      simpa only [LinearEquiv.symm_symm] using
        LinearMap.det_conj (cellLinear side cell).toLinearMap pointCoordinates.symm
    _ = _ := LinearMap.det_toLin' (cellMatrix side cell)

private def cellOffset (side : Side) (cell : Cell) : Point :=
  pointCoordinates.symm (cellPoint side cell 0)

/-- The physical tetrahedron is the affine image of the closed reference simplex. -/
def physicalCell (side : Side) (cell : Cell) : Set Point :=
  (fun p => cellChart side cell p + cellOffset side cell) '' reference

def physicalField (side : Side) (cell : Cell) (e : Circulation) (q : Point) : Vec :=
  interpolate (fieldVertex side cell e) ((cellChart side cell).symm (q - cellOffset side cell))

def physicalCurl (side : Side) (cell : Cell) (e : Circulation) : Point → Vec :=
  fun _ => WithLp.toLp 2 (curlVector side cell e)

private theorem physicalField_pullback (side : Side) (cell : Cell) (e : Circulation) (p : Point) :
    physicalField side cell e (cellChart side cell p + cellOffset side cell) =
      (cellReconstruction side cell e).field p := by
  simp [physicalField, cellReconstruction, referenceCell]

/-- The exact chart weights give the finite Lebesgue integrals on each physical tetrahedron. -/
theorem physicalCell_integrals (side : Side) (cell : Cell) (e : Circulation) :
    ReconstructionIntegrals (MeasureTheory.volume.restrict (physicalCell side cell)) 1
      (physicalField side cell e) (physicalCurl side cell e)
      ((cellReconstruction side cell e).energy 1) (cellReconstruction side cell e).moment := by
  have compact : IsCompact (physicalCell side cell) :=
    reference_compact.image ((cellChart side cell).continuous.add continuous_const)
  have fieldContinuous : Continuous (physicalField side cell e) :=
    (continuous_interpolate _).comp ((cellChart side cell).symm.continuous.comp (continuous_id.sub continuous_const))
  have curlContinuous : Continuous (fun p => ‖physicalCurl side cell e p‖ ^ 2) := by
    unfold physicalCurl
    exact continuous_const
  refine ⟨⟨(fieldContinuous.norm.pow 2).continuousOn.integrableOn_compact compact,
    curlContinuous.continuousOn.integrableOn_compact compact,
    (fieldContinuous.norm.pow 6).continuousOn.integrableOn_compact compact⟩, ?_, ?_⟩
  · simp only [MaskedPairing.graphEnergy, MaskedPairing.volumeEnergy, CellReconstruction.energy,
      physicalCell, affine_image_integral, cellChart_abs_det, physicalField_pullback,
      physicalCurl, cellReconstruction, referenceCell]
  · simp only [CellReconstruction.moment, sixthMoment, physicalCell, affine_image_integral,
      cellChart_abs_det, physicalField_pullback]

/-- The bilinear mass of the physical fields agrees with the mass used for admission. -/
theorem physicalCell_mass_pair (side : Side) (cell : Cell) (e f : Circulation) :
    (∫ p in physicalCell side cell, ⟪physicalField side cell e p, physicalField side cell f p⟫_ℝ) =
      cellMass side cell e f := by
  simp only [physicalCell, affine_image_integral, cellChart_abs_det, physicalField_pullback,
    cellReconstruction, referenceCell]
  rw [reference_inner _ (absDet_pos side cell).le]
  simp only [cellMass, vertexMassGram, AsymmetricTetrahedralGeometry.volume, pointDot, Finset.sum_apply]
  ring

theorem admitted_iff_physical_mass (e : Circulation) :
    Admitted e ↔ ∀ g : Side, (∑ side : Side, ∑ cell : Cell, ∫ p in physicalCell side cell,
      ⟪physicalField side cell (gradientCirculation g) p, physicalField side cell e p⟫_ℝ) = 0 := by
  simp only [Admitted, massPair, physicalCell_mass_pair]

/-- The tagged graph bound is a bound on the sum of physical cell Lebesgue moments. -/
theorem graph_bound_on_physical_cells (e : Circulation) :
    (∑ side : Side, ∑ cell : Cell, sixthMoment (MeasureTheory.volume.restrict (physicalCell side cell))
        (physicalField side cell e)) ≤
      (K : ℝ) * (∑ side : Side, ∑ cell : Cell,
        MaskedPairing.graphEnergy (MeasureTheory.volume.restrict (physicalCell side cell)) 1
          (physicalField side cell e) (physicalCurl side cell e)) ^ 3 := by
  simp_rw [(physicalCell_integrals _ _ e).moment_agrees, (physicalCell_integrals _ _ e).energy_agrees]
  have bound := graph_bound_on_mesh e
  rw [(mesh_integrals e).moment_agrees, (mesh_integrals e).energy_agrees] at bound
  simpa only [patch_moment_eq_sum, patch_energy_eq_sum, Fin.sum_univ_two] using bound

/-- The same admitted ray satisfies the graph bound and has a negative left residual
when its transfer is zero. -/
theorem admitted_ray_certificate : Admitted ray ∧
    sixthMoment meshMeasure (meshField ray) ≤
      (K : ℝ) * MaskedPairing.graphEnergy meshMeasure 1 (meshField ray) (meshCurl ray) ^ 3 ∧
    (patch 0).residual (K : ℝ) ray (traceCoordinates ray) < 0 := by
  refine ⟨ray_admitted, graph_bound_on_mesh ray, physicalThinPair.zero_transfer_fails_on_ray ray _ ?_ ?_ ?_⟩
  · simp [traceCoordinates, ray]
  · simp only [patch, Patch.ofCells, withTrace_trace, cell_energy_eq]
    rw [upper_ray_remainder_energy]
    norm_num [upperRayRemainderEnergy]
  · simp only [patch, Patch.ofCells, CellReconstruction.moment, sixthMoment]
    exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _

end

end Max.AsymmetricTetrahedralPhysical
