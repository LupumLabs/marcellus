import Max.Frontiers.ComplementSixthMoment
import Max.Remeshing.SymmetricTetrahedralReplay
import Max.Remeshing.TetrahedronMoments
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Lebesgue integration of the registered tetrahedral reconstruction. -/

namespace Max.SymmetricTetrahedralVolume

open MeasureTheory Set Matrix SymmetricTetrahedralAssembly
open scoped BigOperators

set_option autoImplicit false

noncomputable section

abbrev Cartesian := TetrahedronMoments.Point

/-- Cartesian coordinates in the product convention of the volume measure. -/
def coordinates : Cartesian ≃ₗ[ℝ] Point where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv _ := rfl
  right_inv v := by ext k; fin_cases k <;> rfl
  map_add' p q := by ext k; fin_cases k <;> rfl
  map_smul' a p := by ext k; fin_cases k <;> rfl

private def cellMatrix (i : Fin 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun k j => vertex (corner i j) k

private theorem det_cellMatrix (i : Fin 4) : (cellMatrix i).det = -4 := reference_det i

private def cellLinear (i : Fin 4) : Point ≃ₗ[ℝ] Point :=
  letI := Matrix.invertibleOfIsUnitDet (cellMatrix i) (by rw [det_cellMatrix]; norm_num)
  (cellMatrix i).toLinearEquiv' inferInstance

private theorem cellLinear_map (i : Fin 4) :
    (cellLinear i).toLinearMap = Matrix.toLin' (cellMatrix i) := rfl

/-- The vertex at the origin maps to itself. The columns give the three outer corners. -/
def cellChart (i : Fin 4) : Cartesian ≃L[ℝ] Cartesian :=
  (coordinates.trans ((cellLinear i).trans coordinates.symm)).toContinuousLinearEquiv

theorem cellChart_det (i : Fin 4) : (cellChart i).toContinuousLinearMap.det = -4 := by
  change LinearMap.det
    (coordinates.symm.toLinearMap ∘ₗ (cellLinear i).toLinearMap ∘ₗ coordinates.toLinearMap) = -4
  calc
    _ = (cellLinear i).toLinearMap.det := by
      simpa only [LinearEquiv.symm_symm] using
        LinearMap.det_conj (cellLinear i).toLinearMap coordinates.symm
    _ = -4 := by rw [cellLinear_map, LinearMap.det_toLin', det_cellMatrix]

private theorem cellChart_referencePoint (i : Fin 4) (p : Cartesian) :
    coordinates (cellChart i p) = referencePoint i (TetrahedronMoments.barycentric p) := by
  change coordinates (coordinates.symm (cellLinear i (coordinates p))) = _
  rw [LinearEquiv.apply_symm_apply]
  change (cellLinear i).toLinearMap (coordinates p) = _
  rw [cellLinear_map]
  ext k
  simp [Matrix.toLin'_apply, mulVec, dotProduct, Fin.sum_univ_three, cellMatrix, coordinates,
    referencePoint, TetrahedronMoments.barycentric, Matrix.cons_val]
  ring

/-- The cell is the image of the closed reference simplex. -/
def registeredCell (i : Fin 4) : Set Cartesian := cellChart i '' TetrahedronMoments.reference

private theorem barycentric_sum (p : Cartesian) :
    TetrahedronMoments.barycentric p 0 + TetrahedronMoments.barycentric p 1 +
        TetrahedronMoments.barycentric p 2 + TetrahedronMoments.barycentric p 3 = 1 := by
  change (1 - p.1 - p.2.1 - p.2.2) + p.1 + p.2.1 + p.2.2 = 1
  ring

private theorem mem_cell_chart (i : Fin 4) (p : Cartesian) :
    coordinates (cellChart i p) ∈ cell i ↔ p ∈ TetrahedronMoments.reference := by
  let q := coordinates (cellChart i p)
  have weights := reference_weights i (TetrahedronMoments.barycentric p) (barycentric_sum p)
  rw [← cellChart_referencePoint] at weights
  change centreWeight i q = 1 - p.1 - p.2.1 - p.2.2 ∧
    edgeWeight i (corner i 0) q = p.1 ∧ edgeWeight i (corner i 1) q = p.2.1 ∧
      edgeWeight i (corner i 2) q = p.2.2 at weights
  rcases weights with ⟨centre, first, second, third⟩
  have centreOuter : centreWeight i q = 4 * outerWeight i q := by
    unfold centreWeight outerWeight
    ring
  simp only [edgeWeight_eq_difference] at first second third
  change (0 ≤ outerWeight i q ∧ ∀ j, outerWeight i q ≤ outerWeight j q) ↔
    0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 ≤ 1
  constructor
  · rintro ⟨nonneg, least⟩
    refine ⟨?_, ?_, ?_, by linarith⟩
    · linarith only [first, least (corner i 0)]
    · linarith only [second, least (corner i 1)]
    · linarith only [third, least (corner i 2)]
  · rintro ⟨hx, hy, hz, hsum⟩
    refine ⟨by linarith, ?_⟩
    intro j
    by_cases same : j = i
    · simp [same]
    · obtain ⟨k, rfl⟩ := (corner_inventory i j).mpr same
      fin_cases k
      · change outerWeight i q ≤ outerWeight (corner i 0) q
        linarith only [first, hx]
      · change outerWeight i q ≤ outerWeight (corner i 1) q
        linarith only [second, hy]
      · change outerWeight i q ≤ outerWeight (corner i 2) q
        linarith only [third, hz]

theorem registeredCell_eq (i : Fin 4) : registeredCell i = coordinates ⁻¹' cell i := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (mem_cell_chart i p).mpr hp
  · intro hq
    refine ⟨(cellChart i).symm q, (mem_cell_chart i _).mp ?_, (cellChart i).apply_symm_apply q⟩
    simpa only [ContinuousLinearEquiv.apply_symm_apply, mem_preimage] using hq

/-- The four chart images cover the outer tetrahedron. -/
theorem registeredCell_cover : (⋃ i, registeredCell i) = coordinates ⁻¹' outerTetrahedron := by
  ext q
  simp only [mem_iUnion, registeredCell_eq, mem_preimage, cell_cover]

theorem registeredCell_compact (i : Fin 4) : IsCompact (registeredCell i) :=
  TetrahedronMoments.reference_compact.image (cellChart i).continuous

private def overlapNormal (i j : Fin 4) : Cartesian →ₗ[ℝ] ℝ where
  toFun q := dot (coordinates q) (vertex i) - dot (coordinates q) (vertex j)
  map_add' q r := by rw [map_add]; simp [dot, Pi.add_apply]; ring
  map_smul' a q := by rw [map_smul]; simp [dot, Pi.smul_apply, smul_eq_mul]; ring

/-- Cell interiors are disjoint for volume integration, including shared faces. -/
theorem registeredCell_aedisjoint :
    Pairwise (fun i j => AEDisjoint (volume : Measure Cartesian) (registeredCell i) (registeredCell j)) := by
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  letI : (volume : Measure Cartesian).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  intro i j different
  have proper : LinearMap.ker (overlapNormal i j) ≠ ⊤ := by
    rw [ne_eq, LinearMap.ker_eq_top]
    intro zero
    have test := LinearMap.congr_fun zero (coordinates.symm (vertex i))
    change dot (coordinates (coordinates.symm (vertex i))) (vertex i) -
      dot (coordinates (coordinates.symm (vertex i))) (vertex j) = 0 at test
    rw [LinearEquiv.apply_symm_apply, vertex_dot, vertex_dot, if_pos rfl, if_neg different] at test
    norm_num at test
  change volume (registeredCell i ∩ registeredCell j) = 0
  refine measure_mono_null ?_ (Measure.addHaar_submodule volume _ proper)
  rintro q ⟨hi, hj⟩
  rw [registeredCell_eq, mem_preimage] at hi hj
  have same := cell_overlap i j hi hj
  simp only [outerWeight] at same
  change dot (coordinates q) (vertex i) - dot (coordinates q) (vertex j) = 0
  linarith only [same]

/-- Integrating any reconstruction defined almost everywhere by continuous cell pieces. -/
theorem integral_over_mesh {f : Cartesian → ℝ} {pieces : Fin 4 → Cartesian → ℝ}
    (continuous : ∀ i, Continuous (pieces i))
    (agrees : ∀ i, f =ᵐ[volume.restrict (registeredCell i)] pieces i) :
    IntegrableOn f (coordinates ⁻¹' outerTetrahedron) ∧
      (∫ q in coordinates ⁻¹' outerTetrahedron, f q) = ∑ i, ∫ q in registeredCell i, pieces i q := by
  rw [← registeredCell_cover]
  have integrable : IntegrableOn f (⋃ i, registeredCell i) :=
    integrableOn_finite_iUnion.mpr fun i =>
      ((continuous i).continuousOn.integrableOn_compact (registeredCell_compact i)).congr (agrees i).symm
  refine ⟨integrable, ?_⟩
  rw [integral_iUnion_ae (fun i => (registeredCell_compact i).measurableSet.nullMeasurableSet)
    registeredCell_aedisjoint integrable, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => integral_congr_ae (agrees i)

/-- Exact integration of a polynomial in the registered barycentric coordinates. -/
theorem integral_cell (i : Fin 4) (f : Cartesian → ℝ) (P : CellPolynomial)
    (pullback : ∀ p ∈ TetrahedronMoments.reference,
      f (cellChart i p) = MvPolynomial.eval (TetrahedronMoments.barycentric p) P) :
    (∫ q in registeredCell i, f q) = cellIntegral P := by
  calc
    _ = 4 * (∫ p in TetrahedronMoments.reference, f (cellChart i p)) := by
      simpa only [registeredCell, add_zero, cellChart_det, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        using TetrahedronMoments.integral_affine_image (cellChart i) 0 f
    _ = 4 * (∫ p in TetrahedronMoments.reference, MvPolynomial.eval (TetrahedronMoments.barycentric p) P) :=
      congrArg (4 * ·) (setIntegral_congr_fun TetrahedronMoments.reference_measurable pullback)
    _ = _ := by
      rw [TetrahedronMoments.integral_polynomial, cellIntegral]
      let coeffs : (Fin 4 →₀ ℕ) →₀ ℝ := P
      change 4 * Finsupp.linearCombination ℝ TetrahedronMoments.referenceMoment coeffs =
        Finsupp.linearCombination ℝ (fun a => factorialMoment (a 0) (a 1) (a 2) (a 3)) coeffs
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [smul_eq_mul, TetrahedronMoments.referenceMoment, factorialMoment]
      ring

theorem field_component_pullback (i : Fin 4) (e : Edges) (k : Fin 3) (p : Cartesian) :
    physicalField i e (coordinates (cellChart i p)) k =
      MvPolynomial.eval (TetrahedronMoments.barycentric p) (fieldPolynomial i e k) := by
  rw [cellChart_referencePoint, fieldPolynomial_eval i e k _ (barycentric_sum p)]

theorem registeredCell_volume (i : Fin 4) : (volume : Measure Cartesian).real (registeredCell i) = 2 / 3 := by
  simpa [setIntegral_const, cellIntegral_one] using integral_cell i (fun _ => 1) 1 (by simp)

private theorem integral_cell_mass (i : Fin 4) (e f : Edges) :
    (∫ q in registeredCell i, dot (physicalField i e (coordinates q)) (physicalField i f (coordinates q))) =
      ∑ k, cellIntegral (fieldPolynomial i e k * fieldPolynomial i f k) := by
  rw [← map_sum]
  apply integral_cell
  intro p _
  simp [dot, Fin.sum_univ_three, field_component_pullback]

/-- The physical mass form sums the Lebesgue integrals of fields in the same global coordinates. -/
theorem massForm_eq_integrals (e f : Edges) :
    massForm e f = ∑ i, ∫ q in registeredCell i,
      dot (physicalField i e (coordinates q)) (physicalField i f (coordinates q)) := by
  simp only [massForm, integral_cell_mass]

theorem curlForm_eq_integrals (e f : Edges) :
    curlForm e f = ∑ i, ∫ _ in registeredCell i, dot (physicalCurl i e) (physicalCurl i f) := by
  unfold curlForm
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm, ← smul_eq_mul, ← map_smul]
  symm
  apply integral_cell
  intro p _
  simp

/-- The physical sixth moment is the cube of the squared Euclidean field norm. -/
theorem sixthMoment_eq_integrals (e : Edges) :
    sixthMoment e = ∑ i, ∫ q in registeredCell i,
      (dot (physicalField i e (coordinates q)) (physicalField i e (coordinates q))) ^ 3 := by
  unfold sixthMoment
  apply Finset.sum_congr rfl
  intro i _
  symm
  apply integral_cell
  intro p _
  simp [dot, Fin.sum_univ_three, field_component_pullback, pow_two]

/-- The checked Gram bound on all modes, expressed as Lebesgue integrals on the mesh. -/
theorem sharp_bound_on_mesh (e : Edges) (admitted : complementary e) :
    (∑ i, ∫ q in registeredCell i,
      (dot (physicalField i e (coordinates q)) (physicalField i e (coordinates q))) ^ 3) ≤
      (53225 / 57243648) *
        ((∑ i, ∫ q in registeredCell i, dot (physicalField i e (coordinates q)) (physicalField i e (coordinates q))) +
         ∑ i, ∫ _ in registeredCell i, dot (physicalCurl i e) (physicalCurl i e)) ^ 3 := by
  simpa only [sixthMoment_eq_integrals, graphEnergy, one_pow, one_mul, massForm_eq_integrals, curlForm_eq_integrals]
    using SymmetricTetrahedralReplay.sharp_bound_of_checked_gram e admitted

/-- The captured Gram and cube checks certify the registered first cell at fraction `1/12`. -/
theorem firstCell_reuse_bound (e : Edges) (admitted : complementary e) :
    (∫ q in registeredCell 0, dot (physicalField 0 e (coordinates q)) (physicalField 0 e (coordinates q))) ≤
      (1 / 12) * graphEnergy 1 e := by
  let density (i : Fin 4) (q : Cartesian) : ℝ :=
    dot (physicalField i e (coordinates q)) (physicalField i e (coordinates q))
  let μ : Measure Cartesian := volume.restrict (registeredCell 0)
  letI : IsFiniteMeasure μ := ⟨by
    simpa only [μ, Measure.restrict_apply_univ] using (registeredCell_compact 0).measure_lt_top (μ := volume)⟩
  have coordinateContinuous (k : Fin 3) : Continuous (fun q : Cartesian => coordinates q k) := by
    fin_cases k
    · exact continuous_fst
    · exact continuous_snd.fst
    · exact continuous_snd.snd
  have densityContinuous : Continuous (density 0) := by
    simp only [density, dot, physicalField, centreWeight]
    fun_prop
  have densityNonnegative (i : Fin 4) (q : Cartesian) : 0 ≤ density i q := by
    simp only [density, dot, ← pow_two]
    positivity
  have volumeBound : μ.real univ ≤ (2 / 3 : ℝ) := by
    change (volume.restrict (registeredCell 0)).real univ ≤ _
    rw [measureReal_restrict_apply_univ, registeredCell_volume]
  have energyNonnegative : 0 ≤ graphEnergy 1 e := by
    rw [← chart_full admitted, graphEnergy_chart]
    positivity
  have momentBound : (∫ q, density 0 q ^ 3 ∂μ) ≤ (53225 / 57243648) * graphEnergy 1 e ^ 3 := calc
    _ ≤ ∑ i, ∫ q in registeredCell i, density i q ^ 3 :=
      Finset.single_le_sum (f := fun i => ∫ q in registeredCell i, density i q ^ 3)
        (fun i _ => integral_nonneg fun q => pow_nonneg (densityNonnegative i q) 3)
        (Finset.mem_univ (0 : Fin 4))
    _ = sixthMoment e := (sixthMoment_eq_integrals e).symm
    _ ≤ _ := SymmetricTetrahedralReplay.sharp_bound_of_checked_gram e admitted
  have budget : (2 / 3 : ℝ) ^ 2 * (∫ q, density 0 q ^ 3 ∂μ) ≤
      ((1 / 12) * graphEnergy 1 e) ^ 3 := calc
    _ ≤ (2 / 3 : ℝ) ^ 2 * ((53225 / 57243648) * graphEnergy 1 e ^ 3) :=
      mul_le_mul_of_nonneg_left momentBound (sq_nonneg _)
    _ = ((53225 / 57243648) * (2 / 3) ^ 2) * graphEnergy 1 e ^ 3 := by ring
    _ ≤ (1 / 12) ^ 3 * graphEnergy 1 e ^ 3 :=
      mul_le_mul_of_nonneg_right SymmetricTetrahedralReplay.reuse_cube_bound (pow_nonneg energyNonnegative _)
    _ = _ := (mul_pow ..).symm
  exact ComplementSixthMoment.integral_le_of_cube_check
    (Filter.Eventually.of_forall (densityNonnegative 0))
    (densityContinuous.continuousOn.integrableOn_compact (registeredCell_compact 0))
    ((densityContinuous.pow 3).continuousOn.integrableOn_compact (registeredCell_compact 0))
    volumeBound (mul_nonneg (by norm_num) energyNonnegative) budget

/-- A direct check on the first cell can use the smaller factor `5/176`. -/
theorem firstCell_direct_bound (e : Edges) (admitted : complementary e) :
    (∫ q in registeredCell 0, dot (physicalField 0 e (coordinates q)) (physicalField 0 e (coordinates q))) ≤
      (5 / 176) * graphEnergy 1 e := by
  rw [← chart_full admitted]
  generalize chartCoordinates e 0 = x, chartCoordinates e 1 = y, chartCoordinates e 2 = z
  rw [integral_cell_mass, graphEnergy_chart]
  simp only [← pow_two, firstCell_mass_chart]
  nlinarith only [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

end

end Max.SymmetricTetrahedralVolume

/-- info: 'Max.SymmetricTetrahedralVolume.sharp_bound_on_mesh' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SymmetricTetrahedralVolume.sharp_bound_on_mesh

/-- info: 'Max.SymmetricTetrahedralVolume.firstCell_reuse_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SymmetricTetrahedralVolume.firstCell_reuse_bound
