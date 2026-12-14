import Max.Remeshing.AsymmetricTetrahedralAssembly
import Max.Remeshing.AsymmetricTetrahedralFacets
import Max.Remeshing.TetrahedronGreen
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The distributional curl of the zero-extended asymmetric Whitney reconstruction. -/

namespace Max.AsymmetricTetrahedralWeakCurl

open MeasureTheory TetrahedronMoments TraceRegionTransfer
open AsymmetricTetrahedralGeometry AsymmetricTetrahedralPhysical AsymmetricTetrahedralPartition
open AsymmetricTetrahedralAssembly AsymmetricTetrahedralConformity
open AsymmetricTetrahedralFacets TetrahedronGreen
open AsymmetricTetrahedralTransfer (K)
open scoped BigOperators

set_option autoImplicit false

noncomputable section

private def axis (i : Fin 3) : Point := coordinatePoint (Pi.single i 1)

/-- The Cartesian partial derivative of a scalar test function. -/
def scalarPartial (ψ : Point → ℝ) (i : Fin 3) (p : Point) : ℝ := fderiv ℝ ψ p (axis i)

/-- The ordered antisymmetric component associated with a Cartesian curl vector. -/
def curlComponent (a b : Fin 3) (v : Vec) : ℝ :=
  let c := WithLp.ofLp v
  (![![0, c 2, -c 1], ![-c 2, 0, c 0], ![c 1, -c 0, 0]] : Fin 3 → Fin 3 → ℝ) a b

private theorem curlComponent_zero (a b : Fin 3) : curlComponent a b 0 = 0 := by
  fin_cases a <;> fin_cases b <;> simp [curlComponent]

private theorem curlComponent_cell (tag : CellTag) (e : Circulation) (a b : Fin 3) (p : Point) :
    curlComponent a b (physicalCurl tag.1 tag.2 e p) =
      fieldPartial tag.1 tag.2 e a b - fieldPartial tag.1 tag.2 e b a := by
  simp only [curlComponent, physicalCurl_eq_partials]
  fin_cases a <;> fin_cases b <;> simp [curlFromPartials, Matrix.cons_val]

private theorem directional_derivative {f : Point → ℝ} (p v : Point) (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t : ℝ => f (p + t • v)) (fderiv ℝ f p v) 0 := by
  have line : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa only [id_eq, one_smul, zero_add] using
      HasDerivAt.fun_add (hasDerivAt_const (0 : ℝ) p) ((hasDerivAt_id (0 : ℝ)).smul_const v)
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) line (by simp)

private theorem smooth_component (tag : CellTag) (e : Circulation) (k : Fin 3) :
    ContDiff ℝ 1 (fun p => physicalField tag.1 tag.2 e p k) := by
  change ContDiff ℝ 1 (fun p : Point => (∑ i : Corner, barycentric ((cellChart tag.1 tag.2).symm
    (p - coordinatePoint (cellPoint tag.1 tag.2 0))) i • WithLp.toLp 2 (fieldVertex tag.1 tag.2 e i)).ofLp k)
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply ContDiff.sum
  intro i _
  have weight : ContDiff ℝ 1 (fun p => barycentric p i) := by
    fin_cases i <;> simp [barycentric] <;> fun_prop
  exact (weight.comp ((cellChart tag.1 tag.2).symm.contDiff.comp (contDiff_id.sub contDiff_const))).mul contDiff_const

private theorem product_partial (tag : CellTag) (e : Circulation) (k j : Fin 3)
    (ψ : Point → ℝ) (smooth : ContDiff ℝ 1 ψ) (p : Point) :
    scalarPartial (fun q => physicalField tag.1 tag.2 e q k * ψ q) j p =
      fieldPartial tag.1 tag.2 e j k * ψ p + physicalField tag.1 tag.2 e p k * scalarPartial ψ j p := by
  have test := directional_derivative p (axis j) (smooth.differentiable (by decide) p)
  have product := directional_derivative p (axis j)
    (((smooth_component tag e k).mul smooth).differentiable (by decide) p)
  have value := (physicalField_derivative tag.1 tag.2 e p j k).mul test
  simpa only [scalarPartial, zero_smul, add_zero, mul_comm] using product.unique value

private def weakTest (F : Point → Vec) (a b : Fin 3) (ψ : Point → ℝ) (p : Point) : ℝ :=
  F p a * scalarPartial ψ b p - F p b * scalarPartial ψ a p

private def curlTest (C : Point → Vec) (a b : Fin 3) (ψ : Point → ℝ) (p : Point) : ℝ :=
  curlComponent a b (C p) * ψ p

private theorem scalarPartial_continuous {ψ : Point → ℝ} (smooth : ContDiff ℝ 1 ψ) (j : Fin 3) :
    Continuous (scalarPartial ψ j) :=
  (smooth.continuous_fderiv (by decide)).clm_apply continuous_const

private theorem weakTest_continuous (tag : CellTag) (e : Circulation) (a b : Fin 3)
    (ψ : Point → ℝ) (smooth : ContDiff ℝ 1 ψ) : Continuous (weakTest (physicalField tag.1 tag.2 e) a b ψ) := by
  exact ((smooth_component tag e a).continuous.mul (scalarPartial_continuous smooth b)).sub
    ((smooth_component tag e b).continuous.mul (scalarPartial_continuous smooth a))

private theorem curlTest_continuous (tag : CellTag) (e : Circulation) (a b : Fin 3)
    (ψ : Point → ℝ) (smooth : ContDiff ℝ 1 ψ) : Continuous (curlTest (physicalCurl tag.1 tag.2 e) a b ψ) := by
  change Continuous (fun p => curlComponent a b (physicalCurl tag.1 tag.2 e p) * ψ p)
  simp_rw [curlComponent_cell tag e a b]
  exact continuous_const.mul smooth.continuous

private theorem cell_integrable (tag : CellTag) {f : Point → ℝ} (continuous : Continuous f) :
    Integrable f (cellMeasure tag) :=
  continuous.continuousOn.integrableOn_compact
    (reference_compact.image ((cellChart tag.1 tag.2).continuous.add continuous_const))

private theorem integral_on_cells (f : Point → ℝ) (pieces : CellTag → Point → ℝ)
    (continuous : ∀ tag, Continuous (pieces tag)) (agrees : ∀ tag, f =ᵐ[cellMeasure tag] pieces tag) :
    Integrable f physicalMeasure ∧ (∫ p, f p ∂physicalMeasure) = ∑ tag, ∫ p, pieces tag p ∂cellMeasure tag := by
  have allCells : ∀ tag ∈ Finset.univ, Integrable f (cellMeasure tag) := fun tag _ =>
    (cell_integrable tag (continuous tag)).congr (agrees tag).symm
  rw [physicalMeasure_partition]
  refine ⟨integrable_finsetSum_measure.mpr allCells, ?_⟩
  rw [integral_finsetSum_measure allCells]
  exact Finset.sum_congr rfl fun tag _ => integral_congr_ae (agrees tag)

private def faceWeights (q : FacePoint) : Fin 3 → ℝ := ![1 - q.1 - q.2, q.1, q.2]

private theorem faceWeights_sum (q : FacePoint) : ∑ j, faceWeights q j = 1 := by
  simp [Fin.sum_univ_three, faceWeights]
  ring

private theorem chart_facet (tag : CellTag) (i : Corner) (q : FacePoint) :
    physicalPoint tag.1 tag.2 (referenceFacet i q) = facetPoint (tag, i) (faceWeights q) := by
  calc
    _ = coordinatePoint (cartesianCoordinates (physicalPoint tag.1 tag.2 (referenceFacet i q))) := rfl
    _ = _ := by rw [physicalPoint_coordinates, facet_interpolation]; rfl

private theorem chart_normal (tag : CellTag) (i : Corner) (j : Fin 3) :
    weightDerivative i ((cellChart tag.1 tag.2).symm (axis j)) = barycentricGradient tag.1 tag.2 i j := by
  have difference (p : Point) : weightDerivative i p = barycentric p i - barycentric 0 i := by
    fin_cases i <;> simp [weightDerivative, barycentric]
    ring
  rw [difference, ← barycentricWeight_physicalPoint tag.1 tag.2 i ((cellChart tag.1 tag.2).symm (axis j)),
    ← barycentricWeight_physicalPoint tag.1 tag.2 i 0]
  simp only [physicalPoint, ContinuousLinearEquiv.apply_symm_apply, map_zero, zero_add]
  fin_cases j <;> simp [axis, asPoint, cartesianCoordinates, barycentricWeight, pointDot,
    Fin.sum_univ_three, Matrix.cons_val]

private theorem facet_chart_continuous (f : Facet) :
    Continuous (fun q : FacePoint => facetPoint f (faceWeights q)) := by
  obtain ⟨tag, i⟩ := f
  simp_rw [← chart_facet]
  have facet : Continuous (referenceFacet i) := by
    unfold referenceFacet
    fin_cases i <;> fun_prop
  exact ((cellChart tag.1 tag.2).continuous.comp facet).add continuous_const

private theorem cell_directional_integral (tag : CellTag) (j : Fin 3) (f : Point → ℝ)
    (smooth : ContDiff ℝ 1 f) :
    (∫ p, scalarPartial f j p ∂cellMeasure tag) = ∑ i : Corner, normal tag.1 tag.2 i j *
      ∫ q in faceReference, f (facetPoint (tag, i) (faceWeights q)) := by
  have green := affine_directional_integral (cellChart tag.1 tag.2)
    (coordinatePoint (cellPoint tag.1 tag.2 0)) (axis j) f smooth
  have domain_eq : physicalCell tag.1 tag.2 =
      (fun p => cellChart tag.1 tag.2 p + coordinatePoint (cellPoint tag.1 tag.2 0)) '' reference := rfl
  calc
    _ = ∑ i : Corner, (-absDet tag.1 tag.2 * weightDerivative i ((cellChart tag.1 tag.2).symm (axis j))) *
        ∫ q in faceReference, f (physicalPoint tag.1 tag.2 (referenceFacet i q)) := by
      simpa only [scalarPartial, cellMeasure, domain_eq, physicalPoint, cellChart_abs_det] using green
    _ = _ := by simp only [chart_normal, chart_facet, normal, Pi.smul_apply, smul_eq_mul]

private def weightedFlux (e : Circulation) (a b : Fin 3) (ψ : Point → ℝ) (f : Facet) (q : FacePoint) : ℝ :=
  ψ (facetPoint f (faceWeights q)) * facetFlux f e b a (faceWeights q)

private theorem cell_weak_difference (tag : CellTag) (e : Circulation) (a b : Fin 3)
    (ψ : Point → ℝ) (smooth : ContDiff ℝ 1 ψ) :
    (∫ p, weakTest (physicalField tag.1 tag.2 e) a b ψ p ∂cellMeasure tag) -
      (∫ p, curlTest (physicalCurl tag.1 tag.2 e) a b ψ p ∂cellMeasure tag) =
      ∑ i : Corner, ∫ q in faceReference, weightedFlux e a b ψ (tag, i) q := by
  let product (k : Fin 3) (p : Point) : ℝ := physicalField tag.1 tag.2 e p k * ψ p
  have product_smooth (k : Fin 3) : ContDiff ℝ 1 (product k) := (smooth_component tag e k).mul smooth
  have weakInt := cell_integrable tag (weakTest_continuous tag e a b ψ smooth)
  have curlInt := cell_integrable tag (curlTest_continuous tag e a b ψ smooth)
  calc
    _ = ∫ p, weakTest (physicalField tag.1 tag.2 e) a b ψ p -
        curlTest (physicalCurl tag.1 tag.2 e) a b ψ p ∂cellMeasure tag := (integral_sub weakInt curlInt).symm
    _ = ∫ p, scalarPartial (product a) b p - scalarPartial (product b) a p ∂cellMeasure tag := by
      apply integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [product, weakTest, curlTest, curlComponent_cell tag e a b, product_partial tag e _ _ ψ smooth]
      ring
    _ = _ := by
      rw [integral_sub (cell_integrable tag (scalarPartial_continuous (product_smooth a) b))
        (cell_integrable tag (scalarPartial_continuous (product_smooth b) a)),
        cell_directional_integral tag b _ (product_smooth a), cell_directional_integral tag a _ (product_smooth b),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have face_int (k : Fin 3) : IntegrableOn (fun q => product k (facetPoint (tag, i) (faceWeights q)))
          faceReference := faceReference_integrable ((product_smooth k).continuous.comp (facet_chart_continuous (tag, i)))
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub ((face_int a).const_mul _) ((face_int b).const_mul _)]
      apply integral_congr_ae (ae_of_all _ fun q => ?_)
      unfold weightedFlux facetFlux product
      ring

private theorem boundary_sum_zero (e : Circulation) (a b : Fin 3) (ψ : Point → ℝ)
    (continuous : Continuous ψ) : (∑ f : Facet, ∫ q in faceReference, weightedFlux e a b ψ f q) = 0 := by
  have integrable (f : Facet) : IntegrableOn (weightedFlux e a b ψ f) faceReference := by
    have field (j : Fin 3) := (smooth_component f.1 e j).continuous.comp (facet_chart_continuous f)
    exact faceReference_integrable ((continuous.comp (facet_chart_continuous f)).mul
      ((continuous_const.mul (field a)).sub (continuous_const.mul (field b))))
  rw [← integral_finsetSum _ (fun f _ => integrable f)]
  exact integral_eq_zero_of_ae (ae_of_all _ fun q => weighted_facet_sum_cancel e b a (faceWeights q) (faceWeights_sum q) ψ)

/-- Weak curl tested against each antisymmetric pair of Cartesian coordinates on the physical union. -/
theorem weak_curl_on_domain (e : Circulation) (a b : Fin 3) (ψ : Point → ℝ) (smooth : ContDiff ℝ 1 ψ) :
    (∫ p, assembledField e p a * scalarPartial ψ b p - assembledField e p b * scalarPartial ψ a p
      ∂physicalMeasure) = ∫ p, curlComponent a b (assembledCurl e p) * ψ p ∂physicalMeasure := by
  have left := integral_on_cells (weakTest (assembledField e) a b ψ)
    (fun tag => weakTest (physicalField tag.1 tag.2 e) a b ψ)
    (fun tag => weakTest_continuous tag e a b ψ smooth)
    (fun tag => (assembledField_agrees e tag).mono fun p hp => by simp only [weakTest, hp])
  have right := integral_on_cells (curlTest (assembledCurl e) a b ψ)
    (fun tag => curlTest (physicalCurl tag.1 tag.2 e) a b ψ)
    (fun tag => curlTest_continuous tag e a b ψ smooth)
    (fun tag => (assembledCurl_agrees e tag).mono fun p hp => by simp only [curlTest, hp])
  change (∫ p, weakTest (assembledField e) a b ψ p ∂physicalMeasure) =
    ∫ p, curlTest (assembledCurl e) a b ψ p ∂physicalMeasure
  apply sub_eq_zero.mp
  rw [left.2, right.2, ← Finset.sum_sub_distrib]
  simp_rw [cell_weak_difference _ e a b ψ smooth]
  rw [← Fintype.sum_prod_type (fun f : Facet => ∫ q in faceReference, weightedFlux e a b ψ f q)]
  exact boundary_sum_zero e a b ψ smooth.continuous

private theorem physicalDomain_measurable : MeasurableSet physicalDomain :=
  MeasurableSet.iUnion fun tag : CellTag => physicalCell_measurable tag.1 tag.2

private theorem indicator_eq_self {f : Point → ℝ} (offDomain : ∀ p ∉ physicalDomain, f p = 0) :
    physicalDomain.indicator f = f := by
  funext p
  by_cases hp : p ∈ physicalDomain <;> simp [hp, offDomain]

private theorem ambient_integral_eq (f : Point → ℝ) (offDomain : ∀ p ∉ physicalDomain, f p = 0) :
    (∫ p, f p) = ∫ p, f p ∂physicalMeasure := by
  rw [physicalMeasure, ← integral_indicator physicalDomain_measurable, indicator_eq_self offDomain]

private theorem ambient_integrable {f : Point → ℝ} (offDomain : ∀ p ∉ physicalDomain, f p = 0)
    (integrable : Integrable f physicalMeasure) : Integrable f (MeasureTheory.volume : Measure Point) := by
  rw [← indicator_eq_self offDomain, integrable_indicator_iff physicalDomain_measurable]
  exact integrable

private theorem assembledField_off_domain (e : Circulation) {p : Point} (hp : p ∉ physicalDomain) :
    assembledField e p = 0 := by
  classical
  change (if h : p ∈ physicalDomain then physicalField (coveringTag p h).1 (coveringTag p h).2 e p else 0) = 0
  simp [hp]

private theorem assembledCurl_off_domain (e : Circulation) {p : Point} (hp : p ∉ physicalDomain) :
    assembledCurl e p = 0 := by
  classical
  change (if h : p ∈ physicalDomain then physicalCurl (coveringTag p h).1 (coveringTag p h).2 e p else 0) = 0
  simp [hp]

/-- The zero extensions retain all three finite ambient Lebesgue integrals. -/
theorem ambient_reconstruction_integrable (e : Circulation) :
    ReconstructionIntegrable (MeasureTheory.volume : Measure Point) (assembledField e) (assembledCurl e) := by
  have integrable := (assembled_integrals e).integrable
  exact ⟨ambient_integrable (fun p hp => by simp [assembledField_off_domain e hp]) integrable.fieldSquare,
    ambient_integrable (fun p hp => by simp [assembledCurl_off_domain e hp]) integrable.curlSquare,
    ambient_integrable (fun p hp => by simp [assembledField_off_domain e hp]) integrable.fieldSixth⟩

/-- The zero-extended assembled curl has the distributional curl identity on ambient Lebesgue space. -/
theorem zeroExtended_weakCurl (e : Circulation) (a b : Fin 3) (ψ : Point → ℝ) (smooth : ContDiff ℝ 1 ψ) :
    (∫ p, assembledField e p a * scalarPartial ψ b p - assembledField e p b * scalarPartial ψ a p) =
      ∫ p, curlComponent a b (assembledCurl e p) * ψ p := by
  rw [ambient_integral_eq _ (fun p hp => by simp [assembledField_off_domain e hp]),
    ambient_integral_eq _ (fun p hp => by simp [assembledCurl_off_domain e hp, curlComponent_zero])]
  exact weak_curl_on_domain e a b ψ smooth

/-- The weak curl and ambient graph bound use the same zero-extended reconstruction. -/
theorem weakCurl_graph_certificate (e : Circulation) :
    ReconstructionIntegrable (MeasureTheory.volume : Measure Point) (assembledField e) (assembledCurl e) ∧
    (∀ (ψ : Point → ℝ), ContDiff ℝ 1 ψ → ∀ a b : Fin 3,
      (∫ p, assembledField e p a * scalarPartial ψ b p - assembledField e p b * scalarPartial ψ a p) =
        ∫ p, curlComponent a b (assembledCurl e p) * ψ p) ∧
    sixthMoment (MeasureTheory.volume : Measure Point) (assembledField e) ≤
      (K : ℝ) * MaskedPairing.graphEnergy MeasureTheory.volume 1 (assembledField e) (assembledCurl e) ^ 3 := by
  refine ⟨ambient_reconstruction_integrable e, fun ψ smooth a b => zeroExtended_weakCurl e a b ψ smooth, ?_⟩
  unfold sixthMoment MaskedPairing.graphEnergy MaskedPairing.volumeEnergy
  rw [ambient_integral_eq (fun p => ‖assembledField e p‖ ^ 6) (fun p hp => by simp [assembledField_off_domain e hp]),
    ambient_integral_eq (fun p => ‖assembledField e p‖ ^ 2) (fun p hp => by simp [assembledField_off_domain e hp]),
    ambient_integral_eq (fun p => ‖assembledCurl e p‖ ^ 2) (fun p hp => by simp [assembledCurl_off_domain e hp])]
  exact graph_bound_on_domain e

end

end Max.AsymmetricTetrahedralWeakCurl
