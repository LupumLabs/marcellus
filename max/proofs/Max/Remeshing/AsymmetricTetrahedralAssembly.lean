import Max.Remeshing.AsymmetricTetrahedralPartition
import Max.Remeshing.AsymmetricTetrahedralConformity

/-! Lebesgue integration of the assembled asymmetric Whitney field on the physical cell union. -/

namespace Max.AsymmetricTetrahedralAssembly

open MeasureTheory TetrahedronMoments TraceRegionTransfer
open AsymmetricTetrahedralGeometry AsymmetricTetrahedralPhysical AsymmetricTetrahedralPartition
open AsymmetricTetrahedralConformity
open AsymmetricTetrahedralTransfer (K)
open scoped BigOperators InnerProductSpace

set_option autoImplicit false

noncomputable section

def physicalDomain : Set Point := ⋃ a : CellTag, physicalCell a.1 a.2

def physicalMeasure : Measure Point := MeasureTheory.volume.restrict physicalDomain

def cellMeasure (a : CellTag) : Measure Point := MeasureTheory.volume.restrict (physicalCell a.1 a.2)

theorem physicalMeasure_partition : physicalMeasure = ∑ a : CellTag, cellMeasure a := by
  unfold physicalMeasure physicalDomain cellMeasure
  rw [Measure.restrict_iUnion_ae physicalCells_aedisjoint
    (fun a => (physicalCell_measurable a.1 a.2).nullMeasurableSet), Measure.sum_fintype]

private abbrev tagIndex : CellTag ≃ Fin 12 := finProdFinEquiv

private def coveringIndices (p : Point) : Finset (Fin 12) := by
  classical
  exact Finset.univ.filter fun i => p ∈ physicalCell (tagIndex.symm i).1 (tagIndex.symm i).2

private theorem coveringIndices_nonempty (p : Point) (hp : p ∈ physicalDomain) :
    (coveringIndices p).Nonempty := by
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hp
  exact ⟨tagIndex a, by simpa [coveringIndices] using ha⟩

/-- At a point shared by several cells, use the first cell in the registered order. -/
def coveringTag (p : Point) (hp : p ∈ physicalDomain) : CellTag :=
  tagIndex.symm ((coveringIndices p).min' (coveringIndices_nonempty p hp))

private theorem coveringTag_mem (p : Point) (hp : p ∈ physicalDomain) :
    p ∈ physicalCell (coveringTag p hp).1 (coveringTag p hp).2 := by
  simpa [coveringTag, coveringIndices] using
    (coveringIndices p).min'_mem (coveringIndices_nonempty p hp)

private theorem coveringTag_ae (a : CellTag) :
    ∀ᵐ p ∂cellMeasure a, ∃ h : p ∈ physicalDomain, coveringTag p h = a := by
  have unique : ∀ᵐ p ∂cellMeasure a, ∀ b : CellTag, p ∈ physicalCell b.1 b.2 → b = a := by
    apply ae_all_iff.mpr
    intro b
    by_cases eq : b = a
    · exact ae_of_all _ fun _ _ => eq
    have null : (cellMeasure a) (physicalCell b.1 b.2) = 0 := by
      rw [cellMeasure, Measure.restrict_apply (physicalCell_measurable b.1 b.2)]
      exact (physicalCells_aedisjoint eq).eq
    exact (measure_eq_zero_iff_ae_notMem.mp null).mono fun _ hn hm => (hn hm).elim
  have inside : ∀ᵐ p ∂cellMeasure a, p ∈ physicalCell a.1 a.2 :=
    ae_restrict_mem (physicalCell_measurable a.1 a.2)
  filter_upwards [inside, unique] with p hcell hu
  have hp : p ∈ physicalDomain := Set.mem_iUnion.mpr ⟨a, hcell⟩
  exact ⟨hp, hu _ (coveringTag_mem p hp)⟩

private def assemble (piece : CellTag → Point → Vec) (p : Point) : Vec := by
  classical
  exact if hp : p ∈ physicalDomain then piece (coveringTag p hp) p else 0

def assembledField (e : Circulation) : Point → Vec := assemble (fun a => physicalField a.1 a.2 e)

/-- The cellwise curl on the union, extended by zero off the physical domain. -/
def assembledCurl (e : Circulation) : Point → Vec := assemble (fun a => physicalCurl a.1 a.2 e)

private theorem assemble_agrees (piece : CellTag → Point → Vec) (a : CellTag) :
    assemble piece =ᵐ[cellMeasure a] piece a := by
  filter_upwards [coveringTag_ae a] with p hp
  obtain ⟨hp, ht⟩ := hp
  simp [assemble, hp, ht]

theorem assembledField_agrees (e : Circulation) (a : CellTag) :
    assembledField e =ᵐ[cellMeasure a] physicalField a.1 a.2 e := assemble_agrees _ a

theorem assembledCurl_agrees (e : Circulation) (a : CellTag) :
    assembledCurl e =ᵐ[cellMeasure a] physicalCurl a.1 a.2 e := assemble_agrees _ a

/-- All three finite integrals refer to one field and one cellwise curl on the physical union. -/
theorem assembled_integrals (e : Circulation) :
    ReconstructionIntegrals physicalMeasure 1 (assembledField e) (assembledCurl e)
      (∑ a : CellTag, MaskedPairing.graphEnergy (cellMeasure a) 1 (physicalField a.1 a.2 e) (physicalCurl a.1 a.2 e))
      (∑ a : CellTag, sixthMoment (cellMeasure a) (physicalField a.1 a.2 e)) := by
  let pieces (a : CellTag) : CellReconstruction (cellMeasure a) Vec :=
    ⟨physicalField a.1 a.2 e, physicalCurl a.1 a.2 e, (physicalCell_integrals a.1 a.2 e).integrable⟩
  exact reconstruction_integrals cellMeasure physicalMeasure_partition 1 pieces
    (assembledField_agrees e) (assembledCurl_agrees e)

/-- The trace transfer gives a graph-energy bound on the actual Lebesgue measure of the union. -/
theorem graph_bound_on_domain (e : Circulation) :
    sixthMoment physicalMeasure (assembledField e) ≤
      (K : ℝ) * MaskedPairing.graphEnergy physicalMeasure 1 (assembledField e) (assembledCurl e) ^ 3 := by
  rw [(assembled_integrals e).energy_agrees, (assembled_integrals e).moment_agrees]
  simpa only [Fintype.sum_prod_type, cellMeasure] using graph_bound_on_physical_cells e

/-- The mass pairing of the assembled fields is the same real bilinear form used for admission. -/
theorem assembled_mass_pair (e f : Circulation) :
    (∫ p, ⟪assembledField e p, assembledField f p⟫_ℝ ∂physicalMeasure) = massPair e f := by
  let density (p : Point) : ℝ := ⟪assembledField e p, assembledField f p⟫_ℝ
  have agrees (a : CellTag) : density =ᵐ[cellMeasure a]
      fun p => ⟪physicalField a.1 a.2 e p, physicalField a.1 a.2 f p⟫_ℝ := by
    filter_upwards [assembledField_agrees e a, assembledField_agrees f a] with p he hf
    simp only [density, he, hf]
  have integrable : IntegrableOn density (⋃ a : CellTag, physicalCell a.1 a.2) := by
    apply integrableOn_finite_iUnion.mpr
    intro a
    have compact : IsCompact (physicalCell a.1 a.2) :=
      reference_compact.image ((cellChart a.1 a.2).continuous.add continuous_const)
    have continuous : Continuous (fun p => ⟪physicalField a.1 a.2 e p, physicalField a.1 a.2 f p⟫_ℝ) :=
      (continuous_physicalField a.1 a.2 e).inner (continuous_physicalField a.1 a.2 f)
    exact (continuous.continuousOn.integrableOn_compact compact).congr (agrees a).symm
  calc
    _ = (∫ p in (⋃ a : CellTag, physicalCell a.1 a.2), density p) := rfl
    _ = ∑ a : CellTag, ∫ p in physicalCell a.1 a.2, density p := by
      simpa only [tsum_fintype] using
        integral_iUnion_ae (s := fun a : CellTag => physicalCell a.1 a.2)
          (fun a => (physicalCell_measurable a.1 a.2).nullMeasurableSet) physicalCells_aedisjoint integrable
    _ = ∑ a : CellTag, cellMass a.1 a.2 e f := Finset.sum_congr rfl fun a _ =>
      (integral_congr_ae (agrees a)).trans (physicalCell_mass_pair a.1 a.2 e f)
    _ = _ := Fintype.sum_prod_type _

theorem admitted_iff_assembled_mass (e : Circulation) :
    Admitted e ↔ ∀ g : Side,
      (∫ p, ⟪assembledField (gradientCirculation g) p, assembledField e p⟫_ℝ ∂physicalMeasure) = 0 := by
  simp only [Admitted, assembled_mass_pair]

/-- The representative on each cell has the indicated classical derivatives.
Its curl gives the assembled curl almost everywhere on that cell. -/
theorem assembled_cell_curl (e : Circulation) (a : CellTag) :
    assembledField e =ᵐ[cellMeasure a] physicalField a.1 a.2 e ∧
    (∀ (p : Point) (j k : Fin 3), HasDerivAt
      (fun t : ℝ => physicalField a.1 a.2 e (p + t • coordinatePoint (Pi.single j 1)) k)
      (fieldPartial a.1 a.2 e j k) 0) ∧
    (∀ᵐ p ∂cellMeasure a, WithLp.ofLp (assembledCurl e p) = curlFromPartials a.1 a.2 e) :=
  ⟨assembledField_agrees e a, physicalField_derivative a.1 a.2 e,
    (assembledCurl_agrees e a).mono fun p hp => by rw [hp, physicalCurl_eq_partials]⟩

/-- The tangential evaluation of a cell representative in a face direction. -/
def faceTrace (e : Circulation) (a : CellTag) (face : Fin 3 → Vertex) (w d : Fin 3 → ℝ) : ℝ :=
  pointDot (faceVector face d) (WithLp.ofLp (physicalField a.1 a.2 e (coordinatePoint (faceVector face w))))

/-- The two volume representatives of the assembled field agree tangentially on a common face. -/
theorem assembled_common_face_trace (e : Circulation) (a b : CellTag) (face : Fin 3 → Vertex)
    (aslots bslots : Fin 3 → Corner) (ha : ∀ i, cellCorner a.1 a.2 (aslots i) = face i)
    (hb : ∀ i, cellCorner b.1 b.2 (bslots i) = face i) (w d : Fin 3 → ℝ)
    (hw : ∑ i, w i = 1) (hd : ∑ i, d i = 0) :
    assembledField e =ᵐ[cellMeasure a] physicalField a.1 a.2 e ∧
    assembledField e =ᵐ[cellMeasure b] physicalField b.1 b.2 e ∧
    faceTrace e a face w d = faceTrace e b face w d :=
  ⟨assembledField_agrees e a, assembledField_agrees e b,
    common_face_trace a.1 b.1 a.2 b.2 e face aslots bslots ha hb w d hw hd⟩

/-- The volume representative of the assembled field has zero tangential trace on a boundary face. -/
theorem assembled_boundary_face_trace (e : Circulation) (a : CellTag) (face : Fin 3 → Vertex)
    (slots : Fin 3 → Corner) (fits : ∀ i, cellCorner a.1 a.2 (slots i) = face i)
    (boundary : isBoundaryFace face) (w d : Fin 3 → ℝ) (hw : ∑ i, w i = 1) (hd : ∑ i, d i = 0) :
    assembledField e =ᵐ[cellMeasure a] physicalField a.1 a.2 e ∧ faceTrace e a face w d = 0 :=
  ⟨assembledField_agrees e a, boundary_face_trace a.1 a.2 e face slots fits boundary w d hw hd⟩

/-- The assembled bound and the failure of zero transfer hold on the same admitted ray. -/
theorem assembled_ray_certificate : Admitted ray ∧
    sixthMoment physicalMeasure (assembledField ray) ≤
      (K : ℝ) * MaskedPairing.graphEnergy physicalMeasure 1 (assembledField ray) (assembledCurl ray) ^ 3 ∧
    (patch 0).residual (K : ℝ) ray (traceCoordinates ray) < 0 :=
  ⟨admitted_ray_certificate.1, graph_bound_on_domain ray, admitted_ray_certificate.2.2⟩

end

end Max.AsymmetricTetrahedralAssembly
