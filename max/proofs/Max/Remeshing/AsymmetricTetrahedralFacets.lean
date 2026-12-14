import Max.Remeshing.AsymmetricTetrahedralConformity

/-! The exact ordered facet attachments and oriented trace cancellation of the asymmetric tetrahedra. -/

namespace Max.AsymmetricTetrahedralFacets

open AsymmetricTetrahedralGeometry AsymmetricTetrahedralPhysical AsymmetricTetrahedralPartition
open AsymmetricTetrahedralConformity TetrahedronMoments
open scoped BigOperators

set_option autoImplicit false

abbrev Facet := (Side × Cell) × Corner

def faceCorners (i : Corner) : Fin 3 → Corner := i.succAbove

def faceVertices (s : Side) (c : Cell) (i : Corner) : Fin 3 → Vertex :=
  cellCorner s c ∘ faceCorners i

def facetVertices (f : Facet) : Fin 3 → Vertex := faceVertices f.1.1 f.1.2 f.2

theorem faceVertices_ordered (s : Side) (c : Cell) (i : Corner) :
    StrictMono (faceVertices s c i) := by
  have ordered : StrictMono (cellCorner s c) := by
    unfold StrictMono
    fin_cases s <;> fin_cases c <;> decide +kernel
  exact ordered.comp (Fin.strictMono_succAbove i)

private def facetIndex : Facet ≃ Fin 48 :=
  (finProdFinEquiv.prodCongr (Equiv.refl Corner)).trans finProdFinEquiv

/-- The index is four times the cell index plus the omitted corner. Fixed
entries are the proposed exterior facets, checked below by incidence count. -/
private def mateIndex : Fin 48 → Fin 48 :=
  ![0, 6, 2, 27, 4, 15, 1, 31, 22, 18, 14, 35,
    21, 17, 10, 5, 20, 13, 9, 19, 16, 12, 8, 23,
    24, 30, 26, 3, 28, 39, 25, 7, 46, 42, 38, 11,
    45, 41, 34, 29, 44, 37, 33, 43, 40, 36, 32, 47]

def mate (f : Facet) : Facet := facetIndex.symm (mateIndex (facetIndex f))

theorem mate_involutive : Function.Involutive mate := by
  rintro ⟨⟨s, c⟩, i⟩
  fin_cases s <;> fin_cases c <;> fin_cases i <;> decide +kernel

theorem facetVertices_mate (f : Facet) : facetVertices (mate f) = facetVertices f := by
  obtain ⟨⟨s, c⟩, i⟩ := f
  funext j
  fin_cases s <;> fin_cases c <;> fin_cases i <;> fin_cases j <;> decide +kernel

theorem mate_other_cell (f : Facet) (different : mate f ≠ f) : (mate f).1 ≠ f.1 := by
  suffices checked : mate f ≠ f → (mate f).1 ≠ f.1 from checked different
  obtain ⟨⟨s, c⟩, i⟩ := f
  fin_cases s <;> fin_cases c <;> fin_cases i <;> decide +kernel

theorem mate_fixed_iff_boundary (f : Facet) : mate f = f ↔ isBoundaryFace (facetVertices f) := by
  obtain ⟨⟨s, c⟩, i⟩ := f
  unfold isBoundaryFace Function.Injective
  fin_cases s <;> fin_cases c <;> fin_cases i <;> decide +kernel

set_option maxHeartbeats 1200000 in
/-- The ordered vertices uniquely identify either a single boundary occurrence
or exactly the two indicated facets. -/
theorem facet_attachment (f g : Facet) : facetVertices g = facetVertices f ↔ g = f ∨ g = mate f := by
  constructor
  · intro same
    suffices checked : ∀ h : Facet, (∀ j : Fin 3, facetVertices h j = facetVertices f j) →
        h = f ∨ h = mate f from checked g (congrFun same)
    clear g same
    obtain ⟨⟨s, c⟩, i⟩ := f
    fin_cases s <;> fin_cases c <;> fin_cases i <;> decide +kernel
  · rintro (rfl | rfl)
    · rfl
    · exact facetVertices_mate f

private def normalQ (f : Facet) (k : Fin 3) : ℚ :=
  -|signedDetQ f.1.1 f.1.2| * gradientQ f.1.1 f.1.2 f.2 k

noncomputable section

/-- The outward cofactor normal carries the area scale from the reference triangle. -/
def normal (s : Side) (c : Cell) (i : Corner) : PointVec :=
  -absDet s c • barycentricGradient s c i

theorem normal_mate (f : Facet) (different : mate f ≠ f) :
    normal (mate f).1.1 (mate f).1.2 (mate f).2 = -normal f.1.1 f.1.2 f.2 := by
  have checked (k : Fin 3) : mate f ≠ f → normalQ (mate f) k = -normalQ f k := by
    obtain ⟨⟨s, c⟩, i⟩ := f
    fin_cases s <;> fin_cases c <;> fin_cases i <;> fin_cases k <;> decide +kernel
  funext k
  simpa [normalQ, normal, absDet, barycentricGradient, smul_eq_mul] using
    congrArg (fun x : ℚ => (x : ℝ)) (checked k different)

def facetPoint (f : Facet) (w : Fin 3 → ℝ) : Point :=
  coordinatePoint (faceVector (facetVertices f) w)

theorem facetPoint_mate (f : Facet) (w : Fin 3 → ℝ) : facetPoint (mate f) w = facetPoint f w := by
  simp only [facetPoint, facetVertices_mate]

theorem facetPoint_eq_physicalPoint (f : Facet) (p : Point) (onFace : barycentric p f.2 = 0) :
    facetPoint f (fun j => barycentric p (faceCorners f.2 j)) = physicalPoint f.1.1 f.1.2 p := by
  have coords := physicalPoint_coordinates f.1.1 f.1.2 p
  rw [Fin.sum_univ_succAbove _ f.2, onFace, zero_smul, zero_add] at coords
  change cartesianCoordinates (physicalPoint f.1.1 f.1.2 p) =
    faceVector (facetVertices f) (fun j => barycentric p (faceCorners f.2 j)) at coords
  rw [facetPoint, ← coords]
  rfl

def facetTangent (n : PointVec) (j k : Fin 3) : PointVec :=
  fun l => (if l = k then n j else 0) - (if l = j then n k else 0)

theorem pointDot_facetTangent (n v : PointVec) (j k : Fin 3) :
    pointDot (facetTangent n j k) v = n j * v k - n k * v j := by
  simp [pointDot, facetTangent, sub_mul, Finset.sum_sub_distrib, ite_mul]

private theorem affine_coordinates (s : Side) (c : Cell) (v : PointVec) :
    (∑ i : Corner, barycentricWeight s c i v) = 1 ∧
      (∑ i : Corner, barycentricWeight s c i v • cellPoint s c i) = v := by
  obtain ⟨p, hp⟩ := physicalPoint_surjective s c (coordinatePoint v)
  have coords : cartesianCoordinates (physicalPoint s c p) = v := by rw [hp, coordinates_asPoint]
  rw [← coords]
  simp_rw [barycentricWeight_physicalPoint]
  exact ⟨by simp [barycentric, Fin.sum_univ_four, Matrix.cons_val]; ring,
    (physicalPoint_coordinates s c p).symm⟩

private theorem linear_coordinates (s : Side) (c : Cell) (v : PointVec) :
    (∑ i : Corner, pointDot v (barycentricGradient s c i)) = 0 ∧
      (∑ i : Corner, pointDot v (barycentricGradient s c i) • cellPoint s c i) = v := by
  have diff (i : Corner) : barycentricWeight s c i v - barycentricWeight s c i 0 =
      pointDot v (barycentricGradient s c i) := by
    simp [barycentricWeight, pointDot, Fin.sum_univ_three]
    ring
  obtain ⟨sumV, reconstructV⟩ := affine_coordinates s c v
  obtain ⟨sumZero, reconstructZero⟩ := affine_coordinates s c 0
  simp_rw [← diff, sub_smul, Finset.sum_sub_distrib, sumV, sumZero, reconstructV,
    reconstructZero, sub_self, sub_zero]
  simp

/-- The antisymmetric normal pairing uses a vector in the span of the face
edges. Its coefficients as a combination of face vertices sum to zero. -/
theorem facetTangent_span (f : Facet) (j k : Fin 3) :
    ∃ d : Fin 3 → ℝ, (∑ a, d a) = 0 ∧
      faceVector (facetVertices f) d = facetTangent (normal f.1.1 f.1.2 f.2) j k := by
  let v := facetTangent (normal f.1.1 f.1.2 f.2) j k
  let coeff (i : Corner) := pointDot v (barycentricGradient f.1.1 f.1.2 i)
  have zero : coeff f.2 = 0 := by
    simp only [coeff, v, pointDot_facetTangent, normal, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨sumCoeff, interpolate⟩ := linear_coordinates f.1.1 f.1.2 v
  change (∑ i, coeff i) = 0 at sumCoeff
  change (∑ i, coeff i • cellPoint f.1.1 f.1.2 i) = v at interpolate
  rw [Fin.sum_univ_succAbove _ f.2, zero, zero_add] at sumCoeff
  rw [Fin.sum_univ_succAbove _ f.2, zero, zero_smul, zero_add] at interpolate
  exact ⟨coeff ∘ faceCorners f.2, sumCoeff, interpolate⟩

def facetFlux (f : Facet) (e : Circulation) (j k : Fin 3) (w : Fin 3 → ℝ) : ℝ :=
  let field := physicalField f.1.1 f.1.2 e (facetPoint f w)
  normal f.1.1 f.1.2 f.2 j * field k - normal f.1.1 f.1.2 f.2 k * field j

theorem facetFlux_mate (f : Facet) (e : Circulation) (j k : Fin 3) (w : Fin 3 → ℝ)
    (hw : ∑ a, w a = 1) : facetFlux (mate f) e j k w = -facetFlux f e j k w := by
  obtain ⟨d, hd, span⟩ := facetTangent_span f j k
  by_cases equal : mate f = f
  · have boundary := (mate_fixed_iff_boundary f).mp equal
    have zero := boundary_face_trace f.1.1 f.1.2 e (facetVertices f) (faceCorners f.2)
      (fun _ => rfl) boundary w d hw hd
    rw [span, pointDot_facetTangent] at zero
    have fluxZero : facetFlux f e j k w = 0 := zero
    rw [equal, fluxZero, neg_zero]
  · have traces := common_face_trace f.1.1 (mate f).1.1 f.1.2 (mate f).1.2 e
      (facetVertices f) (faceCorners f.2) (faceCorners (mate f).2) (fun _ => rfl)
      (congrFun (facetVertices_mate f)) w d hw hd
    rw [span, pointDot_facetTangent, pointDot_facetTangent] at traces
    simp only [facetFlux, normal_mate f equal, facetPoint_mate, Pi.neg_apply, neg_mul]
    unfold facetPoint
    linarith only [traces]

/-- At a common reference triangle parameter, the facet coefficients sum to
zero even after weighting by a scalar function of the physical point. -/
theorem weighted_facet_sum_cancel (e : Circulation) (j k : Fin 3) (w : Fin 3 → ℝ)
    (hw : ∑ a, w a = 1) (test : Point → ℝ) :
    (∑ f : Facet, test (facetPoint f w) * facetFlux f e j k w) = 0 := by
  let term (f : Facet) := test (facetPoint f w) * facetFlux f e j k w
  have opposite (f : Facet) : term (mate f) = -term f := by
    simp [term, facetPoint_mate, facetFlux_mate f e j k w hw]
  have pairSum : (∑ f, term (mate f)) = ∑ f, term f := mate_involutive.bijective.sum_comp term
  simp_rw [opposite, Finset.sum_neg_distrib] at pairSum
  change (∑ f, term f) = 0
  linarith only [pairSum]

end

end Max.AsymmetricTetrahedralFacets
