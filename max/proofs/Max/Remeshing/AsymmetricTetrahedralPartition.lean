import Max.Remeshing.AsymmetricTetrahedralPhysical

/-! Almost-everywhere disjointness of the twelve registered Cartesian tetrahedra. -/

namespace Max.AsymmetricTetrahedralPartition

open MeasureTheory TetrahedronMoments AsymmetricTetrahedralGeometry AsymmetricTetrahedralPhysical

set_option autoImplicit false

noncomputable section

def cartesianCoordinates (p : Point) : PointVec := ![p.1, p.2.1, p.2.2]

def asPoint (v : PointVec) : Point := (v 0, v 1, v 2)

theorem coordinates_asPoint (v : PointVec) : cartesianCoordinates (asPoint v) = v := by
  funext i; fin_cases i <;> rfl

/-- The actual map whose image of the closed reference tetrahedron is the physical cell. -/
def physicalPoint (s : Side) (c : Cell) (p : Point) : Point :=
  cellChart s c p + asPoint (cellPoint s c 0)

theorem physicalPoint_surjective (s : Side) (c : Cell) : Function.Surjective (physicalPoint s c) := by
  intro p
  exact ⟨(cellChart s c).symm (p - asPoint (cellPoint s c 0)), by simp [physicalPoint]⟩

/-- Vertex interpolation agrees with the registered chart at every point. -/
theorem physicalPoint_coordinates (s : Side) (c : Cell) (p : Point) :
    cartesianCoordinates (physicalPoint s c p) = ∑ i, barycentric p i • cellPoint s c i := by
  funext k
  have chart : cartesianCoordinates (physicalPoint s c p) k =
      (∑ j : Fin 3, (cellPoint s c j.succ k - cellPoint s c 0 k) * cartesianCoordinates p j) +
        cellPoint s c 0 k := by fin_cases k <;> rfl
  rw [chart]
  simp [Fin.sum_univ_three, Fin.sum_univ_four, cartesianCoordinates, barycentric, Matrix.cons_val]
  ring

private theorem weight_on_cell (s t : Side) (c d : Cell) (i : Corner) (p : Point) :
    barycentricWeight s c i (cartesianCoordinates (physicalPoint t d p)) =
      ∑ j, barycentric p j * barycentricWeight s c i (cellPoint t d j) := by
  rw [physicalPoint_coordinates]
  simp [barycentricWeight, pointDot, Fin.sum_univ_three, Fin.sum_univ_four, barycentric,
    Matrix.cons_val, Pi.smul_apply]
  ring

theorem barycentricWeight_physicalPoint (s : Side) (c : Cell) (i : Corner) (p : Point) :
    barycentricWeight s c i (cartesianCoordinates (physicalPoint s c p)) = barycentric p i := by
  simp [weight_on_cell, barycentricWeight_corner]

theorem physicalCell_measurable (s : Side) (c : Cell) : MeasurableSet (physicalCell s c) :=
  (reference_compact.image ((cellChart s c).continuous.add continuous_const)).measurableSet

private def facetPlane (s : Side) (c : Cell) (i : Corner) : AffineSubspace ℝ Point where
  carrier := {p | barycentricWeight s c i (cartesianCoordinates p) = 0}
  smul_vsub_vadd_mem r x y z hx hy hz := by
    change barycentricWeight s c i (cartesianCoordinates (r * (x.1 - y.1) + z.1,
      r * (x.2.1 - y.2.1) + z.2.1, r * (x.2.2 - y.2.2) + z.2.2)) = 0
    simp only [Set.mem_setOf_eq, barycentricWeight, pointDot, Fin.sum_univ_three,
      Pi.sub_apply, cartesianCoordinates, Matrix.cons_val] at *
    linear_combination r * hx - r * hy + hz

private theorem facetPlane_null (s : Side) (c : Cell) (i : Corner) :
    (MeasureTheory.volume : Measure Point) (facetPlane s c i) = 0 := by
  letI : (MeasureTheory.volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  letI : (MeasureTheory.volume : Measure Point).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  apply Measure.addHaar_affineSubspace
  intro top
  have h : asPoint (cellPoint s c i) ∈ facetPlane s c i := top.symm ▸ AffineSubspace.mem_top _ _ _
  change barycentricWeight s c i (cartesianCoordinates (asPoint _)) = 0 at h
  simp [coordinates_asPoint, barycentricWeight_corner] at h

private def cornerWeightQ (a b : Side × Cell) (i j : Corner) : ℚ :=
  (if i = 0 then 1 else 0) + pointDot (gradientQ a.1 a.2 i)
    (vertexQ (cellCorner b.1 b.2 j) - vertexQ (cellCorner a.1 a.2 0))

private theorem cornerWeight_cast (a b : Side × Cell) (i j : Corner) :
    (cornerWeightQ a b i j : ℝ) = barycentricWeight a.1 a.2 i (cellPoint b.1 b.2 j) := by
  simp only [cornerWeightQ, barycentricWeight, barycentricGradient, cellPoint, vertex, pointDot,
    Pi.sub_apply, Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub, apply_ite, Rat.cast_one,
    Rat.cast_zero]

private def separates (a b : Side × Cell) : Prop := ∃ i, ∀ j, cornerWeightQ a b i j ≤ 0
private instance (a b : Side × Cell) : Decidable (separates a b) := by unfold separates; infer_instance

-- Every distinct pair is separated by a facet plane of at least one of its members.
private theorem separating_facets (a b : Side × Cell) (h : a ≠ b) : separates a b ∨ separates b a := by
  have check : ∀ a b : Side × Cell, a ≠ b → separates a b ∨ separates b a := by decide +kernel
  exact check a b h

private theorem reference_nonneg {p : Point} (hp : p ∈ reference) (i : Corner) : 0 ≤ barycentric p i := by
  obtain ⟨_, _, _, _⟩ := hp
  fin_cases i <;> simp [barycentric] <;> linarith

/-- The four physical barycentric inequalities characterize the entire closed cell. -/
theorem mem_physicalCell_iff (s : Side) (c : Cell) (x : Point) :
    x ∈ physicalCell s c ↔ ∀ i, 0 ≤ barycentricWeight s c i (cartesianCoordinates x) := by
  constructor
  · rintro ⟨p, hp, rfl⟩ i
    change 0 ≤ barycentricWeight s c i (cartesianCoordinates (physicalPoint s c p))
    rw [barycentricWeight_physicalPoint]
    exact reference_nonneg hp i
  · obtain ⟨p, rfl⟩ := physicalPoint_surjective s c x
    simp_rw [barycentricWeight_physicalPoint]
    intro h
    have h₀ : 0 ≤ 1 - p.1 - p.2.1 - p.2.2 := h 0
    exact ⟨p, ⟨h 1, h 2, h 3, by linarith only [h₀]⟩, rfl⟩

private theorem disjoint_of_separates (a b : Side × Cell) (h : separates a b) :
    AEDisjoint (MeasureTheory.volume : Measure Point) (physicalCell a.1 a.2) (physicalCell b.1 b.2) := by
  obtain ⟨i, sign⟩ := h
  change MeasureTheory.volume (physicalCell a.1 a.2 ∩ physicalCell b.1 b.2) = 0
  apply measure_mono_null _ (facetPlane_null a.1 a.2 i)
  rintro _ ⟨hx, ⟨q, hq, rfl⟩⟩
  change physicalPoint b.1 b.2 q ∈ physicalCell a.1 a.2 at hx
  change barycentricWeight a.1 a.2 i (cartesianCoordinates (physicalPoint b.1 b.2 q)) = 0
  apply le_antisymm _ ((mem_physicalCell_iff _ _ _).mp hx i)
  rw [weight_on_cell]
  exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (reference_nonneg hq j)
    (cornerWeight_cast a b i j ▸ Rat.cast_nonpos.mpr (sign j))

/-- Distinct registered physical cells overlap only on a Lebesgue-null facet plane. -/
theorem physicalCells_aedisjoint :
    Pairwise (fun a b : Side × Cell => AEDisjoint (MeasureTheory.volume : Measure Point)
      (physicalCell a.1 a.2) (physicalCell b.1 b.2)) := by
  intro a b h
  rcases separating_facets a b h with hab | hba
  · exact disjoint_of_separates a b hab
  · exact (disjoint_of_separates b a hba).symm

end

end Max.AsymmetricTetrahedralPartition

/-- info: 'Max.AsymmetricTetrahedralPartition.physicalCells_aedisjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AsymmetricTetrahedralPartition.physicalCells_aedisjoint
