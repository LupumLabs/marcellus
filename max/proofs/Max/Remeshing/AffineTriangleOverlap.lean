import Max.Whitney.WhitneyWriteHaloControlsGeometry

/-!
# Planar overlap certificates

A `Tri` is a rational triangle with nonzero signed determinant, and `carrier t` is the closed
physical triangle `WhitneyWriteHaloControlsGeometry.carrier t.vertex` in `ℝ × ℝ` with product
Lebesgue measure. `realVolume` gives its measure `areaQ t`. `edgeLine t i` is the rational affine
function equal to one at vertex `i` and zero at the other two; `mem_carrier_iff` describes the
carrier by the three inequalities `0 ≤ edgeLine t i`.

`Certificate left right child row col` says that every child lies in the carriers of its row
parent and its column parent, that distinct children meet in null sets, and that the children of
each parent have the parent's area. `Certificate.physicalOverlap` turns this into
`carrier (left i) ∩ carrier (right j) =ᵐ ⋃` of the children with row `i` and column `j`.
`Certificate.ofEdgeChecks` builds a certificate from rational premises: vertex signs of edge
lines, an edge line of one child of each pair that separates the pair, and the two area sums. The
children are indexed by a finite type. The area sums are required for every parent label, so the
premises are finitely many checks only when both parent index types are finite as well.
`Certificate.leftDisjoint` and `Certificate.rightDisjoint` derive that the parents of each side
meet in null sets. `Certificate.ofMesh` is the certificate of a mesh with itself.
`integral_children` splits an integral over a union of such children.
-/

namespace Max.AffineTriangleOverlap

open MeasureTheory Set
open RemeshingWhitneyNoDwellGeometry (Point PointQ dot point referenceBarycentric)
open WhitneyWriteHaloControlsGeometry (triangleDet area gradient chart chart_apply integral_chart)

set_option autoImplicit false

/-- A rational triangle with nonzero signed determinant. -/
structure Tri where
  vertex : Fin 3 → PointQ
  nondegenerate : triangleDet vertex ≠ 0

/-- The area `|det| / 2` of a rational triangle. -/
def areaQ (t : Tri) : ℚ := area t.vertex

/-- Rational coefficients of the affine function `x ↦ offset + normal ⬝ x`. -/
structure Line where
  offset : ℚ
  normal : PointQ

/-- The value of a line at a rational point. -/
def Line.atQ (l : Line) (v : PointQ) : ℚ := l.offset + dot l.normal v

/-- The barycentric coordinate of vertex `i` of `t`, as a rational affine function. -/
def edgeLine (t : Tri) (i : Fin 3) : Line :=
  ⟨(if i = 0 then 1 else 0) - dot (gradient t.vertex i) (t.vertex 0), gradient t.vertex i⟩

/-- An edge line of `a` that is nonpositive at every vertex of `b`. -/
def EdgeSeparates (a b : Tri) : Prop := ∃ i, ∀ j, (edgeLine a i).atQ (b.vertex j) ≤ 0

instance (a b : Tri) : Decidable (EdgeSeparates a b) := by
  unfold EdgeSeparates; infer_instance

noncomputable section

/-- The closed physical triangle of `t`. -/
def carrier (t : Tri) : Set Point := WhitneyWriteHaloControlsGeometry.carrier t.vertex

/-- The value of a line at a real point. -/
def Line.atPoint (l : Line) (x : Point) : ℝ := (l.offset : ℝ) + dot (point l.normal) x

private theorem reference_closed : IsClosed (TetrahedronMoments.triangle 1) :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

private theorem reference_compact : IsCompact (TetrahedronMoments.triangle 1) := by
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset reference_closed ?_
  rintro q ⟨h1, h2, h3⟩
  exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩

private theorem chart_eq (p : Fin 3 → PointQ) :
    chart p = fun x : Point => x.1 • (point (p 1) - point (p 0)) +
      x.2 • (point (p 2) - point (p 0)) + point (p 0) :=
  funext (chart_apply p)

private theorem continuous_chart (p : Fin 3 → PointQ) : Continuous (chart p) := by
  rw [chart_eq]
  fun_prop

theorem compact_carrier (t : Tri) : IsCompact (carrier t) :=
  reference_compact.image (continuous_chart _)

theorem measurable_carrier (t : Tri) : MeasurableSet (carrier t) :=
  (compact_carrier t).measurableSet

private theorem reference_area : (∫ _ in TetrahedronMoments.triangle 1, (1 : ℝ)) = 1 / 2 := by
  rw [TetrahedronMoments.integral_triangle 1 zero_le_one continuous_const]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    integral_id, intervalIntegral.integral_const]
  norm_num

/-- The Lebesgue measure of a carrier is the rational area. -/
theorem realVolume (t : Tri) : volume.real (carrier t) = (areaQ t : ℝ) := by
  have h := integral_chart t.vertex t.nondegenerate (fun _ => (1 : ℝ))
  rw [reference_area, setIntegral_const, smul_eq_mul, mul_one] at h
  rw [carrier, h, areaQ, area]
  push_cast
  ring

private theorem chart_barycentric (p : Fin 3 → PointQ) (x : Point) :
    chart p x = ∑ i, referenceBarycentric x i • point (p i) := by
  rw [chart_apply]
  ext <;> simp [referenceBarycentric, Fin.sum_univ_three, point, Matrix.cons_val] <;> ring

theorem Line.interpolate (l : Line) (p : Fin 3 → PointQ) (x : Point) :
    l.atPoint (chart p x) = ∑ j, referenceBarycentric x j * (l.atQ (p j) : ℝ) := by
  rw [chart_apply]
  simp [Line.atPoint, Line.atQ, referenceBarycentric, Fin.sum_univ_three, dot, point,
    Matrix.cons_val]
  ring

private theorem reference_nonneg {x : Point} (hx : x ∈ TetrahedronMoments.triangle 1)
    (i : Fin 3) : 0 ≤ referenceBarycentric x i := by
  obtain ⟨h1, h2, h3⟩ := hx
  fin_cases i <;> simp [referenceBarycentric] <;> linarith

theorem Line.nonneg_on_carrier (l : Line) (t : Tri) (h : ∀ j, 0 ≤ l.atQ (t.vertex j))
    {x : Point} (hx : x ∈ carrier t) : 0 ≤ l.atPoint x := by
  obtain ⟨p, hp, rfl⟩ := hx
  rw [l.interpolate]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (reference_nonneg hp i)
    (Rat.cast_nonneg.mpr (h i))

private def Line.zeroSet (l : Line) : AffineSubspace ℝ Point where
  carrier := {x | l.atPoint x = 0}
  smul_vsub_vadd_mem r x y z hx hy hz := by
    change l.atPoint (r * (x.1 - y.1) + z.1, r * (x.2 - y.2) + z.2) = 0
    simp only [Set.mem_setOf_eq, Line.atPoint, dot, point] at *
    linear_combination r * hx - r * hy + hz

private theorem Line.null (l : Line) (proper : ∃ x, l.atPoint x ≠ 0) :
    volume (l.zeroSet : Set Point) = 0 := by
  letI : (volume : Measure Point).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  apply Measure.addHaar_affineSubspace
  intro h
  obtain ⟨x, hx⟩ := proper
  exact hx (show x ∈ l.zeroSet from h.symm ▸ AffineSubspace.mem_top _ _ _)

private theorem Line.atPoint_point (l : Line) (v : PointQ) :
    l.atPoint (point v) = (l.atQ v : ℝ) := by
  simp [Line.atPoint, Line.atQ, point, dot]

/-- Opposite closed half-planes separate the Lebesgue interiors. The witness off the line
excludes the identically zero affine function. -/
theorem separated (a b : Tri) (l : Line) (proper : ∃ v, l.atQ v ≠ 0)
    (ha : ∀ i, 0 ≤ l.atQ (a.vertex i)) (hb : ∀ j, l.atQ (b.vertex j) ≤ 0) :
    AEDisjoint volume (carrier a) (carrier b) := by
  apply measure_mono_null _ (l.null (by
    obtain ⟨v, hv⟩ := proper
    exact ⟨point v, by rw [l.atPoint_point]; exact_mod_cast hv⟩))
  rintro _ ⟨hx, ⟨p, hp, rfl⟩⟩
  change l.atPoint (chart b.vertex p) = 0
  apply le_antisymm _ (l.nonneg_on_carrier a ha hx)
  rw [l.interpolate]
  exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (reference_nonneg hp i)
    (Rat.cast_nonpos.mpr (hb i))

/-- `edgeLine t i` is one at vertex `i` and zero at the other two vertices. -/
theorem edgeLine_vertex (t : Tri) (i j : Fin 3) :
    (edgeLine t i).atQ (t.vertex j) = if i = j then 1 else 0 := by
  obtain ⟨v, hv⟩ := t
  fin_cases i <;> fin_cases j <;>
    simp [edgeLine, Line.atQ, gradient, dot, Matrix.cons_val] <;> field_simp <;>
    simp only [triangleDet, WhitneyWriteHaloControlsGeometry.det, Prod.fst_sub, Prod.snd_sub] <;>
    ring

private theorem edgeLine_sum (t : Tri) (x : Point) :
    ∑ i, (edgeLine t i).atPoint x = 1 := by
  simp [Fin.sum_univ_three, edgeLine, Line.atPoint, gradient, dot, point, Matrix.cons_val]
  ring

private theorem chart_edgeLine (t : Tri) (x : Point) :
    chart t.vertex ((edgeLine t 1).atPoint x, (edgeLine t 2).atPoint x) = x := by
  obtain ⟨v, hv⟩ := t
  have hd : ((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) -
      ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1) ≠ 0 := by
    simpa [triangleDet, WhitneyWriteHaloControlsGeometry.det] using hv
  have hd' : (((v 1).1 : ℝ) - (v 0).1) * ((v 2).2 - (v 0).2) -
      (((v 1).2 : ℝ) - (v 0).2) * ((v 2).1 - (v 0).1) ≠ 0 := by exact_mod_cast hd
  rw [chart_apply]
  ext <;> simp [edgeLine, Line.atPoint, gradient, triangleDet,
    WhitneyWriteHaloControlsGeometry.det, dot, point, Matrix.cons_val] <;> field_simp <;> ring

theorem mem_carrier_iff (t : Tri) (x : Point) :
    x ∈ carrier t ↔ ∀ i, 0 ≤ (edgeLine t i).atPoint x := by
  constructor
  · rintro ⟨p, hp, rfl⟩ i
    rw [Line.interpolate]
    simp only [edgeLine_vertex]
    fin_cases i <;> simp [Fin.sum_univ_three] <;> exact reference_nonneg hp _
  · intro sign
    have total := edgeLine_sum t x
    simp only [Fin.sum_univ_three] at total
    refine ⟨((edgeLine t 1).atPoint x, (edgeLine t 2).atPoint x),
      ⟨sign 1, sign 2, ?_⟩, chart_edgeLine t x⟩
    linarith [sign 0]

/-- A child whose vertices satisfy the three edge inequalities of a parent lies in it. -/
theorem contained {parent child : Tri}
    (vertices : ∀ i j, 0 ≤ (edgeLine parent i).atQ (child.vertex j)) :
    carrier child ⊆ carrier parent :=
  fun x hx => (mem_carrier_iff parent x).mpr fun i =>
    (edgeLine parent i).nonneg_on_carrier _ (vertices i) hx

private theorem edge_separated (a b : Tri) (h : EdgeSeparates a b) :
    AEDisjoint volume (carrier a) (carrier b) := by
  obtain ⟨i, hi⟩ := h
  exact separated a b (edgeLine a i) ⟨a.vertex i, by simp [edgeLine_vertex]⟩
    (fun j => by rw [edgeLine_vertex]; split <;> norm_num) hi

theorem pairwise_of_edges {K : Type*} (t : K → Tri)
    (sep : ∀ a b, a ≠ b → EdgeSeparates (t a) (t b) ∨ EdgeSeparates (t b) (t a)) :
    Pairwise fun k l => AEDisjoint volume (carrier (t k)) (carrier (t l)) := by
  intro k l n
  rcases sep k l n with hl | hr
  · exact edge_separated _ _ hl
  · exact (edge_separated _ _ hr).symm

/-- The area sum exhausts a parent once containment and disjointness of its children hold. -/
theorem certifiedCover {K : Type*} (s : Finset K) (parent : Tri) (child : K → Tri)
    (inside : ∀ k ∈ s, carrier (child k) ⊆ carrier parent)
    (disj : Pairwise fun k l => AEDisjoint volume (carrier (child k)) (carrier (child l)))
    (total : ∑ k ∈ s, areaQ (child k) = areaQ parent) :
    carrier parent =ᵐ[volume] ⋃ k ∈ s, carrier (child k) := by
  have sub : (⋃ k ∈ s, carrier (child k)) ⊆ carrier parent := by
    simpa only [iUnion_subset_iff] using inside
  have finiteParent := (compact_carrier parent).measure_lt_top (μ := volume)
  have realSum := measureReal_biUnion_finset₀ (μ := volume) (s := s)
    (f := fun k => carrier (child k)) (fun _ _ _ _ h => disj h)
    (fun k _ => (measurable_carrier _).nullMeasurableSet)
    (fun k _ => (compact_carrier _).measure_lt_top.ne)
  simp only [realVolume] at realSum
  apply Filter.EventuallyEq.symm
  apply ae_eq_of_subset_of_measure_ge sub _ (s.measurableSet_biUnion
    fun k _ => measurable_carrier _).nullMeasurableSet finiteParent.ne
  apply (ENNReal.toReal_le_toReal finiteParent.ne (measure_ne_top_of_subset sub finiteParent.ne)).mp
  change volume.real _ ≤ volume.real _
  rw [realVolume, realSum, ← Rat.cast_sum, total]

/-- Two labelled meshes and their assigned children satisfy containment, disjointness and both
area accounts. -/
structure Certificate {I J K : Type*} [DecidableEq I] [DecidableEq J] [Fintype K]
    (left : I → Tri) (right : J → Tri) (child : K → Tri) (row : K → I) (col : K → J) :
    Prop where
  insideRow : ∀ k, carrier (child k) ⊆ carrier (left (row k))
  insideCol : ∀ k, carrier (child k) ⊆ carrier (right (col k))
  disjoint : Pairwise fun k l => AEDisjoint volume (carrier (child k)) (carrier (child l))
  rowSum : ∀ i, ∑ k ∈ Finset.univ.filter (fun k => row k = i), areaQ (child k) = areaQ (left i)
  colSum : ∀ j, ∑ k ∈ Finset.univ.filter (fun k => col k = j), areaQ (child k) = areaQ (right j)

section Certificate

variable {I J K : Type*} [DecidableEq I] [DecidableEq J] [Fintype K]
  {left : I → Tri} {right : J → Tri} {child : K → Tri} {row : K → I} {col : K → J}

theorem Certificate.rowCover (h : Certificate left right child row col) (i : I) :
    carrier (left i) =ᵐ[volume]
      ⋃ k ∈ Finset.univ.filter (fun k => row k = i), carrier (child k) :=
  certifiedCover _ _ _ (fun k hk => (Finset.mem_filter.mp hk).2 ▸ h.insideRow k) h.disjoint
    (h.rowSum i)

theorem Certificate.colCover (h : Certificate left right child row col) (j : J) :
    carrier (right j) =ᵐ[volume]
      ⋃ k ∈ Finset.univ.filter (fun k => col k = j), carrier (child k) :=
  certifiedCover _ _ _ (fun k hk => (Finset.mem_filter.mp hk).2 ▸ h.insideCol k) h.disjoint
    (h.colSum j)

private theorem Certificate.unique (h : Certificate left right child row col) :
    ∀ᵐ x ∂volume, ∀ k l, x ∈ carrier (child k) → x ∈ carrier (child l) → k = l := by
  refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => ?_
  by_cases e : k = l
  · exact ae_of_all _ fun _ _ _ => e
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (h.disjoint e).eq] with x hx a b
    exact (hx ⟨a, b⟩).elim

theorem Certificate.physicalOverlap (h : Certificate left right child row col) (i : I) (j : J) :
    (carrier (left i) ∩ carrier (right j) : Set Point) =ᵐ[volume]
      ⋃ k ∈ Finset.univ.filter (fun k => row k = i ∧ col k = j), carrier (child k) := by
  filter_upwards [h.rowCover i, h.colCover j, h.unique] with x hrow hcol uniq
  apply propext
  change (x ∈ carrier (left i)) =
    (x ∈ ⋃ k ∈ Finset.univ.filter (fun k => row k = i), carrier (child k)) at hrow
  change (x ∈ carrier (right j)) =
    (x ∈ ⋃ k ∈ Finset.univ.filter (fun k => col k = j), carrier (child k)) at hcol
  change (x ∈ carrier (left i) ∧ x ∈ carrier (right j)) ↔
    x ∈ ⋃ k ∈ Finset.univ.filter (fun k => row k = i ∧ col k = j), carrier (child k)
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    at hrow hcol ⊢
  constructor
  · rintro ⟨a, b⟩
    obtain ⟨k, hk, ak⟩ := hrow.mp a
    obtain ⟨l, hl, bl⟩ := hcol.mp b
    obtain rfl := uniq k l ak bl
    exact ⟨k, ⟨hk, hl⟩, ak⟩
  · rintro ⟨k, ⟨rfl, rfl⟩, hx⟩
    exact ⟨h.insideRow k hx, h.insideCol k hx⟩

/-- Distinct row parents meet in a null set; this follows from the certificate. -/
theorem Certificate.leftDisjoint (h : Certificate left right child row col) :
    Pairwise fun a b => AEDisjoint volume (carrier (left a)) (carrier (left b)) := by
  intro a b hab
  change volume (carrier (left a) ∩ carrier (left b)) = 0
  refine measure_mono_null_ae ?_ (measure_empty (μ := volume))
  filter_upwards [h.rowCover a, h.rowCover b, h.unique] with x ha hb uniq
  rintro ⟨xa, xb⟩
  change (x ∈ carrier (left a)) =
    (x ∈ ⋃ k ∈ Finset.univ.filter (fun k => row k = a), carrier (child k)) at ha
  change (x ∈ carrier (left b)) =
    (x ∈ ⋃ k ∈ Finset.univ.filter (fun k => row k = b), carrier (child k)) at hb
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop] at ha hb
  obtain ⟨k, hk, xk⟩ := ha.mp xa
  obtain ⟨l, hl, xl⟩ := hb.mp xb
  exact hab (hk ▸ hl ▸ congrArg row (uniq k l xk xl))

/-- Distinct column parents meet in a null set; this follows from the certificate. -/
theorem Certificate.rightDisjoint (h : Certificate left right child row col) :
    Pairwise fun a b => AEDisjoint volume (carrier (right a)) (carrier (right b)) := by
  intro a b hab
  change volume (carrier (right a) ∩ carrier (right b)) = 0
  refine measure_mono_null_ae ?_ (measure_empty (μ := volume))
  filter_upwards [h.colCover a, h.colCover b, h.unique] with x ha hb uniq
  rintro ⟨xa, xb⟩
  change (x ∈ carrier (right a)) =
    (x ∈ ⋃ k ∈ Finset.univ.filter (fun k => col k = a), carrier (child k)) at ha
  change (x ∈ carrier (right b)) =
    (x ∈ ⋃ k ∈ Finset.univ.filter (fun k => col k = b), carrier (child k)) at hb
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop] at ha hb
  obtain ⟨k, hk, xk⟩ := ha.mp xa
  obtain ⟨l, hl, xl⟩ := hb.mp xb
  exact hab (hk ▸ hl ▸ congrArg col (uniq k l xk xl))

/-- Each premise is a rational statement: vertex signs of edge lines, a separating edge line
of one child of each pair, and the two area sums. The area sums range over every parent label,
including labels with no child, so the premises are finitely many checks only when the parent
index types are finite. -/
theorem Certificate.ofEdgeChecks
    (rowInside : ∀ k i j, 0 ≤ (edgeLine (left (row k)) i).atQ ((child k).vertex j))
    (colInside : ∀ k i j, 0 ≤ (edgeLine (right (col k)) i).atQ ((child k).vertex j))
    (sep : ∀ k l, k ≠ l → EdgeSeparates (child k) (child l) ∨ EdgeSeparates (child l) (child k))
    (rows : ∀ i, ∑ k ∈ Finset.univ.filter (fun k => row k = i), areaQ (child k) = areaQ (left i))
    (cols : ∀ j, ∑ k ∈ Finset.univ.filter (fun k => col k = j), areaQ (child k) =
      areaQ (right j)) :
    Certificate left right child row col where
  insideRow k := contained (rowInside k)
  insideCol k := contained (colInside k)
  disjoint := pairwise_of_edges _ sep
  rowSum := rows
  colSum := cols

/-- A mesh whose distinct triangles are separated by edge lines is its own certificate. -/
theorem Certificate.ofMesh {n : ℕ} (t : Fin n → Tri)
    (sep : ∀ a b, a ≠ b → EdgeSeparates (t a) (t b) ∨ EdgeSeparates (t b) (t a)) :
    Certificate t t t id id where
  insideRow _ := subset_rfl
  insideCol _ := subset_rfl
  disjoint := pairwise_of_edges t sep
  rowSum i := by simp [Finset.filter_eq']
  colSum j := by simp [Finset.filter_eq']

end Certificate

/-- Integration over a finite union of children with null pairwise intersections is additive
for every scalar field integrable on each child. -/
theorem integral_children {K : Type*} [Countable K] (child : K → Tri)
    (hd : Pairwise fun k l => AEDisjoint volume (carrier (child k)) (carrier (child l)))
    (s : Finset K) (f : Point → ℝ) (hi : ∀ k, IntegrableOn f (carrier (child k))) :
    (∫ x in ⋃ k ∈ s, carrier (child k), f x) = ∑ k ∈ s, ∫ x in carrier (child k), f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have disj : AEDisjoint volume (carrier (child k)) (⋃ l ∈ s, carrier (child l)) := by
      simp only [AEDisjoint.iUnion_right_iff]
      exact fun l hl => hd (fun e => hk (e ▸ hl))
    rw [Finset.set_biUnion_insert, setIntegral_union₀ disj
      (s.measurableSet_biUnion fun l _ => measurable_carrier _).nullMeasurableSet
      (hi k) (integrableOn_finset_iUnion.mpr fun l _ => hi l), ih, Finset.sum_insert hk]

end

end Max.AffineTriangleOverlap

/-- info: 'Max.AffineTriangleOverlap.Certificate.physicalOverlap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AffineTriangleOverlap.Certificate.physicalOverlap

/-- info: 'Max.AffineTriangleOverlap.Certificate.ofEdgeChecks' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AffineTriangleOverlap.Certificate.ofEdgeChecks
