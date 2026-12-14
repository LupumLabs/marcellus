import Max.Remeshing.TetrahedronMoments
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Rational tetrahedra and certificates for physical intersections of independent meshes. -/

namespace Max.AffineTetrahedralOverlap

open MeasureTheory Set TetrahedronMoments
open scoped ENNReal

set_option autoImplicit false

abbrev VecQ := Fin 3 → ℚ
abbrev Vertices := Fin 4 → VecQ

private def dotQ (a b : VecQ) : ℚ := ∑ k, a k * b k
private def crossQ (a b : VecQ) : VecQ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

def signedDetQ (v : Vertices) : ℚ :=
  dotQ (v 1 - v 0) (crossQ (v 2 - v 0) (v 3 - v 0))

structure Tet where
  vertex : Vertices
  nondegenerate : signedDetQ vertex ≠ 0

def volumeQ (t : Tet) : ℚ := |signedDetQ t.vertex| / 6

theorem volumeQ_pos (t : Tet) : 0 < volumeQ t := div_pos (abs_pos.mpr t.nondegenerate) (by decide)

def centroidQ (t : Tet) (k : Fin 3) : ℚ := (∑ i, t.vertex i k) / 4

noncomputable section

def coord (p : Point) : Fin 3 → ℝ := ![p.1, p.2.1, p.2.2]

private def coordinates : Point ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun := coord
  invFun v := (v 0, v 1, v 2)
  left_inv _ := rfl
  right_inv v := by funext k; fin_cases k <;> rfl
  map_add' p q := by funext k; fin_cases k <;> rfl
  map_smul' a p := by funext k; fin_cases k <;> rfl

private def edges (t : Tet) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun k j => (t.vertex j.succ k : ℝ) - (t.vertex 0 k : ℝ)

private theorem edges_det (t : Tet) : (edges t).det = (signedDetQ t.vertex : ℝ) := by
  simp [edges, signedDetQ, dotQ, crossQ, Matrix.det_fin_three, Fin.sum_univ_three, Matrix.cons_val]
  ring

private def linear (t : Tet) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  letI := Matrix.invertibleOfIsUnitDet (edges t) (isUnit_iff_ne_zero.mpr (by
    rw [edges_det]; exact_mod_cast t.nondegenerate))
  (edges t).toLinearEquiv' inferInstance

def chart (t : Tet) : Point ≃L[ℝ] Point :=
  (coordinates.trans ((linear t).trans coordinates.symm)).toContinuousLinearEquiv

private theorem chart_det (t : Tet) : (chart t).toContinuousLinearMap.det = (signedDetQ t.vertex : ℝ) := by
  change LinearMap.det (coordinates.symm.toLinearMap ∘ₗ
    (linear t).toLinearMap ∘ₗ coordinates.toLinearMap) = _
  rw [← edges_det]
  calc
    _ = (linear t).toLinearMap.det := by
      simpa only [LinearEquiv.symm_symm] using LinearMap.det_conj (linear t).toLinearMap coordinates.symm
    _ = _ := LinearMap.det_toLin' (edges t)

private def point (v : VecQ) : Point := (v 0, v 1, v 2)

def physicalPoint (t : Tet) (p : Point) : Point := chart t p + point (t.vertex 0)

/-- The closed physical tetrahedron in Cartesian space with product Lebesgue measure. -/
def carrier (t : Tet) : Set Point := physicalPoint t '' reference

theorem compact_carrier (t : Tet) : IsCompact (carrier t) :=
  reference_compact.image ((chart t).continuous.add continuous_const)

theorem coord_physicalPoint (t : Tet) (p : Point) (k : Fin 3) :
    coord (physicalPoint t p) k = ∑ i, barycentric p i * (t.vertex i k : ℝ) := by
  have mat : coord (physicalPoint t p) k =
      (∑ j : Fin 3, edges t k j * coord p j) + (t.vertex 0 k : ℝ) := by fin_cases k <;> rfl
  rw [mat]
  simp [Fin.sum_univ_three, Fin.sum_univ_four, edges, coord, barycentric, Matrix.cons_val]
  ring

theorem realVolume (t : Tet) : volume.real (carrier t) = (volumeQ t : ℝ) := by
  have h := integral_affine_image (chart t) (point (t.vertex 0)) (fun _ => (1 : ℝ))
  have one : (∫ _ in reference, (1 : ℝ)) = 1 / 6 := by
    simpa [monomial, Nat.factorial_succ] using integral_monomial 0 0 0 0
  rw [one, chart_det] at h
  simpa [carrier, physicalPoint, volumeQ, div_eq_mul_inv, measureReal_def] using h

private theorem integral_weight (i : Fin 4) : (∫ p in reference, barycentric p i) = 1/24 := by
  fin_cases i
  · simpa [barycentric, monomial, Nat.factorial_succ] using integral_monomial 1 0 0 0
  · simpa [barycentric, monomial, Nat.factorial_succ] using integral_monomial 0 1 0 0
  · simpa [barycentric, monomial, Nat.factorial_succ] using integral_monomial 0 0 1 0
  · simpa [barycentric, monomial, Nat.factorial_succ] using integral_monomial 0 0 0 1

theorem firstMoment (t : Tet) (k : Fin 3) :
    (∫ p in carrier t, coord p k) = (volumeQ t : ℝ) * (centroidQ t k : ℝ) := by
  change (∫ p in (fun x => chart t x + point (t.vertex 0)) '' reference, coord p k) = _
  rw [integral_affine_image, chart_det]
  change _ * (∫ p in reference, coord (physicalPoint t p) k) = _
  simp_rw [coord_physicalPoint]
  have hi (i : Fin 4) : IntegrableOn (fun p => barycentric p i * (t.vertex i k : ℝ)) reference :=
    integrableOn_reference (((continuous_apply i).comp continuous_barycentric).mul continuous_const)
  rw [integral_finsetSum _ fun i _ => hi i]
  simp_rw [integral_mul_const, integral_weight]
  simp [volumeQ, centroidQ, Fin.sum_univ_four]
  ring

/-- Rational coefficients of an affine halfspace, evaluated in metres. -/
structure Plane where
  offset : ℚ
  normal : VecQ

def Plane.atQ (l : Plane) (v : VecQ) : ℚ := l.offset + dotQ l.normal v

def Plane.atPoint (l : Plane) (x : Point) : ℝ :=
  (l.offset : ℝ) + ∑ k, (l.normal k : ℝ) * coord x k

private theorem Plane.interpolate (l : Plane) (t : Tet) (p : Point) :
    l.atPoint (physicalPoint t p) = ∑ j, barycentric p j * (l.atQ (t.vertex j) : ℝ) := by
  simp [Plane.atPoint, coord_physicalPoint, Plane.atQ, dotQ, Fin.sum_univ_three, Fin.sum_univ_four,
    barycentric, Matrix.cons_val]
  ring

private theorem reference_nonneg {p : Point} (hp : p ∈ reference) (i : Fin 4) :
    0 ≤ barycentric p i := by
  obtain ⟨_, _, _, _⟩ := hp
  fin_cases i <;> simp [barycentric] <;> linarith

theorem Plane.nonneg_on_carrier (l : Plane) (t : Tet)
    (h : ∀ j, 0 ≤ l.atQ (t.vertex j)) {x : Point} (hx : x ∈ carrier t) : 0 ≤ l.atPoint x := by
  obtain ⟨p, hp, rfl⟩ := hx
  rw [l.interpolate]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (reference_nonneg hp i) (Rat.cast_nonneg.mpr (h i))

private def Plane.hyperplane (l : Plane) : AffineSubspace ℝ Point where
  carrier := {x | l.atPoint x = 0}
  smul_vsub_vadd_mem r x y z hx hy hz := by
    change l.atPoint (r * (x.1 - y.1) + z.1, r * (x.2.1 - y.2.1) + z.2.1,
      r * (x.2.2 - y.2.2) + z.2.2) = 0
    simp only [Set.mem_setOf_eq, Plane.atPoint, Fin.sum_univ_three, coord, Matrix.cons_val] at *
    linear_combination r * hx - r * hy + hz

private theorem Plane.null (l : Plane) (proper : ∃ p, l.atPoint p ≠ 0) :
    volume (l.hyperplane : Set Point) = 0 := by
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  letI : (volume : Measure Point).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  apply Measure.addHaar_affineSubspace
  intro h
  obtain ⟨x, hx⟩ := proper
  exact hx (show x ∈ l.hyperplane from h.symm ▸ AffineSubspace.mem_top _ _ _)

private theorem Plane.atPoint_point (l : Plane) (v : VecQ) : l.atPoint (point v) = (l.atQ v : ℝ) := by
  simp [Plane.atPoint, Plane.atQ, point, coord, dotQ, Fin.sum_univ_three, Matrix.cons_val]

/-- Opposite closed halfspaces separate the Lebesgue interiors. The witness
off the plane is needed to exclude the identically zero affine function. -/
theorem separated (a b : Tet) (l : Plane) (proper : ∃ v, l.atQ v ≠ 0)
    (ha : ∀ i, 0 ≤ l.atQ (a.vertex i)) (hb : ∀ j, l.atQ (b.vertex j) ≤ 0) :
    AEDisjoint volume (carrier a) (carrier b) := by
  apply measure_mono_null _ (l.null (by
    obtain ⟨v,hv⟩ := proper
    exact ⟨point v, by rw [l.atPoint_point]; exact_mod_cast hv⟩))
  rintro _ ⟨hx, ⟨p,hp,rfl⟩⟩
  change l.atPoint (physicalPoint b p) = 0
  apply le_antisymm _ (l.nonneg_on_carrier a ha hx)
  rw [l.interpolate]
  exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (reference_nonneg hp i)
    (Rat.cast_nonpos.mpr (hb i))

theorem separated_by_plane (a b : Tet) (l : Plane) (normal : l.normal ≠ 0)
    (ha : ∀ i, 0 ≤ l.atQ (a.vertex i)) (hb : ∀ j, l.atQ (b.vertex j) ≤ 0) :
    AEDisjoint volume (carrier a) (carrier b) := by
  apply separated _ _ l _ ha hb
  by_cases hz : l.offset = 0
  · have h : ∃ i, l.normal i ≠ 0 := by simpa [funext_iff] using normal
    obtain ⟨i,hi⟩ := h
    exact ⟨fun k => if i = k then 1 else 0, by simp [Plane.atQ, hz, dotQ, mul_ite, hi]⟩
  · exact ⟨0, by simp [Plane.atQ, dotQ, hz]⟩

/-- The four planes are normalized to one on the opposite corner and zero
on each of the three corners of their facet. -/
def Normalized (t : Tet) (l : Fin 4 → Plane) : Prop :=
  ∀ i j, (l i).atQ (t.vertex j) = if i = j then 1 else 0

private instance (t : Tet) (l : Fin 4 → Plane) : Decidable (Normalized t l) := by
  unfold Normalized; infer_instance

private theorem normalized_weight {t : Tet} {l : Fin 4 → Plane} (h : Normalized t l)
    (i : Fin 4) (p : Point) : (l i).atPoint (physicalPoint t p) = barycentric p i := by
  simp [Plane.interpolate, h i, apply_ite]

theorem mem_carrier_iff {t : Tet} {l : Fin 4 → Plane} (h : Normalized t l) (x : Point) :
    x ∈ carrier t ↔ ∀ i, 0 ≤ (l i).atPoint x := by
  constructor
  · rintro ⟨p,hp,rfl⟩ i
    rw [normalized_weight h]
    exact reference_nonneg hp i
  · let p := (chart t).symm (x - point (t.vertex 0))
    have px : physicalPoint t p = x := by simp [p, physicalPoint]
    rw [← px]
    simp_rw [normalized_weight h]
    intro sign
    have h₀ : 0 ≤ 1 - p.1 - p.2.1 - p.2.2 := sign 0
    exact ⟨p, ⟨sign 1, sign 2, sign 3, by linarith only [h₀]⟩, rfl⟩

theorem contained {parent child : Tet} {l : Fin 4 → Plane} (h : Normalized parent l)
    (vertices : ∀ i j, 0 ≤ (l i).atQ (child.vertex j)) : carrier child ⊆ carrier parent :=
  fun x hx => (mem_carrier_iff h x).mpr fun i => (l i).nonneg_on_carrier _ (vertices i) hx

private theorem reciprocal_products (u v w : VecQ) (i j : Fin 3) :
    dotQ (![crossQ v w, crossQ w u, crossQ u v] i) (![u,v,w] j) =
      if i = j then dotQ u (crossQ v w) else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [dotQ, crossQ, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.cons_val, Fin.ext_iff] <;> ring

private def reciprocal (t : Tet) (i : Fin 3) : VecQ :=
  let u := t.vertex 1 - t.vertex 0
  let v := t.vertex 2 - t.vertex 0
  let w := t.vertex 3 - t.vertex 0
  (signedDetQ t.vertex)⁻¹ • ![crossQ v w, crossQ w u, crossQ u v] i

/-- Normalized rational halfspaces from reciprocal edge vectors. -/
def facet (t : Tet) (i : Fin 4) : Plane :=
  let g := reciprocal t
  let n : VecQ := Fin.cases (-(g 0 + g 1 + g 2)) g i
  ⟨(if i = 0 then 1 else 0) - dotQ n (t.vertex 0), n⟩

private theorem dotQ_smul (r : ℚ) (a b : VecQ) : dotQ (r • a) b = r * dotQ a b := by
  simp only [dotQ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem dual_pair (t : Tet) (i j : Fin 3) :
    dotQ (reciprocal t i) (t.vertex j.succ - t.vertex 0) = if i = j then 1 else 0 := by
  let u := t.vertex 1 - t.vertex 0
  let v := t.vertex 2 - t.vertex 0
  let w := t.vertex 3 - t.vertex 0
  have e : t.vertex j.succ - t.vertex 0 = ![u,v,w] j := by fin_cases j <;> rfl
  rw [reciprocal, dotQ_smul, e, reciprocal_products u v w]
  split
  · exact inv_mul_cancel₀ t.nondegenerate
  · exact mul_zero _

private theorem dotQ_sub (a b c : VecQ) : dotQ a (b-c) = dotQ a b - dotQ a c := by
  simp only [dotQ, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem dotQ_sum_neg (a b c d : VecQ) :
    dotQ (-(a+b+c)) d = -(dotQ a d + dotQ b d + dotQ c d) := by
  simp only [dotQ, Pi.neg_apply, Pi.add_apply, neg_mul, add_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib]

/-- Reciprocal edge vectors give normalized facet equations for every
nonsingular rational tetrahedron. -/
theorem facet_normalized (t : Tet) : Normalized t (facet t) := by
  intro i j
  let n : VecQ := Fin.cases (-(reciprocal t 0 + reciprocal t 1 + reciprocal t 2)) (reciprocal t) i
  change (if i = 0 then 1 else 0) - dotQ n (t.vertex 0) + dotQ n (t.vertex j) = _
  rw [show (if i = 0 then 1 else 0) - dotQ n (t.vertex 0) + dotQ n (t.vertex j) =
      (if i = 0 then 1 else 0) + dotQ n (t.vertex j - t.vertex 0) by rw [dotQ_sub]; ring]
  cases j using Fin.cases with
  | zero => simp [dotQ]
  | succ j =>
    cases i using Fin.cases with
    | zero =>
      change 1 + dotQ (-(reciprocal t 0 + reciprocal t 1 + reciprocal t 2)) _ = _
      rw [dotQ_sum_neg, dual_pair, dual_pair, dual_pair]
      fin_cases j <;> decide +kernel
    | succ i =>
      change (if i.succ = 0 then 1 else 0) + dotQ (reciprocal t i) _ = _
      simp [dual_pair]

/-- Replacing one vertex gives the signed determinant numerator of its
barycentric coordinate, for either orientation of the parent tetrahedron. -/
theorem facet_atQ_eq_det_ratio (t : Tet) (i : Fin 4) (q : VecQ) :
    (facet t i).atQ q = signedDetQ (Function.update t.vertex i q) / signedDetQ t.vertex := by
  let u := t.vertex 1 - t.vertex 0
  let v := t.vertex 2 - t.vertex 0
  let w := t.vertex 3 - t.vertex 0
  let r := q - t.vertex 0
  let d := signedDetQ t.vertex
  have hd : d ≠ 0 := t.nondegenerate
  have num : signedDetQ (Function.update t.vertex i q) =
      ![dotQ (t.vertex 1-q) (crossQ (t.vertex 2-q) (t.vertex 3-q)), dotQ r (crossQ v w),
        dotQ u (crossQ r w), dotQ u (crossQ v r)] i := by fin_cases i <;> rfl
  have translated (x : VecQ) : x-q = (x-t.vertex 0)-r := by dsimp [r]; abel
  rw [num, eq_div_iff hd]
  let n : VecQ := Fin.cases (-(reciprocal t 0 + reciprocal t 1 + reciprocal t 2)) (reciprocal t) i
  change ((if i = 0 then 1 else 0) - dotQ n (t.vertex 0) + dotQ n q) * d = _
  rw [show (if i = 0 then 1 else 0) - dotQ n (t.vertex 0) + dotQ n q =
      (if i = 0 then 1 else 0) + dotQ n r by rw [dotQ_sub]; ring]
  have g (j : Fin 3) : dotQ (reciprocal t j) r =
      d⁻¹ * dotQ (![crossQ v w,crossQ w u,crossQ u v] j) r := dotQ_smul _ _ _
  fin_cases i
  · change (1 + dotQ (-(reciprocal t 0 + reciprocal t 1 + reciprocal t 2)) r) * d = _
    rw [dotQ_sum_neg, g, g, g, translated (t.vertex 1), translated (t.vertex 2), translated (t.vertex 3)]
    change (1 + -((d⁻¹ * dotQ (crossQ v w) r + d⁻¹ * dotQ (crossQ w u) r) + d⁻¹ * dotQ (crossQ u v) r)) * d =
      dotQ (u-r) (crossQ (v-r) (w-r))
    field_simp [hd]
    change dotQ u (crossQ v w) + -_ = _
    simp [dotQ, crossQ, Fin.sum_univ_three, Matrix.cons_val_two]
    ring
  all_goals
    change (0 + dotQ (reciprocal t _) r) * d = _
    rw [g, zero_add]
    field_simp [hd]
    simp [dotQ, crossQ, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.cons_val]
    ring


/-- The parent-sign branch in the integer orientation test multiplies the
normalized facet coordinate by a strictly positive absolute determinant. -/
theorem facet_orientation_eq_abs_det_mul (t : Tet) (i : Fin 4) (q : VecQ) :
    (if signedDetQ t.vertex < 0 then -signedDetQ (Function.update t.vertex i q)
     else signedDetQ (Function.update t.vertex i q)) =
      |signedDetQ t.vertex| * (facet t i).atQ q := by
  rw [facet_atQ_eq_det_ratio]
  split
  next h => rw [abs_of_neg h]; field_simp [t.nondegenerate]
  next h => rw [abs_of_nonneg (le_of_not_gt h)]; field_simp [t.nondegenerate]

def FacetSeparates (a b : Tet) : Prop := ∃ i, ∀ j, (facet a i).atQ (b.vertex j) ≤ 0

private instance (a b : Tet) : Decidable (FacetSeparates a b) := by
  unfold FacetSeparates; infer_instance

private theorem facet_separated (a b : Tet) (normalized : Normalized a (facet a)) (h : FacetSeparates a b) :
    AEDisjoint volume (carrier a) (carrier b) := by
  obtain ⟨i,hi⟩ := h
  exact separated a b (facet a i) ⟨a.vertex i, by simp [normalized i i]⟩
    (fun j => by rw [normalized i j]; split <;> decide) hi

theorem pairwise_of_facets {K : Type*} (t : K → Tet)
    (sep : ∀ a b, a ≠ b → FacetSeparates (t a) (t b) ∨ FacetSeparates (t b) (t a)) :
    Pairwise fun k l => AEDisjoint volume (carrier (t k)) (carrier (t l)) := by
  intro k l n
  rcases sep k l n with hl | hr
  · exact facet_separated _ _ (facet_normalized _) hl
  · exact (facet_separated _ _ (facet_normalized _) hr).symm

/-- The volume sum exhausts a parent only after containment and disjointness
of its physical children have been established. -/
theorem certifiedCover {K : Type*} (s : Finset K) (parent : Tet) (child : K → Tet)
    (inside : ∀ k ∈ s, carrier (child k) ⊆ carrier parent)
    (disj : Pairwise fun k l => AEDisjoint volume (carrier (child k)) (carrier (child l)))
    (total : ∑ k ∈ s, volumeQ (child k) = volumeQ parent) :
    carrier parent =ᵐ[volume] ⋃ k ∈ s, carrier (child k) := by
  have sub : (⋃ k ∈ s, carrier (child k)) ⊆ carrier parent := by
    simpa only [iUnion_subset_iff] using inside
  have finiteParent := (compact_carrier parent).measure_lt_top (μ := volume)
  have realSum := measureReal_biUnion_finset₀ (μ := volume) (s := s) (f := fun k => carrier (child k))
    (fun _ _ _ _ h => disj h) (fun k _ => (compact_carrier _).measurableSet.nullMeasurableSet)
    (fun k _ => (compact_carrier _).measure_lt_top.ne)
  simp only [realVolume] at realSum
  apply Filter.EventuallyEq.symm
  apply ae_eq_of_subset_of_measure_ge sub _ (s.measurableSet_biUnion
    fun k _ => (compact_carrier _).measurableSet).nullMeasurableSet finiteParent.ne
  apply (ENNReal.toReal_le_toReal finiteParent.ne (measure_ne_top_of_subset sub finiteParent.ne)).mp
  change volume.real _ ≤ volume.real _
  rw [realVolume, realSum, ← Rat.cast_sum, total]

/-- A finite pair of labelled meshes whose assigned children satisfy both
determinant accounts and the physical containment and disjointness checks. -/
structure Certificate {I J K : Type*} [DecidableEq I] [DecidableEq J] [Fintype K]
    (conductor : I → Tet) (field : J → Tet) (child : K → Tet) (row : K → I) (col : K → J) : Prop where
  insideRow : ∀ k, carrier (child k) ⊆ carrier (conductor (row k))
  insideCol : ∀ k, carrier (child k) ⊆ carrier (field (col k))
  disjoint : Pairwise fun k l => AEDisjoint volume (carrier (child k)) (carrier (child l))
  rowSum : ∀ i, ∑ k ∈ Finset.univ.filter (fun k => row k = i), volumeQ (child k) = volumeQ (conductor i)
  colSum : ∀ j, ∑ k ∈ Finset.univ.filter (fun k => col k = j), volumeQ (child k) = volumeQ (field j)

theorem Certificate.physicalOverlap {I J K : Type*} [DecidableEq I] [DecidableEq J] [Fintype K]
    {conductor : I → Tet} {field : J → Tet} {child : K → Tet} {row : K → I} {col : K → J}
    (h : Certificate conductor field child row col) (i : I) (j : J) :
    (carrier (conductor i) ∩ carrier (field j) : Set Point) =ᵐ[volume]
      ⋃ k ∈ Finset.univ.filter (fun k => row k = i ∧ col k = j), carrier (child k) := by
  have hr := certifiedCover _ _ _ (fun k hk => (Finset.mem_filter.mp hk).2 ▸ h.insideRow k)
    h.disjoint (h.rowSum i)
  have hc := certifiedCover _ _ _ (fun k hk => (Finset.mem_filter.mp hk).2 ▸ h.insideCol k)
    h.disjoint (h.colSum j)
  have unique : ∀ᵐ x ∂volume, ∀ k l, x ∈ carrier (child k) → x ∈ carrier (child l) → k = l := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => ?_
    by_cases e : k = l
    · exact ae_of_all _ fun _ _ _ => e
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (h.disjoint e).eq] with x hx a b
      exact (hx ⟨a,b⟩).elim
  filter_upwards [hr,hc,unique] with x hrow hcol uniq
  apply propext
  change (x ∈ carrier (conductor i)) = (x ∈ ⋃ k ∈ Finset.univ.filter (fun k => row k = i), carrier (child k)) at hrow
  change (x ∈ carrier (field j)) = (x ∈ ⋃ k ∈ Finset.univ.filter (fun k => col k = j), carrier (child k)) at hcol
  change (x ∈ carrier (conductor i) ∧ x ∈ carrier (field j)) ↔
    x ∈ ⋃ k ∈ Finset.univ.filter (fun k => row k = i ∧ col k = j), carrier (child k)
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop] at hrow hcol ⊢
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨k,hk,ak⟩ := hrow.mp a
    obtain ⟨l,hl,bl⟩ := hcol.mp b
    obtain rfl := uniq k l ak bl
    exact ⟨k,⟨hk,hl⟩,ak⟩
  · rintro ⟨k,⟨rfl,rfl⟩,hx⟩
    exact ⟨h.insideRow k hx, h.insideCol k hx⟩

/-- Each premise is a finite rational vertex, halfspace, or determinant check
when the meshes are finite. Either member of a child pair may supply the separating facet. -/
theorem Certificate.ofFacetChecks {I J K : Type*} [DecidableEq I] [DecidableEq J] [Fintype K]
    {conductor : I → Tet} {field : J → Tet} {child : K → Tet} {row : K → I} {col : K → J}
    (rowInside : ∀ k i j, 0 ≤ (facet (conductor (row k)) i).atQ ((child k).vertex j))
    (colInside : ∀ k i j, 0 ≤ (facet (field (col k)) i).atQ ((child k).vertex j))
    (sep : ∀ k l, k ≠ l → FacetSeparates (child k) (child l) ∨ FacetSeparates (child l) (child k))
    (rows : ∀ i, ∑ k ∈ Finset.univ.filter (fun k => row k = i), volumeQ (child k) = volumeQ (conductor i))
    (cols : ∀ j, ∑ k ∈ Finset.univ.filter (fun k => col k = j), volumeQ (child k) = volumeQ (field j)) :
    Certificate conductor field child row col where
  insideRow k := contained (facet_normalized _) (rowInside k)
  insideCol k := contained (facet_normalized _) (colInside k)
  disjoint := pairwise_of_facets _ sep
  rowSum := rows
  colSum := cols

/-- Integration on the union of finitely many closed tetrahedra with null
pairwise intersections is additive for every continuous scalar field. -/
theorem integral_children {K : Type*} [Countable K] (child : K → Tet)
    (hd : Pairwise fun k l => AEDisjoint volume (carrier (child k)) (carrier (child l)))
    (s : Finset K) (f : Point → ℝ) (hf : Continuous f) :
    (∫ x in ⋃ k ∈ s, carrier (child k), f x) = ∑ k ∈ s, ∫ x in carrier (child k), f x := by
  classical
  have hi (k : K) : IntegrableOn f (carrier (child k)) :=
    hf.continuousOn.integrableOn_compact (compact_carrier _)
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have disj : AEDisjoint volume (carrier (child k)) (⋃ l ∈ s, carrier (child l)) := by
      simp only [AEDisjoint.iUnion_right_iff]
      exact fun l hl => hd (fun e => hk (e ▸ hl))
    rw [Finset.set_biUnion_insert, setIntegral_union₀ disj
      (s.measurableSet_biUnion fun l _ => (compact_carrier _).measurableSet).nullMeasurableSet
      (hi k) (integrableOn_finset_iUnion.mpr fun l _ => hi l), ih, Finset.sum_insert hk]

namespace Fixture

/-- Two independent bisections of the six-metre axis tetrahedron and their five common children. -/
def O : VecQ := ![0,0,0]
def B : VecQ := ![6,0,0]
def C : VecQ := ![0,6,0]
def D : VecQ := ![0,0,6]
def M : VecQ := ![3,0,0]
def N : VecQ := ![0,3,0]
def P : VecQ := ![2,2,0]

def conductor (i : Fin 2) : Tet :=
  ⟨![![O,M,C,D], ![M,B,C,D]] i, by fin_cases i <;> decide +kernel⟩
def field (j : Fin 2) : Tet :=
  ⟨![![O,B,N,D], ![N,B,C,D]] j, by fin_cases j <;> decide +kernel⟩
def child (k : Fin 5) : Tet :=
  ⟨![![O,M,P,D], ![O,P,N,D], ![N,P,C,D], ![M,B,P,D], ![P,B,C,D]] k,
    by fin_cases k <;> decide +kernel⟩

def row : Fin 5 → Fin 2 := ![0,0,0,1,1]
def col : Fin 5 → Fin 2 := ![0,0,1,0,1]

theorem conductorDisjoint :
    Pairwise fun i j => AEDisjoint volume (carrier (conductor i)) (carrier (conductor j)) :=
  pairwise_of_facets _ (by decide +kernel)

theorem fieldDisjoint :
    Pairwise fun i j => AEDisjoint volume (carrier (field i)) (carrier (field j)) :=
  pairwise_of_facets _ (by decide +kernel)

theorem childDisjoint :
    Pairwise fun k l => AEDisjoint volume (carrier (child k)) (carrier (child l)) :=
  pairwise_of_facets _ (by decide +kernel)

theorem certificate : Certificate conductor field child row col :=
  Certificate.ofFacetChecks (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem parentVolumes : (∀ i, volumeQ (conductor i) = 18) ∧ (∀ j, volumeQ (field j) = 18) := by decide +kernel

/-- Every closed conductor/field intersection has the certified tetrahedra
as its physical common refinement, up to product Lebesgue null sets. -/
theorem physicalOverlap (i j : Fin 2) :
    (carrier (conductor i) ∩ carrier (field j) : Set Point) =ᵐ[volume]
      ⋃ k ∈ Finset.univ.filter (fun k => row k = i ∧ col k = j), carrier (child k) :=
  certificate.physicalOverlap i j

theorem overlapVolume (i j : Fin 2) :
    volume.real (carrier (conductor i) ∩ carrier (field j)) = if i = j then 12 else 6 := by
  rw [measureReal_congr (physicalOverlap i j), measureReal_biUnion_finset₀
    (fun _ _ _ _ h => childDisjoint h) (fun k _ => (compact_carrier _).measurableSet.nullMeasurableSet)
    (fun k _ => (compact_carrier _).measure_lt_top.ne)]
  simp_rw [realVolume]
  have h : ∀ i j : Fin 2, ∑ k ∈ Finset.univ.filter (fun k => row k = i ∧ col k = j), volumeQ (child k) =
      if i = j then 12 else 6 := by decide +kernel
  simpa only [Rat.cast_sum, apply_ite, Rat.cast_ofNat] using congrArg (fun q : ℚ => (q : ℝ)) (h i j)

theorem overlapIntegral (i j : Fin 2) (f : Point → ℝ) (hf : Continuous f) :
    (∫ x in carrier (conductor i) ∩ carrier (field j), f x) =
      ∑ k ∈ Finset.univ.filter (fun k => row k = i ∧ col k = j),
        ∫ x in carrier (child k), f x := by
  rw [setIntegral_congr_set (physicalOverlap i j)]
  exact integral_children _ childDisjoint _ _ hf

theorem conductorCover (i : Fin 2) :
    carrier (conductor i) =ᵐ[volume] ⋃ k ∈ Finset.univ.filter (fun k => row k = i), carrier (child k) :=
  certifiedCover _ _ _ (fun k hk => (Finset.mem_filter.mp hk).2 ▸ certificate.insideRow k)
    childDisjoint (certificate.rowSum i)

theorem fieldCover (j : Fin 2) :
    carrier (field j) =ᵐ[volume] ⋃ k ∈ Finset.univ.filter (fun k => col k = j), carrier (child k) :=
  certifiedCover _ _ _ (fun k hk => (Finset.mem_filter.mp hk).2 ▸ certificate.insideCol k)
    childDisjoint (certificate.colSum j)

private theorem labelledUnion (owner : Fin 5 → Fin 2) :
    (⋃ i, ⋃ k ∈ Finset.univ.filter (fun k => owner k = i), carrier (child k)) =
      ⋃ k, carrier (child k) := by
  ext x
  simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  constructor
  · rintro ⟨_,k,_,hx⟩
    exact ⟨k,hx⟩
  · rintro ⟨k,hx⟩
    exact ⟨owner k,k,rfl,hx⟩

theorem domainsAgree : (⋃ i, carrier (conductor i)) =ᵐ[volume] ⋃ j, carrier (field j) := by
  have a := Filter.EventuallyEq.iUnion conductorCover
  have b := Filter.EventuallyEq.iUnion fieldCover
  rw [labelledUnion] at a b
  exact a.trans b.symm

end Fixture

end

end Max.AffineTetrahedralOverlap

/-- info: 'Max.AffineTetrahedralOverlap.realVolume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AffineTetrahedralOverlap.realVolume

/-- info: 'Max.AffineTetrahedralOverlap.firstMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AffineTetrahedralOverlap.firstMoment

/-- info: 'Max.AffineTetrahedralOverlap.separated_by_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AffineTetrahedralOverlap.separated_by_plane

/-- info: 'Max.AffineTetrahedralOverlap.Certificate.ofFacetChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AffineTetrahedralOverlap.Certificate.ofFacetChecks

/-- info: 'Max.AffineTetrahedralOverlap.Certificate.physicalOverlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AffineTetrahedralOverlap.Certificate.physicalOverlap

/-- info: 'Max.AffineTetrahedralOverlap.Fixture.physicalOverlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AffineTetrahedralOverlap.Fixture.physicalOverlap

/-- info: 'Max.AffineTetrahedralOverlap.Fixture.overlapVolume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AffineTetrahedralOverlap.Fixture.overlapVolume

/-- info: 'Max.AffineTetrahedralOverlap.Fixture.overlapIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AffineTetrahedralOverlap.Fixture.overlapIntegral

/-- info: 'Max.AffineTetrahedralOverlap.Fixture.domainsAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AffineTetrahedralOverlap.Fixture.domainsAgree

/-- info: 'Max.AffineTetrahedralOverlap.facet_atQ_eq_det_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AffineTetrahedralOverlap.facet_atQ_eq_det_ratio

/-- info: 'Max.AffineTetrahedralOverlap.facet_orientation_eq_abs_det_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AffineTetrahedralOverlap.facet_orientation_eq_abs_det_mul
