import Max.Remeshing.AffineTetrahedralOverlap
import Max.Generated.TetrahedralSource

/-! Kernel replay for the integer vertices, facets, and affine moments of the
common-refinement fixture. -/

namespace Max.AffineTetrahedralNative

open Aeneas Aeneas.Std Result WP MeasureTheory TetrahedronMoments
open AffineTetrahedralOverlap
open MaxTetrahedralSource.tetrahedral.kernel (Geometry pair_component scale_moments)

set_option autoImplicit false

abbrev PointWords := Std.Array I16 3#usize
abbrev VertexWords := Std.Array PointWords 4#usize
abbrev MomentWords := Std.Array I128 4#usize
abbrev CoefficientWords := Std.Array I32 4#usize

def wordAt {α : Type} {n : Usize} (words : Std.Array α n) (i : Fin n.val) : α :=
  words.val[i.val]'(words.property.symm ▸ i.isLt)

def decodePoint (p : PointWords) : VecQ := fun i => (wordAt p i).val

def decodeVertices (v : VertexWords) : Vertices := fun i => decodePoint (wordAt v i)

def decodeMoments (m : MomentWords) (i : Fin 4) : ℤ := (wordAt m i).val

def decodeResult {α β : Type} (decode : α → β) (result : Result α) : Option β :=
  match result with
  | .ok value => some (decode value)
  | _ => none

inductive FixtureTet where
  | conductor (i : Fin 2)
  | field (j : Fin 2)
  | child (k : Fin 5)

def rationalTet : FixtureTet → Tet
  | .conductor i => Fixture.conductor i
  | .field j => Fixture.field j
  | .child k => Fixture.child k

private def pointWords (x y z : I16) : PointWords := Std.Array.make 3#usize [x, y, z]

-- The vertex indices are O, B, C, D, M, N, P.
private def cornerWords (k : Fin 7) : PointWords :=
  ![pointWords 0#i16 0#i16 0#i16, pointWords 6#i16 0#i16 0#i16,
    pointWords 0#i16 6#i16 0#i16, pointWords 0#i16 0#i16 6#i16,
    pointWords 3#i16 0#i16 0#i16, pointWords 0#i16 3#i16 0#i16,
    pointWords 2#i16 2#i16 0#i16] k

private def corner : FixtureTet → Fin 4 → Fin 7
  | .conductor i => ![![0, 4, 2, 3], ![4, 1, 2, 3]] i
  | .field j => ![![0, 1, 5, 3], ![5, 1, 2, 3]] j
  | .child k => ![![0, 4, 6, 3], ![0, 6, 5, 3], ![5, 6, 2, 3], ![4, 1, 6, 3], ![6, 1, 2, 3]] k

def vertices (t : FixtureTet) : VertexWords :=
  Std.Array.make 4#usize (List.ofFn fun i => cornerWords (corner t i))

private def signedVolume : FixtureTet → I64
  | .conductor _ => 108#i64
  | .field _ => 108#i64
  | .child k => ![36#i64, 36#i64, 36#i64, 36#i64, 72#i64] k

def geometry (t : FixtureTet) : Geometry := ⟨vertices t, signedVolume t⟩

private def momentWords (m₀ mx my mz : I128) : MomentWords :=
  Std.Array.make 4#usize [m₀, mx, my, mz]

def moments : FixtureTet → MomentWords
  | .conductor i => ![momentWords 432#i128 324#i128 648#i128 648#i128,
      momentWords 432#i128 972#i128 648#i128 648#i128] i
  | .field j => ![momentWords 432#i128 648#i128 324#i128 648#i128,
      momentWords 432#i128 648#i128 972#i128 648#i128] j
  | .child k => ![momentWords 144#i128 180#i128 72#i128 216#i128,
      momentWords 144#i128 72#i128 180#i128 216#i128,
      momentWords 144#i128 72#i128 396#i128 216#i128,
      momentWords 144#i128 396#i128 72#i128 216#i128,
      momentWords 288#i128 576#i128 576#i128 432#i128] k

/-- The captured constructor accepts the four parents and five refinement pieces. -/
theorem geometry_new (t : FixtureTet) :
    Geometry.new (vertices t) = ok (some (geometry t)) := by
  cases t <;> rename_i i <;> fin_cases i <;> rfl

theorem vertices_decode (t : FixtureTet) :
    ∀ i j, decodeVertices (geometry t).vertices i j = (rationalTet t).vertex i j := by
  cases t <;> rename_i i <;> fin_cases i <;> decide +kernel

theorem signed_volume_decode (t : FixtureTet) :
    let determinant := (geometry t).signed_volume6.val
    0 < determinant ∧ (determinant : ℚ) = signedDetQ (rationalTet t).vertex := by
  cases t <;> rename_i i <;> fin_cases i <;> decide +kernel

theorem volume6_run (t : FixtureTet) :
    Geometry.volume6 (geometry t) = ok (geometry t).signed_volume6 := by
  cases t <;> rename_i i <;> fin_cases i <;> rfl

def volume6Count (t : FixtureTet) : ℤ :=
  (decodeResult IScalar.val (Geometry.volume6 (geometry t))).getD 0

theorem moments24_run (t : FixtureTet) :
    Geometry.moments24 (geometry t) = ok (moments t) := by
  cases t <;> rename_i i <;> fin_cases i <;> rfl

/-- Twenty-four times the affine coordinate integrals in the order 1, x, y, z. -/
def momentQ (t : Tet) : Fin 4 → ℚ :=
  Fin.cases (4 * |signedDetQ t.vertex|) (fun j => |signedDetQ t.vertex| * ∑ i, t.vertex i j)

theorem moments_decode (t : FixtureTet) :
    ∀ i, (decodeMoments (moments t) i : ℚ) = momentQ (rationalTet t) i := by
  cases t <;> rename_i i <;> fin_cases i <;> decide +kernel

theorem moments_volume (t : FixtureTet) :
    (decodeMoments (moments t) 0 : ℝ) = 24 * volume.real (carrier (rationalTet t)) := by
  rw [realVolume]
  exact_mod_cast (show (decodeMoments (moments t) 0 : ℚ) = 24 * volumeQ (rationalTet t) from
    calc
      _ = 4 * |signedDetQ (rationalTet t).vertex| := moments_decode t 0
      _ = _ := by unfold volumeQ; ring)

theorem moments_first (t : FixtureTet) (i : Fin 3) :
    (decodeMoments (moments t) i.succ : ℝ) = 24 * (∫ p in carrier (rationalTet t), coord p i) := by
  rw [firstMoment]
  exact_mod_cast (show (decodeMoments (moments t) i.succ : ℚ) =
      24 * (volumeQ (rationalTet t) * centroidQ (rationalTet t) i) from
    calc
      _ = |signedDetQ (rationalTet t).vertex| * ∑ j, (rationalTet t).vertex j i :=
        moments_decode t i.succ
      _ = _ := by unfold volumeQ centroidQ; ring)

private def facetIndex (i : Fin 4) : Usize :=
  Usize.ofNat i.val (by have := i.isLt; scalar_tac)

private theorem facet_corner (t : FixtureTet) :
    ∀ (i : Fin 4) (k : Fin 7),
      decodeResult (fun w : I64 => (w.val : ℚ))
        (Geometry.facet_orientation (geometry t) (facetIndex i) (cornerWords k)) =
        some (|signedDetQ (rationalTet t).vertex| *
          (facet (rationalTet t) i).atQ (decodePoint (cornerWords k))) := by
  cases t <;> rename_i i <;> fin_cases i <;> decide +kernel

private theorem vertex_wordAt (t : FixtureTet) (i : Fin 4) :
    wordAt (geometry t).vertices i = cornerWords (corner t i) := by
  fin_cases i <;> rfl

def orientedFacet (parent other : FixtureTet) (i j : Fin 4) : Result I64 :=
  Geometry.facet_orientation (geometry parent) (facetIndex i) (wordAt (geometry other).vertices j)

/-- The replacement determinant decodes to the rational facet coordinate
multiplied by the absolute parent determinant. -/
theorem facet_orientation_exact (parent other : FixtureTet) (i j : Fin 4) :
    decodeResult (fun w : I64 => (w.val : ℚ)) (orientedFacet parent other i j) =
      some (|signedDetQ (rationalTet parent).vertex| *
        (facet (rationalTet parent) i).atQ ((rationalTet other).vertex j)) := by
  have h := facet_corner parent i (corner other j)
  rw [← vertex_wordAt other j] at h
  have point : decodePoint (wordAt (geometry other).vertices j) =
      (rationalTet other).vertex j := funext (vertices_decode other j)
  simpa only [orientedFacet, point] using h

def ContainsByFacets (parent other : FixtureTet) : Prop :=
  ∀ i j, ∃ w : I64, orientedFacet parent other i j = ok w ∧ 0 ≤ w.val

def SeparatesByFacet (parent other : FixtureTet) : Prop :=
  ∃ i, ∀ j, ∃ w : I64, orientedFacet parent other i j = ok w ∧ w.val ≤ 0

private def facetSign (test : ℤ → Bool) (parent other : FixtureTet) (i j : Fin 4) : Bool :=
  (decodeResult (fun w : I64 => test w.val) (orientedFacet parent other i j)).getD false

private theorem checked_sign {p : ℤ → Prop} [DecidablePred p]
    (parent other : FixtureTet) (i j : Fin 4)
    (h : facetSign (fun v => decide (p v)) parent other i j = true) :
    ∃ w : I64, orientedFacet parent other i j = ok w ∧ p w.val := by
  cases run : orientedFacet parent other i j with
  | ok w => exact ⟨w, rfl, by simpa [facetSign, decodeResult, run] using h⟩
  | fail e => simp [facetSign, decodeResult, run] at h
  | div => simp [facetSign, decodeResult, run] at h

private theorem contains_checked (parent other : FixtureTet)
    (h : ∀ i j, facetSign (fun v => decide (0 ≤ v)) parent other i j = true) :
    ContainsByFacets parent other := by
  exact fun i j => checked_sign parent other i j (h i j)

private theorem separates_checked (parent other : FixtureTet)
    (h : ∃ i, ∀ j, facetSign (fun v => decide (v ≤ 0)) parent other i j = true) :
    SeparatesByFacet parent other := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, fun j => checked_sign parent other i j (hi j)⟩

theorem conductor_contains_child (k : Fin 5) :
    ContainsByFacets (.conductor (Fixture.row k)) (.child k) :=
  contains_checked _ _ ((show ∀ (t : Fin 5) i j,
    facetSign (fun v => decide (0 ≤ v)) (.conductor (Fixture.row t)) (.child t) i j = true
    by decide +kernel) k)

theorem field_contains_child (k : Fin 5) :
    ContainsByFacets (.field (Fixture.col k)) (.child k) :=
  contains_checked _ _ ((show ∀ (t : Fin 5) i j,
    facetSign (fun v => decide (0 ≤ v)) (.field (Fixture.col t)) (.child t) i j = true
    by decide +kernel) k)

theorem conductor_separating_facet : SeparatesByFacet (.conductor 0) (.conductor 1) :=
  separates_checked _ _ (by decide +kernel)

theorem field_separating_facet : SeparatesByFacet (.field 0) (.field 1) :=
  separates_checked _ _ (by decide +kernel)

theorem child_separating_facets (k l : Fin 5) (distinct : k ≠ l) :
    SeparatesByFacet (.child k) (.child l) ∨ SeparatesByFacet (.child l) (.child k) := by
  have h : ∀ (a b : Fin 5), a ≠ b →
      (∃ i, ∀ j, facetSign (fun v => decide (v ≤ 0)) (.child a) (.child b) i j = true) ∨
      (∃ i, ∀ j, facetSign (fun v => decide (v ≤ 0)) (.child b) (.child a) i j = true) := by
    decide +kernel
  exact (h k l distinct).imp (separates_checked _ _) (separates_checked _ _)

private theorem facet_value_of_run {parent other : FixtureTet} {i j : Fin 4} {w : I64}
    (run : orientedFacet parent other i j = ok w) :
    (w.val : ℚ) = |signedDetQ (rationalTet parent).vertex| *
      (facet (rationalTet parent) i).atQ ((rationalTet other).vertex j) := by
  simpa only [run, decodeResult, Option.some.injEq] using facet_orientation_exact parent other i j

private theorem contained_of_checked {parent other : FixtureTet} (h : ContainsByFacets parent other) :
    carrier (rationalTet other) ⊆ carrier (rationalTet parent) := by
  apply contained (facet_normalized _)
  intro i j
  obtain ⟨w, run, sign⟩ := h i j
  have qSign : 0 ≤ (w.val : ℚ) := by exact_mod_cast sign
  rw [facet_value_of_run run] at qSign
  exact nonneg_of_mul_nonneg_right qSign (abs_pos.mpr (rationalTet parent).nondegenerate)

private theorem separated_of_checked {parent other : FixtureTet} (h : SeparatesByFacet parent other) :
    FacetSeparates (rationalTet parent) (rationalTet other) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, fun j => ?_⟩
  obtain ⟨w, run, sign⟩ := hi j
  have qSign : (w.val : ℚ) ≤ 0 := by exact_mod_cast sign
  rw [facet_value_of_run run] at qSign
  exact nonpos_of_mul_nonpos_right qSign (abs_pos.mpr (rationalTet parent).nondegenerate)

theorem row_volume6_sum : ∀ i : Fin 2,
    ∑ k ∈ Finset.univ.filter (fun k => Fixture.row k = i), volume6Count (.child k) =
      volume6Count (.conductor i) := by
  decide +kernel

theorem col_volume6_sum : ∀ j : Fin 2,
    ∑ k ∈ Finset.univ.filter (fun k => Fixture.col k = j), volume6Count (.child k) =
      volume6Count (.field j) := by
  decide +kernel

private theorem volumeQ_of_word (t : FixtureTet) :
    volumeQ (rationalTet t) = (volume6Count t : ℚ) / 6 := by
  obtain ⟨positive, decoded⟩ := signed_volume_decode t
  rw [volumeQ, ← decoded, abs_of_pos (a := ((geometry t).signed_volume6.val : ℚ))]
  · simp [volume6Count, volume6_run, decodeResult]
  exact_mod_cast positive

private theorem volume_sum_to_rational (parent : FixtureTet) {s : Finset (Fin 5)}
    (h : ∑ k ∈ s, volume6Count (.child k) = volume6Count parent) :
    ∑ k ∈ s, volumeQ (Fixture.child k) = volumeQ (rationalTet parent) := by
  calc
    _ = ∑ k ∈ s, (volume6Count (.child k) : ℚ) / 6 :=
      Finset.sum_congr rfl fun k _ => volumeQ_of_word (.child k)
    _ = _ := by rw [← Finset.sum_div, ← Int.cast_sum, h, volumeQ_of_word]

/-- The native facet signs and volume words certify the physical common refinement. -/
theorem physical_certificate_of_native :
    Certificate Fixture.conductor Fixture.field Fixture.child Fixture.row Fixture.col where
  insideRow k := contained_of_checked (parent := .conductor (Fixture.row k)) (other := .child k)
    (conductor_contains_child k)
  insideCol k := contained_of_checked (parent := .field (Fixture.col k)) (other := .child k)
    (field_contains_child k)
  disjoint := pairwise_of_facets Fixture.child fun k l distinct =>
    (child_separating_facets k l distinct).imp
      (separated_of_checked (parent := .child k) (other := .child l))
      (separated_of_checked (parent := .child l) (other := .child k))
  rowSum i := volume_sum_to_rational (.conductor i) (row_volume6_sum i)
  colSum j := volume_sum_to_rational (.field j) (col_volume6_sum j)

private theorem fits_i128 {x : ℤ} (bound : |x| ≤ (2 ^ 108 : ℤ)) :
    I128.min ≤ x ∧ x ≤ I128.max := by
  rw [abs_le] at bound
  rw [I128.min_eq, I128.max_eq]
  omega

private theorem product_bound (m : I128) (c : I32) (hm : |m.val| ≤ (2 ^ 75 : ℤ)) :
    |m.val * c.val| ≤ (2 ^ 106 : ℤ) := by
  have hc : |c.val| ≤ (2 ^ 31 : ℤ) := by
    rw [abs_le]
    have hlo : -(2 ^ 31 : ℤ) ≤ c.val := c.hmin
    have hhi : c.val < (2 ^ 31 : ℤ) := c.hmax
    omega
  rw [abs_mul]
  exact mul_le_mul hm hc (abs_nonneg _) (by decide)

private theorem multiply_i128_i32 (m : I128) (c : I32) (bound : |m.val| ≤ (2 ^ 75 : ℤ)) :
    ∃ p : I128, m * IScalar.cast .I128 c = ok p ∧
      p.val = m.val * c.val ∧ |p.val| ≤ (2 ^ 106 : ℤ) := by
  have widen : (IScalar.cast .I128 c).val = c.val :=
    IScalar.val_mod_pow_greater_numBits .I128 c (by decide)
  have safe : I128.min ≤ m.val * (IScalar.cast .I128 c).val ∧
      m.val * (IScalar.cast .I128 c).val ≤ I128.max := by
    rw [widen]
    exact fits_i128 ((product_bound m c bound).trans (by decide))
  obtain ⟨p, run, value⟩ := spec_imp_exists (I128.mul_spec safe.1 safe.2)
  have exactValue : p.val = m.val * c.val := value.trans (congrArg (m.val * ·) widen)
  exact ⟨p, run, exactValue, exactValue ▸ product_bound m c bound⟩

private theorem read_four {α : Type} (words : Std.Array α 4#usize) (index : Usize)
    (i : Fin 4) (value : index.val = i.val) : words.index_usize index = ok (wordAt words i) := by
  have h : index.val < words.val.length := by
    rw [words.property, value]
    exact i.isLt
  simp only [Std.Array.index_usize, Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem h, wordAt]
  congr 3

private theorem add_i128 (a b : I128) {budgetA budgetB : ℤ}
    (ha : |a.val| ≤ budgetA) (hb : |b.val| ≤ budgetB) (budget : budgetA + budgetB ≤ 2 ^ 108) :
    ∃ s : I128, a + b = ok s ∧ s.val = a.val + b.val ∧ |s.val| ≤ budgetA + budgetB := by
  have bound := (abs_add_le a.val b.val).trans (add_le_add ha hb)
  have safe := fits_i128 (bound.trans budget)
  obtain ⟨s, run, value⟩ := spec_imp_exists (I128.add_spec safe.1 safe.2)
  exact ⟨s, run, value, value ▸ bound⟩

/-- The captured contraction executes exactly for bounded moment words and
every signed 32-bit coefficient row. -/
theorem pair_component_bounded (m : MomentWords) (c : CoefficientWords)
    (bound : ∀ i, |decodeMoments m i| ≤ (2 ^ 75 : ℤ)) :
    ∃ w : I128, pair_component m c = ok w ∧
      w.val = ∑ i, decodeMoments m i * (wordAt c i).val := by
  have product (i : Fin 4) := multiply_i128_i32 (wordAt m i) (wordAt c i) (bound i)
  obtain ⟨p₀, run₀, value₀, bound₀⟩ := product 0
  obtain ⟨p₁, run₁, value₁, bound₁⟩ := product 1
  obtain ⟨p₂, run₂, value₂, bound₂⟩ := product 2
  obtain ⟨p₃, run₃, value₃, bound₃⟩ := product 3
  obtain ⟨s₁, add₁, sum₁, fits₁⟩ := add_i128 p₀ p₁ bound₀ bound₁ (by decide)
  obtain ⟨s₂, add₂, sum₂, fits₂⟩ := add_i128 s₁ p₂ fits₁ bound₂ (by decide)
  obtain ⟨s₃, add₃, sum₃, _⟩ := add_i128 s₂ p₃ fits₂ bound₃ (by decide)
  refine ⟨s₃, ?_, ?_⟩
  · simp only [pair_component,
      read_four m 0#usize 0 rfl, read_four m 1#usize 1 rfl,
      read_four m 2#usize 2 rfl, read_four m 3#usize 3 rfl,
      read_four c 0#usize 0 rfl, read_four c 1#usize 1 rfl,
      read_four c 2#usize 2 rfl, read_four c 3#usize 3 rfl,
      bind_tc_ok, lift, run₀, run₁, run₂, run₃, add₁, add₂, add₃]
  · simp only [sum₃, sum₂, sum₁, value₀, value₁, value₂, value₃, Fin.sum_univ_four, decodeMoments]

/-- The captured adjoint scales each bounded moment word exactly by a signed
32-bit current count. -/
theorem scale_moments_bounded (m : MomentWords) (c : I32)
    (bound : ∀ i, |decodeMoments m i| ≤ (2 ^ 75 : ℤ)) :
    ∃ values : MomentWords, scale_moments m c = ok values ∧
      ∀ i, decodeMoments values i = decodeMoments m i * c.val := by
  have product (i : Fin 4) := multiply_i128_i32 (wordAt m i) c (bound i)
  obtain ⟨p₀, run₀, value₀, _⟩ := product 0
  obtain ⟨p₁, run₁, value₁, _⟩ := product 1
  obtain ⟨p₂, run₂, value₂, _⟩ := product 2
  obtain ⟨p₃, run₃, value₃, _⟩ := product 3
  refine ⟨momentWords p₀ p₁ p₂ p₃, ?_, ?_⟩
  · simp only [scale_moments, momentWords,
      read_four m 0#usize 0 rfl, read_four m 1#usize 1 rfl,
      read_four m 2#usize 2 rfl, read_four m 3#usize 3 rfl,
      bind_tc_ok, lift, run₀, run₁, run₂, run₃]
  · intro i
    fin_cases i <;> first | exact value₀ | exact value₁ | exact value₂ | exact value₃

private def coefficientWords (c x y z : I32) : CoefficientWords := Std.Array.make 4#usize [c, x, y, z]

/-- Physical Cartesian field coefficients at count scale one.
The factor of six is part of the manufactured field. -/
def fieldCoefficients (j : Fin 2) (a : Fin 3) : CoefficientWords :=
  ![![coefficientWords 6#i32 0#i32 12#i32 6#i32,
      coefficientWords 12#i32 (-12)#i32 0#i32 0#i32, coefficientWords 6#i32 (-6)#i32 0#i32 0#i32],
    ![coefficientWords 18#i32 0#i32 12#i32 6#i32,
      coefficientWords 36#i32 (-12)#i32 0#i32 0#i32, coefficientWords 18#i32 (-6)#i32 0#i32 0#i32]] j a

/-- The Cartesian current counts, at scale two, for each electrode drive sign. -/
def currentCount (positive : Bool) (i : Fin 2) (a : Fin 3) : I32 :=
  if positive then ![![0#i32, 15#i32, (-15)#i32], ![0#i32, 3#i32, (-3)#i32]] i a
  else ![![0#i32, (-4)#i32, 4#i32], ![0#i32, (-2)#i32, 2#i32]] i a

theorem pair_component_fixture : ∀ (k : Fin 5) (a : Fin 3),
    let coefficients := fieldCoefficients (Fixture.col k) a
    let childMoments := moments (.child k)
    decodeResult IScalar.val (pair_component childMoments coefficients) =
      some (∑ m, decodeMoments childMoments m * (wordAt coefficients m).val) := by
  decide +kernel

theorem scale_moments_fixture (positive : Bool) : ∀ (k : Fin 5) (a : Fin 3),
    let current := currentCount positive (Fixture.row k) a
    let childMoments := moments (.child k)
    decodeResult (fun values => values.val.map IScalar.val) (scale_moments childMoments current) =
      some (childMoments.val.map fun m => m.val * current.val) := by
  cases positive <;> decide +kernel

end Max.AffineTetrahedralNative
