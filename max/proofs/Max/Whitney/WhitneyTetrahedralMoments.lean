import Max.Remeshing.AffineTetrahedralOverlap
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Algebra.Algebra.Bilinear

/-! Physical Whitney one-form pairings on certified tetrahedral overlaps. -/

namespace Max.WhitneyTetrahedralMoments

open MeasureTheory TetrahedronMoments AffineTetrahedralOverlap

set_option autoImplicit false

abbrev Vec := Fin 3 → ℝ

private def edgeCofactors (t : Tet) : Fin 3 → VecQ :=
  let u := t.vertex 1 - t.vertex 0
  let v := t.vertex 2 - t.vertex 0
  let w := t.vertex 3 - t.vertex 0
  ![crossProduct v w, crossProduct w u, crossProduct u v]

/-- Native Cartesian gradient numerators in the order of the four parent vertices. -/
def gradientNumeratorQ (t : Tet) (i : Fin 4) : VecQ :=
  let cof := edgeCofactors t
  Fin.cases (-(cof 0 + cof 1 + cof 2)) cof i

theorem facet_normal_eq_cofactor (t : Tet) (i : Fin 4) (k : Fin 3) :
    (facet t i).normal k = gradientNumeratorQ t i k / signedDetQ t.vertex := by
  have succ (j : Fin 3) : (facet t j.succ).normal k =
      (signedDetQ t.vertex)⁻¹ * edgeCofactors t j k := by
    fin_cases j <;> rfl
  cases i using Fin.cases with
  | zero =>
    change -((facet t (0 : Fin 3).succ).normal k + (facet t (1 : Fin 3).succ).normal k +
      (facet t (2 : Fin 3).succ).normal k) =
      -(edgeCofactors t 0 k + edgeCofactors t 1 k + edgeCofactors t 2 k) / _
    simp only [succ, div_eq_mul_inv]
    ring
  | succ i =>
    change (facet t i.succ).normal k = edgeCofactors t i k / _
    rw [succ, div_eq_mul_inv, mul_comm]

/-- Cartesian components at a rational point, in the directed edge orientation `a → b`. -/
def whitneyQ (t : Tet) (a b : Fin 4) (q : VecQ) : VecQ := fun k =>
  (facet t a).atQ q * (facet t b).normal k - (facet t b).atQ q * (facet t a).normal k

/-- The determinant replacement and cofactor formula evaluated by the native geometry kernel. -/
theorem whitneyQ_from_determinants (t : Tet) (a b : Fin 4) (q : VecQ) (k : Fin 3) :
    whitneyQ t a b q k =
      (signedDetQ (Function.update t.vertex a q) / signedDetQ t.vertex) *
        (gradientNumeratorQ t b k / signedDetQ t.vertex) -
      (signedDetQ (Function.update t.vertex b q) / signedDetQ t.vertex) *
        (gradientNumeratorQ t a k / signedDetQ t.vertex) := by
  simp only [whitneyQ, facet_atQ_eq_det_ratio, facet_normal_eq_cofactor]

/-- The vertex moment functional, with a common ordering of the samples of both fields. -/
def vertexMoment {R : Type*} [CommRing R] (u v : Fin 4 → Fin 3 → R) : R :=
  (∑ i, u i ⬝ᵥ v i) + (∑ i, u i) ⬝ᵥ (∑ i, v i)

/-- Exact work on a single tetrahedron in the common refinement. -/
def pieceWorkQ (child source target : Tet) (a b c d : Fin 4) : ℚ :=
  |signedDetQ child.vertex| / 120 *
    vertexMoment (fun i => whitneyQ source a b (child.vertex i))
      (fun i => whitneyQ target c d (child.vertex i))

/-- The constant curl and its volume-weighted bilinear form in lattice units. -/
def curlQ (t : Tet) (a b : Fin 4) : VecQ :=
  (2 : ℚ) • crossProduct (facet t a).normal (facet t b).normal

def pieceCurlQ (child source target : Tet) (a b c d : Fin 4) : ℚ :=
  volumeQ child * (curlQ source a b ⬝ᵥ curlQ target c d)

noncomputable section

/-- Physical barycentric coordinate of vertex `a`. -/
def weight (t : Tet) (a : Fin 4) (x : Point) : ℝ := (facet t a).atPoint x

/-- Cartesian gradient of a physical barycentric coordinate. -/
def grad (t : Tet) (a : Fin 4) : Vec := fun k => ((facet t a).normal k : ℝ)

/-- Whitney one-form in Cartesian components for the directed edge `a → b`. -/
def whitney (t : Tet) (a b : Fin 4) (x : Point) : Vec := fun k =>
  weight t a x * grad t b k - weight t b x * grad t a k

def cartesian (v : VecQ) : Point := (v 0, v 1, v 2)

private theorem plane_interpolate (l : Plane) (t : Tet) (p : Point) :
    l.atPoint (physicalPoint t p) = ∑ i, barycentric p i * (l.atQ (t.vertex i) : ℝ) := by
  have evaluate (v : VecQ) : l.atQ v = l.offset + ∑ k, l.normal k * v k := rfl
  simp [Plane.atPoint, coord_physicalPoint, evaluate, Fin.sum_univ_three,
    Fin.sum_univ_four, barycentric, Matrix.cons_val]
  ring

theorem weight_physicalPoint (t : Tet) (a : Fin 4) (p : Point) :
    weight t a (physicalPoint t p) = barycentric p a := by
  simp [weight, plane_interpolate, facet_normalized t a, apply_ite]

private theorem plane_cartesian (l : Plane) (v : VecQ) :
    l.atPoint (cartesian v) = (l.atQ v : ℝ) := by
  change _ = ((l.offset + ∑ k, l.normal k * v k : ℚ) : ℝ)
  simp [Plane.atPoint, Fin.sum_univ_three, coord, cartesian, Matrix.cons_val]

theorem weight_eq_det_ratio (t : Tet) (a : Fin 4) (q : VecQ) :
    weight t a (cartesian q) =
      ((signedDetQ (Function.update t.vertex a q) / signedDetQ t.vertex : ℚ) : ℝ) := by
  rw [weight, plane_cartesian, facet_atQ_eq_det_ratio]

theorem whitney_atQ (t : Tet) (a b : Fin 4) (q : VecQ) (k : Fin 3) :
    whitney t a b (cartesian q) k = (whitneyQ t a b q k : ℝ) := by
  simp [whitney, whitneyQ, grad, weight, plane_cartesian]

theorem whitney_reverse (t : Tet) (a b : Fin 4) (x : Point) :
    whitney t b a x = -whitney t a b x := by
  funext k
  simp [whitney]

theorem whitney_interpolate (t child : Tet) (a b : Fin 4) (p : Point) (k : Fin 3) :
    whitney t a b (physicalPoint child p) k =
      ∑ i, barycentric p i * (whitneyQ t a b (child.vertex i) k : ℝ) := by
  simp only [whitney, weight, grad, plane_interpolate, Finset.sum_mul,
    ← Finset.sum_sub_distrib, whitneyQ, Rat.cast_sub, Rat.cast_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem continuous_weight (t : Tet) (a : Fin 4) : Continuous (weight t a) := by
  unfold weight Plane.atPoint
  simp only [Fin.sum_univ_three, coord, Matrix.cons_val]
  fun_prop

private theorem continuous_whitney_product (source target : Tet) (a b c d : Fin 4) :
    Continuous (fun x => (whitney source a b x) ⬝ᵥ (whitney target c d x)) := by
  unfold dotProduct
  apply continuous_finsetSum
  intro k _
  unfold whitney
  exact (((continuous_weight _ _).mul continuous_const).sub
    ((continuous_weight _ _).mul continuous_const)).mul
    (((continuous_weight _ _).mul continuous_const).sub ((continuous_weight _ _).mul continuous_const))

private theorem reference_product (i j : Fin 4) :
    (∫ p in reference, barycentric p i * barycentric p j) =
      (if i = j then 2 else 1) / 120 := by
  let e (k : Fin 4) : ℕ := (if i = k then 1 else 0) + (if j = k then 1 else 0)
  have mono (p : Point) : barycentric p i * barycentric p j =
      monomial (e 0) (e 1) (e 2) (e 3) p := by
    fin_cases i <;> fin_cases j <;> simp [e, barycentric, monomial, pow_two, mul_comm]
  simp_rw [mono, integral_monomial]
  fin_cases i <;> fin_cases j <;> norm_num [e, Nat.factorial_succ, Fin.ext_iff]

private theorem integral_scalar_product (v w : Fin 4 → ℝ) :
    (∫ p in reference, (∑ i, barycentric p i * v i) * (∑ j, barycentric p j * w j)) =
      ((∑ i, v i * w i) + (∑ i, v i) * (∑ j, w j)) / 120 := by
  have product (p : Point) : (∑ i, barycentric p i * v i) * (∑ j, barycentric p j * w j) =
      ∑ i, ∑ j, (v i * w j) * (barycentric p i * barycentric p j) := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hc (i j : Fin 4) : Continuous (fun p => (v i * w j) *
      (barycentric p i * barycentric p j)) :=
    continuous_const.mul (((continuous_apply i).comp continuous_barycentric).mul
      ((continuous_apply j).comp continuous_barycentric))
  simp_rw [product]
  rw [integral_finsetSum _ (fun i _ => integrableOn_reference
    (continuous_finsetSum _ fun j _ => hc i j))]
  simp_rw [integral_finsetSum _ (fun j _ => integrableOn_reference (hc _ j)),
    integral_const_mul, reference_product]
  simp only [Fin.sum_univ_four]
  norm_num [Fin.ext_iff]
  ring

private theorem abs_jacobian (t : Tet) :
    |(chart t).toContinuousLinearMap.det| = |(signedDetQ t.vertex : ℝ)| := by
  have h := integral_affine_image (chart t) (cartesian (t.vertex 0)) (fun _ => (1 : ℝ))
  have one : (∫ _ in reference, (1 : ℝ)) = 1 / 6 := by
    simpa [monomial, Nat.factorial_succ] using integral_monomial 0 0 0 0
  change (∫ _ in carrier t, (1 : ℝ)) = _ at h
  rw [one] at h
  have hvol : (∫ _ in carrier t, (1 : ℝ)) = volume.real (carrier t) := by simp
  rw [hvol, realVolume, volumeQ] at h
  push_cast at h
  linarith

/-- Product moment of two fields that interpolate affinely on a physical tetrahedron. -/
theorem integral_affine_dot (t : Tet) (f g : Point → Vec) (u v : Fin 4 → Vec)
    (hf : ∀ p k, f (physicalPoint t p) k = ∑ i, barycentric p i * u i k)
    (hg : ∀ p k, g (physicalPoint t p) k = ∑ i, barycentric p i * v i k) :
    (∫ x in carrier t, (f x) ⬝ᵥ (g x)) = |(signedDetQ t.vertex : ℝ)| / 120 * vertexMoment u v := by
  change (∫ x in (fun p => chart t p + cartesian (t.vertex 0)) '' reference, _) = _
  rw [integral_affine_image, abs_jacobian]
  change _ * (∫ p in reference, (f (physicalPoint t p)) ⬝ᵥ (g (physicalPoint t p))) = _
  simp only [dotProduct, hf, hg]
  have cont (w : Fin 4 → Vec) (k : Fin 3) : Continuous (fun p => ∑ i, barycentric p i * w i k) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_barycentric).mul continuous_const
  have integ (k : Fin 3) : IntegrableOn (fun p =>
      (∑ i, barycentric p i * u i k) * (∑ j, barycentric p j * v j k)) reference :=
    integrableOn_reference ((cont u k).mul (cont v k))
  rw [integral_finsetSum _ (fun k _ => integ k)]
  simp_rw [integral_scalar_product]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_comm (f := fun k i => u i k * v i k)]
  simp only [vertexMoment, dotProduct, Finset.sum_apply]
  ring

/-- The physical Cartesian integral equals the exact rational vertex expression. -/
theorem integral_whitney_dot (child source target : Tet) (a b c d : Fin 4) :
    (∫ x in carrier child, (whitney source a b x) ⬝ᵥ (whitney target c d x)) =
      (pieceWorkQ child source target a b c d : ℝ) := by
  rw [integral_affine_dot child _ _ _ _ (whitney_interpolate source child a b)
    (whitney_interpolate target child c d)]
  simp [pieceWorkQ, vertexMoment, dotProduct, Finset.sum_apply]

/-- Exact signed mixed Gram entry on a physical source/target intersection.
The admitted pieces may have either vertex orientation. -/
theorem overlap_work {I J K : Type*} [DecidableEq I] [DecidableEq J] [Fintype K]
    {source : I → Tet} {target : J → Tet} {child : K → Tet} {row : K → I} {col : K → J}
    (h : Certificate source target child row col) (i : I) (j : J) (a b c d : Fin 4) :
    (∫ x in carrier (source i) ∩ carrier (target j),
      (whitney (source i) a b x) ⬝ᵥ (whitney (target j) c d x)) =
      (∑ k ∈ Finset.univ.filter (fun k => row k = i ∧ col k = j),
        pieceWorkQ (child k) (source i) (target j) a b c d : ℚ) := by
  rw [setIntegral_congr_set (h.physicalOverlap i j),
    integral_children child h.disjoint _ _ (continuous_whitney_product _ _ _ _ _ _)]
  simp only [integral_whitney_dot, Rat.cast_sum]

/-- Change along an arbitrary Cartesian line, including the physical derivative of each weight. -/
theorem weight_line (t : Tet) (a : Fin 4) (x v : Point) (r : ℝ) :
    weight t a (x + r • v) = weight t a x + r * (grad t a ⬝ᵥ coord v) := by
  simp [weight, Plane.atPoint, grad, dotProduct, Fin.sum_univ_three, coord, Matrix.cons_val]
  ring

theorem weight_hasDerivAt (t : Tet) (a : Fin 4) (x v : Point) (r : ℝ) :
    HasDerivAt (fun s : ℝ => weight t a (x + s • v)) (grad t a ⬝ᵥ coord v) r := by
  simp_rw [weight_line]
  simpa using (((hasDerivAt_id r).mul_const (grad t a ⬝ᵥ coord v)).const_add (weight t a x))

/-- The three Cartesian unit directions in the product coordinates of the measure. -/
def axis (k : Fin 3) : Point := ![(1,0,0), (0,1,0), (0,0,1)] k

private theorem dot_axis (w : Vec) (k : Fin 3) : w ⬝ᵥ coord (axis k) = w k := by
  fin_cases k <;> simp [dotProduct, Fin.sum_univ_three, coord, axis, Matrix.cons_val]

/-- The Cartesian partial derivative of a vector component along a coordinate line. -/
def partialComponent (f : Point → Vec) (x : Point) (dir component : Fin 3) : ℝ :=
  deriv (fun r : ℝ => f (x + r • axis dir) component) 0

/-- Classical curl in the Cartesian orientation. -/
def curl (f : Point → Vec) (x : Point) : Vec :=
  let p := partialComponent f x
  ![p 1 2 - p 2 1, p 2 0 - p 0 2, p 0 1 - p 1 0]

private theorem whitney_partial (t : Tet) (a b : Fin 4) (x : Point) (j k : Fin 3) :
    partialComponent (whitney t a b) x j k =
      grad t a j * grad t b k - grad t b j * grad t a k := by
  have h := (((weight_hasDerivAt t a x (axis j) 0).mul_const (grad t b k)).sub
    ((weight_hasDerivAt t b x (axis j) 0).mul_const (grad t a k))).deriv
  simpa only [partialComponent, whitney, dot_axis, Pi.sub_def] using h

/-- The curl of the physical edge field is constant, for either parent orientation. -/
theorem curl_whitney (t : Tet) (a b : Fin 4) (x : Point) :
    curl (whitney t a b) x = (2 : ℝ) • (crossProduct (grad t a) (grad t b)) := by
  funext k
  fin_cases k <;> simp [curl, whitney_partial, cross_apply, Matrix.cons_val] <;> ring

/-- Constant curls integrated in the physical metric on any one piece. -/
theorem integral_curl_dot (child source target : Tet) (a b c d : Fin 4) :
    (∫ x in carrier child, curl (whitney source a b) x ⬝ᵥ curl (whitney target c d) x) =
      (volumeQ child : ℝ) * ((2 : ℝ) • crossProduct (grad source a) (grad source b)) ⬝ᵥ
        ((2 : ℝ) • crossProduct (grad target c) (grad target d)) := by
  simp [curl_whitney, realVolume]

/-- A reordering of the four vertices gives the same physical weights when their indices follow it. -/
theorem weight_reindex {t t' : Tet} (σ : Equiv.Perm (Fin 4))
    (h : ∀ i, t'.vertex i = t.vertex (σ i)) (a : Fin 4) (x : Point) :
    weight t' a x = weight t (σ a) x := by
  let p := (chart t').symm (x - cartesian (t'.vertex 0))
  have hp : physicalPoint t' p = x := by
    change chart t' ((chart t').symm (x - cartesian (t'.vertex 0))) + cartesian (t'.vertex 0) = x
    simp
  rw [← hp, weight_physicalPoint]
  simp [weight, plane_interpolate, h, facet_normalized t (σ a), apply_ite]

theorem grad_reindex {t t' : Tet} (σ : Equiv.Perm (Fin 4))
    (h : ∀ i, t'.vertex i = t.vertex (σ i)) (a : Fin 4) :
    grad t' a = grad t (σ a) := by
  funext k
  have e := weight_reindex σ h a ((0 : Point) + (1 : ℝ) • axis k)
  simpa only [weight_line, dot_axis, weight_reindex σ h a (0 : Point), one_mul, add_right_inj] using e

theorem whitney_reindex {t t' : Tet} (σ : Equiv.Perm (Fin 4))
    (h : ∀ i, t'.vertex i = t.vertex (σ i)) (a b : Fin 4) :
    whitney t' a b = whitney t (σ a) (σ b) := by
  funext x k
  simp [whitney, weight_reindex σ h, grad_reindex σ h]

theorem carrier_reindex {t t' : Tet} (σ : Equiv.Perm (Fin 4))
    (h : ∀ i, t'.vertex i = t.vertex (σ i)) : carrier t' = carrier t := by
  ext x
  rw [mem_carrier_iff (facet_normalized t'), mem_carrier_iff (facet_normalized t)]
  change (∀ i, 0 ≤ weight t' i x) ↔ ∀ i, 0 ≤ weight t i x
  constructor
  · intro h' i
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact (weight_reindex σ h j x) ▸ h' j
  · intro h' j
    rw [weight_reindex σ h j x]
    exact h' (σ j)

/-- Permuting either parent's vertices and relabelling its directed edge preserves the
integral. Permuting the refinement tetrahedron also preserves its exact rational entry. -/
theorem pieceWorkQ_reindex {s s' t t' u u' : Tet} (σ τ υ : Equiv.Perm (Fin 4))
    (hs : ∀ i, s'.vertex i = s.vertex (σ i)) (ht : ∀ i, t'.vertex i = t.vertex (τ i))
    (hu : ∀ i, u'.vertex i = u.vertex (υ i)) (a b c d : Fin 4) :
    pieceWorkQ u' s' t' a b c d = pieceWorkQ u s t (σ a) (σ b) (τ c) (τ d) := by
  apply Rat.cast_injective (α := ℝ)
  rw [← integral_whitney_dot, ← integral_whitney_dot, carrier_reindex υ hu,
    whitney_reindex σ hs, whitney_reindex τ ht]

theorem pieceWorkQ_reverse (u s t : Tet) (a b c d : Fin 4) :
    pieceWorkQ u s t b a c d = -pieceWorkQ u s t a b c d ∧
    pieceWorkQ u s t a b d c = -pieceWorkQ u s t a b c d := by
  constructor <;> apply Rat.cast_injective (α := ℝ) <;>
    simp only [Rat.cast_neg, ← integral_whitney_dot]
  · simp only [whitney_reverse s b a, neg_dotProduct, integral_neg, neg_neg]
  · simp only [whitney_reverse t d c, dotProduct_neg, integral_neg, neg_neg]

private theorem curlQ_cast (t : Tet) (a b : Fin 4) (k : Fin 3) :
    (curlQ t a b k : ℝ) = ((2 : ℝ) • crossProduct (grad t a) (grad t b)) k := by
  fin_cases k <;> simp [curlQ, grad, cross_apply, Matrix.cons_val]

theorem integral_curl_dot_eq_rat (child source target : Tet) (a b c d : Fin 4) :
    (∫ x in carrier child, curl (whitney source a b) x ⬝ᵥ curl (whitney target c d) x) =
      (pieceCurlQ child source target a b c d : ℝ) := by
  rw [integral_curl_dot]
  simp only [pieceCurlQ, dotProduct, Rat.cast_mul, Rat.cast_sum, curlQ_cast]

/-- Under the dilation `x ↦ h • x`, this Cartesian one-form has the same
directed edge line integrals as its value in lattice coordinates. -/
def scaledForm (h : ℝ) (f : Point → Vec) (x : Point) : Vec := h⁻¹ • f (h⁻¹ • x)

private theorem scaled_partial (h : ℝ) (t : Tet) (a b : Fin 4) (x : Point) (j k : Fin 3) :
    partialComponent (scaledForm h (whitney t a b)) x j k =
      h⁻¹ ^ 2 * (grad t a j * grad t b k - grad t b j * grad t a k) := by
  have line (r : ℝ) : h⁻¹ • (x + r • axis j) = h⁻¹ • x + r • (h⁻¹ • axis j) := by
    rw [smul_add, smul_comm h⁻¹ r]
  have dir (v : Vec) : v ⬝ᵥ coord (h⁻¹ • axis j) = h⁻¹ * v j := by
    fin_cases j <;> simp [dotProduct, Fin.sum_univ_three, axis, coord, Matrix.cons_val, mul_comm]
  let y := h⁻¹ • x
  let v := h⁻¹ • axis j
  have d := ((((weight_hasDerivAt t a y v 0).mul_const (grad t b k)).sub
    ((weight_hasDerivAt t b y v 0).mul_const (grad t a k))).const_mul h⁻¹).deriv
  simp only [partialComponent, scaledForm, Pi.smul_apply, smul_eq_mul, line, whitney]
  simp only [Pi.sub_def, y, v, dir] at d
  rw [d]
  ring

theorem curl_scaledForm (h : ℝ) (t : Tet) (a b : Fin 4) (x : Point) :
    curl (scaledForm h (whitney t a b)) x = h⁻¹ ^ 2 • curl (whitney t a b) (h⁻¹ • x) := by
  funext k
  fin_cases k <;>
    simp [curl, whitney_partial, scaled_partial, Matrix.cons_val] <;> ring

private theorem integral_dilate (h : ℝ) (hh : 0 < h) (s : Set Point) (hs : MeasurableSet s)
    (g : Point → ℝ) :
    (∫ y in (fun x : Point => h • x) '' s, g y) = h ^ 3 * ∫ x in s, g (h • x) := by
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  letI : (volume : Measure Point).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let D : Point →L[ℝ] Point := h • ContinuousLinearMap.id ℝ Point
  have det : |D.det| = h ^ 3 := by
    change |LinearMap.det (h • (LinearMap.id : Point →ₗ[ℝ] Point))| = _
    rw [LinearMap.det_smul]
    simp [Point, Module.finrank_prod, abs_of_pos hh]
  have inj : Set.InjOn (fun x : Point => h • x) s := fun _ _ _ _ e => by
    simpa [smul_smul, hh.ne'] using congrArg (fun x : Point => h⁻¹ • x) e
  change (∫ y in D '' s, g y) = h ^ 3 * ∫ x in s, g (D x)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs (f' := fun _ => D)
    (fun x _ => D.hasFDerivAt.hasFDerivWithinAt) inj g]
  simp only [det, smul_eq_mul, integral_const_mul]

/-- A physical tick length `h > 0` multiplies the signed work of line-integral edge fields by `h`. -/
theorem scaled_work (h : ℝ) (hh : 0 < h) (s : Set Point) (hs : MeasurableSet s)
    (f g : Point → Vec) :
    (∫ y in (fun x : Point => h • x) '' s, scaledForm h f y ⬝ᵥ scaledForm h g y) =
      h * ∫ x in s, f x ⬝ᵥ g x := by
  rw [integral_dilate h hh _ hs]
  simp only [scaledForm, smul_smul, inv_mul_cancel₀ hh.ne', one_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, integral_const_mul]
  field_simp

/-- With the same edge coefficients the physical curl metric scales by `1/h`. -/
theorem scaled_curl_metric (h : ℝ) (hh : 0 < h) (s : Set Point) (hs : MeasurableSet s)
    (source target : Tet) (a b c d : Fin 4) :
    (∫ y in (fun x : Point => h • x) '' s,
      curl (scaledForm h (whitney source a b)) y ⬝ᵥ curl (scaledForm h (whitney target c d)) y) =
      (∫ x in s, curl (whitney source a b) x ⬝ᵥ curl (whitney target c d) x) / h := by
  rw [integral_dilate h hh _ hs]
  simp only [curl_scaledForm, smul_smul, inv_mul_cancel₀ hh.ne', one_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, integral_const_mul]
  field_simp

/-- Line integral of a Whitney edge field along any physical segment. The signed endpoint
formula gives the orientation when a segment follows an edge of the parent. -/
theorem line_integral (t : Tet) (a b : Fin 4) (x y : Point) :
    (∫ r in (0 : ℝ)..1, whitney t a b (x + r • (y - x)) ⬝ᵥ coord (y - x)) =
      weight t a x * weight t b y - weight t b x * weight t a y := by
  let v := y - x
  have delta (i : Fin 4) : grad t i ⬝ᵥ coord v = weight t i y - weight t i x := by
    have e := weight_line t i x v 1
    rw [one_smul, one_mul, show x + v = y by dsimp [v]; abel] at e
    linarith
  have along (r : ℝ) : whitney t a b (x + r • v) ⬝ᵥ coord v =
      weight t a x * weight t b y - weight t b x * weight t a y := by
    change ((weight t a (x + r • v) • grad t b - weight t b (x + r • v) • grad t a) : Vec) ⬝ᵥ _ = _
    rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, weight_line, weight_line, delta, delta]
    simp only [smul_eq_mul]
    ring
  change (∫ r in (0 : ℝ)..1, whitney t a b (x + r • v) ⬝ᵥ coord v) = _
  simp [along]

/-- A directed parent edge has unit circulation in its associated Whitney basis function. -/
theorem line_integral_own_edge (t : Tet) (a b : Fin 4) (hab : a ≠ b) :
    let x := cartesian (t.vertex a)
    let y := cartesian (t.vertex b)
    (∫ r in (0 : ℝ)..1, whitney t a b (x + r • (y - x)) ⬝ᵥ coord (y - x)) = 1 := by
  dsimp only
  rw [line_integral]
  simp [weight, plane_cartesian, facet_normalized t a, facet_normalized t b, hab, hab.symm]

/-- The dilation convention preserves line integrals for every field and every segment. -/
theorem scaled_line_integral (h : ℝ) (hh : 0 < h) (f : Point → Vec) (x y : Point) :
    (∫ r in (0 : ℝ)..1,
      scaledForm h f (h • x + r • (h • y - h • x)) ⬝ᵥ coord (h • y - h • x)) =
      ∫ r in (0 : ℝ)..1, f (x + r • (y - x)) ⬝ᵥ coord (y - x) := by
  apply intervalIntegral.integral_congr
  intro r _
  have path : h • x + r • (h • y - h • x) = h • (x + r • (y-x)) := by
    rw [← smul_sub, smul_add, smul_comm h r]
  have tangent : coord (h • y - h • x) = h • coord (y - x) := by
    rw [← smul_sub]
    funext k
    fin_cases k <;> rfl
  dsimp only
  rw [path, tangent, scaledForm, smul_smul, inv_mul_cancel₀ hh.ne', one_smul,
    smul_dotProduct, dotProduct_smul, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]

/-- Exact signed cross Gram in metres on the certified, dilated physical intersection. -/
theorem scaled_overlap_work {I J K : Type*} [DecidableEq I] [DecidableEq J] [Fintype K]
    {source : I → Tet} {target : J → Tet} {child : K → Tet} {row : K → I} {col : K → J}
    (cert : Certificate source target child row col) (h : ℝ) (hh : 0 < h)
    (i : I) (j : J) (a b c d : Fin 4) :
    (∫ y in (fun x : Point => h • x) '' (carrier (source i) ∩ carrier (target j)),
      scaledForm h (whitney (source i) a b) y ⬝ᵥ scaledForm h (whitney (target j) c d) y) =
      h * ((∑ k ∈ Finset.univ.filter (fun k => row k = i ∧ col k = j),
        pieceWorkQ (child k) (source i) (target j) a b c d : ℚ) : ℝ) := by
  rw [scaled_work h hh _ ((compact_carrier _).measurableSet.inter (compact_carrier _).measurableSet),
    overlap_work cert]

/-- Exact signed curl metric in metres on a single dilated piece. Taking the same
parent and directed edge on both sides gives its squared-curl energy. -/
theorem scaled_piece_curl (h : ℝ) (hh : 0 < h) (child source target : Tet) (a b c d : Fin 4) :
    (∫ y in (fun x : Point => h • x) '' carrier child,
      curl (scaledForm h (whitney source a b)) y ⬝ᵥ curl (scaledForm h (whitney target c d)) y) =
      (pieceCurlQ child source target a b c d : ℝ) / h := by
  rw [scaled_curl_metric h hh _ (compact_carrier _).measurableSet, integral_curl_dot_eq_rat]

/-- In the global orientation a selected edge absent from a cell has zero curl column. -/
def curlColumnQ (t : Tet) (incident : Option (Fin 4 × Fin 4)) : VecQ :=
  match incident with
  | none => 0
  | some (a,b) => curlQ t a b

section Patch

variable {C E : Type*} [Fintype E] (cells : C → Tet) (incident : C → E → Option (Fin 4 × Fin 4))

/-- One Cartesian component of the cell curl, as a linear function of edge circulations. -/
def curlRow (c : C) (k : Fin 3) : (E → ℝ) →ₗ[ℝ] ℝ :=
  ∑ e, (curlColumnQ (cells c) (incident c e) k : ℝ) •
    LinearMap.proj (R := ℝ) (φ := fun _ : E => ℝ) e

/-- The physical patch Gram is a sum of three volume-weighted curl rows per owned cell. -/
def patchCurlForm (owned : Finset C) (h : ℝ) : LinearMap.BilinForm ℝ (E → ℝ) :=
  ∑ c ∈ owned, ((volumeQ (cells c) : ℝ) / h) • ∑ k : Fin 3,
    (LinearMap.mul ℝ ℝ).compl₁₂ (curlRow cells incident c k) (curlRow cells incident c k)

theorem patchCurlForm_apply (owned : Finset C) (h : ℝ) (x y : E → ℝ) :
    patchCurlForm cells incident owned h x y =
      ∑ c ∈ owned, ((volumeQ (cells c) : ℝ) / h) * ∑ k,
        curlRow cells incident c k x * curlRow cells incident c k y := by
  simp [patchCurlForm, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply]

/-- The physical curl form supplies the semidefinite hypothesis of the stationary-chart theorem. -/
theorem patchCurlForm_isPosSemidef (owned : Finset C) (h : ℝ) (hh : 0 < h) :
    (patchCurlForm cells incident owned h).IsPosSemidef := by
  refine ⟨⟨fun x y => ?_⟩, ⟨fun x => ?_⟩⟩
  · simp only [patchCurlForm_apply, mul_comm (curlRow cells incident _ _ x)]
  · rw [patchCurlForm_apply]
    apply Finset.sum_nonneg
    intro c _
    apply mul_nonneg (div_nonneg (Rat.cast_nonneg.mpr (volumeQ_pos _).le) hh.le)
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg _

/-- The entries of the physical Gram in edge-coordinate order are exactly the weighted
dot products of the corresponding Cartesian curl columns. -/
theorem patchCurlForm_entry [DecidableEq E] (owned : Finset C) (h : ℝ) (i j : E) :
    patchCurlForm cells incident owned h (Pi.single i 1) (Pi.single j 1) =
      ∑ c ∈ owned, ((volumeQ (cells c) : ℝ) / h) *
        ((curlColumnQ (cells c) (incident c i) ⬝ᵥ curlColumnQ (cells c) (incident c j) : ℚ) : ℝ) := by
  have entry (c : C) (k : Fin 3) (e : E) :
      curlRow cells incident c k (Pi.single e 1) = (curlColumnQ (cells c) (incident c e) k : ℝ) := by
    simp [curlRow, LinearMap.sum_apply, LinearMap.smul_apply, Pi.single_apply]
  simp only [patchCurlForm_apply, entry, dotProduct, Rat.cast_sum, Rat.cast_mul]

end Patch

end

end Max.WhitneyTetrahedralMoments

/-- info: 'Max.WhitneyTetrahedralMoments.weight_physicalPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTetrahedralMoments.weight_physicalPoint

/-- info: 'Max.WhitneyTetrahedralMoments.weight_eq_det_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTetrahedralMoments.weight_eq_det_ratio

/-- info: 'Max.WhitneyTetrahedralMoments.integral_affine_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTetrahedralMoments.integral_affine_dot

/-- info: 'Max.WhitneyTetrahedralMoments.integral_whitney_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTetrahedralMoments.integral_whitney_dot

/-- info: 'Max.WhitneyTetrahedralMoments.overlap_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTetrahedralMoments.overlap_work

/-- info: 'Max.WhitneyTetrahedralMoments.curl_whitney' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTetrahedralMoments.curl_whitney

/-- info: 'Max.WhitneyTetrahedralMoments.pieceWorkQ_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTetrahedralMoments.pieceWorkQ_reindex

/-- info: 'Max.WhitneyTetrahedralMoments.pieceWorkQ_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTetrahedralMoments.pieceWorkQ_reverse

/-- info: 'Max.WhitneyTetrahedralMoments.line_integral_own_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTetrahedralMoments.line_integral_own_edge

/-- info: 'Max.WhitneyTetrahedralMoments.scaled_line_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTetrahedralMoments.scaled_line_integral

/-- info: 'Max.WhitneyTetrahedralMoments.scaled_overlap_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTetrahedralMoments.scaled_overlap_work

/-- info: 'Max.WhitneyTetrahedralMoments.scaled_piece_curl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTetrahedralMoments.scaled_piece_curl

/-- info: 'Max.WhitneyTetrahedralMoments.whitneyQ_from_determinants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTetrahedralMoments.whitneyQ_from_determinants

/-- info: 'Max.WhitneyTetrahedralMoments.patchCurlForm_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTetrahedralMoments.patchCurlForm_entry

/-- info: 'Max.WhitneyTetrahedralMoments.patchCurlForm_isPosSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyTetrahedralMoments.patchCurlForm_isPosSemidef
