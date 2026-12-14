import Max.Whitney.WhitneyPatchPhysicalCurl
import Max.Whitney.WhitneyPatchFacePermutation

/-! Integration by parts on an oriented Whitney mesh with paired tangential traces. -/

namespace Max.WhitneyPatchWeakCurl

open MeasureTheory TetrahedronMoments AffineTetrahedralOverlap WhitneyTetrahedralMoments
open WhitneyPatchFrame WhitneyPatchPhysicalCurl TetrahedronGreen

set_option autoImplicit false
noncomputable section

def cellDomain (t : Tet) (h : ℝ) : Set Point := (fun p : Point => h • p) '' carrier t

def meshDomain {C : Type*} (cells : C → Tet) (h : ℝ) : Set Point := ⋃ c, cellDomain (cells c) h

def scalarPartial (ψ : Point → ℝ) (a : Fin 3) (p : Point) : ℝ := fderiv ℝ ψ p (axis a)

/-- The antisymmetric component associated with an ordered pair of Cartesian axes. -/
def curlPair (a b : Fin 3) (v : Vec) : ℝ :=
  (![![0, v 2, -v 1], ![-v 2, 0, v 0], ![v 1, -v 0, 0]] : Fin 3 → Fin 3 → ℝ) a b

private theorem pair_curl (F : Point → Vec) (p : Point) (a b : Fin 3) :
    curlPair a b (curl F p) = partialComponent F p a b - partialComponent F p b a := by
  fin_cases a <;> fin_cases b <;> simp [curlPair, curl, Matrix.cons_val]

private def cellChart (t : Tet) (h : ℝ) (hh : 0 < h) : Point ≃L[ℝ] Point :=
  (chart t).trans (LinearEquiv.smulOfNeZero ℝ Point h hh.ne').toContinuousLinearEquiv

private def origin (t : Tet) (h : ℝ) : Point := h • cartesian (t.vertex 0)

private theorem chart_point (t : Tet) (h : ℝ) (hh : 0 < h) (p : Point) :
    cellChart t h hh p + origin t h = h • physicalPoint t p := by
  change h • chart t p + h • cartesian (t.vertex 0) = h • (chart t p + cartesian (t.vertex 0))
  rw [smul_add]

private theorem cell_image (t : Tet) (h : ℝ) (hh : 0 < h) :
    cellDomain t h = (fun p => cellChart t h hh p + origin t h) '' reference := by
  simp only [chart_point, cellDomain, carrier, Set.image_image]

theorem cell_compact (t : Tet) (h : ℝ) : IsCompact (cellDomain t h) :=
  (compact_carrier t).image (continuous_const.smul continuous_id)

/-- The physical points on the face opposite the given vertex. -/
def facePoint (t : Tet) (h : ℝ) (i : Fin 4) (q : FacePoint) : Point :=
  h • physicalPoint t (referenceFacet i q)

/-- Outward cofactor normal including physical area scale, for reference triangle area 1/2. -/
def normal (t : Tet) (h : ℝ) (hh : 0 < h) (i : Fin 4) (a : Fin 3) : ℝ :=
  -|(cellChart t h hh).toContinuousLinearMap.det| * weightDerivative i ((cellChart t h hh).symm (axis a))

private theorem continuous_face (t : Tet) (h : ℝ) (i : Fin 4) : Continuous (facePoint t h i) := by
  have ref_cont : Continuous (referenceFacet i) := by
    unfold referenceFacet
    fin_cases i <;> fun_prop
  exact continuous_const.smul (((chart t).continuous.add continuous_const).comp ref_cont)

private theorem cell_directional (t : Tet) (h : ℝ) (hh : 0 < h) (j : Fin 3)
    (f : Point → ℝ) (hf : ContDiff ℝ 1 f) :
    (∫ p in cellDomain t h, scalarPartial f j p) = ∑ i, normal t h hh i j *
      ∫ q in faceReference, f (facePoint t h i q) := by
  simpa only [cell_image t h hh, scalarPartial, normal, chart_point, facePoint] using
    affine_directional_integral (cellChart t h hh) (origin t h) (axis j) f hf

private theorem directional {f : Point → ℝ} (p v : Point) (hf : DifferentiableAt ℝ f p) :
    deriv (fun r : ℝ => f (p + r • v)) 0 = fderiv ℝ f p v := by
  have line : HasDerivAt (fun r : ℝ => p + r • v) v 0 := by
    simpa only [id_eq, one_smul, zero_add] using
      HasDerivAt.fun_add (hasDerivAt_const (0 : ℝ) p) ((hasDerivAt_id (0 : ℝ)).smul_const v)
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) line (by simp)).deriv

private theorem continuous_partial {f : Point → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin 3) :
    Continuous (scalarPartial f j) := (hf.continuous_fderiv (by decide)).clm_apply continuous_const

private theorem product_partial {F : Point → Vec} {ψ : Point → ℝ} (hF : ∀ k, ContDiff ℝ 1 (fun p => F p k))
    (hψ : ContDiff ℝ 1 ψ) (k j : Fin 3) (p : Point) :
    scalarPartial (fun z => F z k * ψ z) j p =
      partialComponent F p j k * ψ p + F p k * scalarPartial ψ j p := by
  have hf := ((hF k).differentiable (by decide) p).hasFDerivAt
  have hg := (hψ.differentiable (by decide) p).hasFDerivAt
  rw [partialComponent, directional p _ hf.differentiableAt]
  have e := congrArg (fun L : Point →L[ℝ] ℝ => L (axis j)) (hf.mul hg).fderiv
  simpa [scalarPartial, Pi.mul_def, mul_comm, add_comm] using e

private def flux (F : Point → Vec) (t : Tet) (h : ℝ) (hh : 0 < h)
    (i : Fin 4) (a b : Fin 3) (q : FacePoint) : ℝ :=
  normal t h hh i b * F (facePoint t h i q) a - normal t h hh i a * F (facePoint t h i q) b

/-- Antisymmetric Green formula separating the classical curl and the signed tangential face term. -/
theorem cell_green (t : Tet) (h : ℝ) (hh : 0 < h) (F : Point → Vec)
    (hF : ∀ k, ContDiff ℝ 1 (fun p => F p k)) (a b : Fin 3) (ψ : Point → ℝ) (hψ : ContDiff ℝ 1 ψ) :
    (∫ p in cellDomain t h, F p a * scalarPartial ψ b p - F p b * scalarPartial ψ a p) -
      (∫ p in cellDomain t h, curlPair a b (curl F p) * ψ p) =
      ∑ i, ∫ q in faceReference, ψ (facePoint t h i q) * flux F t h hh i a b q := by
  let product (k : Fin 3) (p : Point) := F p k * ψ p
  have prod_smooth (k : Fin 3) : ContDiff ℝ 1 (product k) := (hF k).mul hψ
  have integ {f : Point → ℝ} (hf : Continuous f) : IntegrableOn f (cellDomain t h) :=
    hf.continuousOn.integrableOn_compact (cell_compact t h)
  have continuous_comp_partial (k j : Fin 3) : Continuous (fun p => partialComponent F p j k) := by
    simp only [partialComponent, directional _ _ ((hF k).differentiable (by decide) _)]
    exact continuous_partial (hF k) j
  have intWeak : IntegrableOn (fun p => F p a * scalarPartial ψ b p - F p b * scalarPartial ψ a p)
      (cellDomain t h) := integ ((((hF a).continuous.mul (continuous_partial hψ b))).sub
    ((hF b).continuous.mul (continuous_partial hψ a)))
  have intCurl : IntegrableOn (fun p => curlPair a b (curl F p) * ψ p) (cellDomain t h) := by
    simp only [pair_curl]
    exact integ (((continuous_comp_partial b a).sub (continuous_comp_partial a b)).mul hψ.continuous)
  rw [← integral_sub intWeak intCurl]
  have diff (p : Point) :
      (F p a * scalarPartial ψ b p - F p b * scalarPartial ψ a p) - curlPair a b (curl F p) * ψ p =
      scalarPartial (product a) b p - scalarPartial (product b) a p := by
    simp only [product, product_partial hF hψ, pair_curl]
    ring
  simp_rw [diff]
  rw [integral_sub (integ (continuous_partial (prod_smooth a) b)) (integ (continuous_partial (prod_smooth b) a)),
    cell_directional t h hh b _ (prod_smooth a), cell_directional t h hh a _ (prod_smooth b),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi (k : Fin 3) : IntegrableOn (fun q => product k (facePoint t h i q)) faceReference :=
    faceReference_integrable ((prod_smooth k).continuous.comp (continuous_face t h i))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub ((hi a).const_mul _) ((hi b).const_mul _)]
  apply integral_congr_ae (ae_of_all _ fun q => ?_)
  unfold flux product
  ring

variable {C E : Type*} {cells : C → Tet} (frame : Frame cells E)

/-- The geometric tangential trace of one directed basis column on one physical face. -/
def basisFlux (h : ℝ) (hh : 0 < h) (f : C × Fin 4) (e : E) (a b : Fin 3) (q : FacePoint) : ℝ :=
  flux (scaledForm h (frame.basis f.1 e)) (cells f.1) h hh f.2 a b q

/-- Ordered corners of the common reference triangle. -/
def faceCorner : Fin 3 → FacePoint := ![(0,0), (1,0), (0,1)]

/-- Affine interpolation at triangle coordinates `q`, extended to the entire parameter plane. -/
def faceBlend {V : Type*} [AddCommGroup V] [Module ℝ V] (v : Fin 3 → V) (q : FacePoint) : V :=
  v 0 + q.1 • (v 1 - v 0) + q.2 • (v 2 - v 0)

theorem facePoint_corner (t : Tet) (h : ℝ) (i : Fin 4) (j : Fin 3) :
    facePoint t h i (faceCorner j) = h • cartesian (t.vertex (i.succAbove j)) := by
  have coords (k : Fin 3) : coord (physicalPoint t (referenceFacet i (faceCorner j))) k =
      (t.vertex (i.succAbove j) k : ℝ) := by
    rw [coord_physicalPoint]
    change ∑ l, barycentric (referenceFacet i (faceCorner j)) l • (t.vertex l k : ℝ) = _
    rw [facet_interpolation]
    fin_cases j <;> simp [faceCorner, Fin.sum_univ_three, Matrix.cons_val]
  exact congrArg (fun p : Point => h • p) (Prod.ext (coords 0) (Prod.ext (coords 1) (coords 2)))

private theorem blend_corner (q : FacePoint) : faceBlend faceCorner q = q := by
  ext <;> simp [faceCorner, faceBlend]

private theorem ref_blend (i : Fin 4) (v : Fin 3 → FacePoint) (q : FacePoint) :
    referenceFacet i (faceBlend v q) = faceBlend (fun j => referenceFacet i (v j)) q := by
  fin_cases i <;> ext <;> simp [faceBlend, referenceFacet, Matrix.cons_val]
  ring

private theorem point_blend (t : Tet) (h : ℝ) (i : Fin 4) (v : Fin 3 → FacePoint) (q : FacePoint) :
    facePoint t h i (faceBlend v q) = faceBlend (fun j => facePoint t h i (v j)) q := by
  unfold facePoint
  rw [ref_blend]
  simp only [faceBlend, physicalPoint, map_add, map_smul, map_sub]
  module

private def fluxAt (h : ℝ) (hh : 0 < h) (f : C × Fin 4) (e : E) (a b : Fin 3) (p : Point) : ℝ :=
  let F := scaledForm h (frame.basis f.1 e) p
  normal (cells f.1) h hh f.2 b * F a - normal (cells f.1) h hh f.2 a * F b

private theorem component_blend (h : ℝ) (c : C) (e : E) (k : Fin 3) (v : Fin 3 → Point) (q : FacePoint) :
    scaledForm h (frame.basis c e) (faceBlend v q) k =
      faceBlend (fun j => scaledForm h (frame.basis c e) (v j) k) q := by
  cases he : frame.incident c e with
  | none => simp [Frame.basis, he, scaledForm, faceBlend]
  | some ends =>
    simp [Frame.basis, he, scaledForm, whitney, weight, Plane.atPoint, Fin.sum_univ_three,
      coord, Matrix.cons_val, faceBlend]
    ring

private theorem fluxAt_blend (h : ℝ) (hh : 0 < h) (f : C × Fin 4) (e : E) (a b : Fin 3)
    (v : Fin 3 → Point) (q : FacePoint) :
    fluxAt frame h hh f e a b (faceBlend v q) =
      faceBlend (fun j => fluxAt frame h hh f e a b (v j)) q := by
  simp only [fluxAt, component_blend]
  simp only [faceBlend, smul_eq_mul]
  ring

private theorem scaled_jacobian (t : Tet) (h : ℝ) (hh : 0 < h) :
    |(cellChart t h hh).toContinuousLinearMap.det| = h^3 * |(signedDetQ t.vertex : ℝ)| := by
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  letI : (volume : Measure Point).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have one : (∫ _ in reference, (1 : ℝ)) = 1/6 := by
    simpa [monomial, Nat.factorial_succ] using integral_monomial 0 0 0 0
  have eq := integral_affine_image (cellChart t h hh) (origin t h) (fun _ => (1 : ℝ))
  rw [← cell_image, one] at eq
  have vol : (∫ _ in cellDomain t h, (1 : ℝ)) = volume.real (cellDomain t h) := by simp
  rw [vol] at eq
  open scoped Pointwise in
    change (volume (h • carrier t)).toReal = _ at eq
  rw [Measure.addHaar_smul_of_nonneg volume hh.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hh.le _), ← measureReal_def, realVolume, volumeQ] at eq
  simp only [Point, Module.finrank_prod, Module.finrank_self, Rat.cast_div, Rat.cast_abs, Rat.cast_ofNat] at eq
  linarith

/-- The outward cofactor normal in metres is the oriented lattice normal multiplied by squared tick length. -/
theorem normal_eq (t : Tet) (h : ℝ) (hh : 0 < h) (i : Fin 4) (a : Fin 3) :
    normal t h hh i a = h^2 * ((-|signedDetQ t.vertex| * (facet t i).normal a : ℚ) : ℝ) := by
  let p := (cellChart t h hh).symm (axis a)
  have inv : chart t p = h⁻¹ • axis a := by
    have eq : h • chart t p = axis a := (cellChart t h hh).apply_symm_apply (axis a)
    simpa [smul_smul, hh.ne'] using congrArg (fun u : Point => h⁻¹ • u) eq
  have difference (w : Point) : weightDerivative i w = barycentric w i - barycentric 0 i := by
    fin_cases i <;> simp [weightDerivative, barycentric]
    ring
  have coord_axis : grad t i ⬝ᵥ coord (axis a) = grad t i a := by
    fin_cases a <;> simp [dotProduct, Fin.sum_univ_three, axis, coord, Matrix.cons_val]
  have deriv : weightDerivative i p = h⁻¹ * grad t i a := by
    rw [difference, ← weight_physicalPoint t i, ← weight_physicalPoint t i]
    change weight t i (chart t p + cartesian (t.vertex 0)) - weight t i (chart t 0 + cartesian (t.vertex 0)) = _
    rw [inv, add_comm, map_zero, zero_add, weight_line, coord_axis]
    ring
  change -|(cellChart t h hh).toContinuousLinearMap.det| * weightDerivative i p = _
  rw [scaled_jacobian, deriv]
  simp only [grad, Rat.cast_mul, Rat.cast_neg, Rat.cast_abs]
  field_simp

/-- Exact oriented corner flux in lattice units, with zero contribution from an absent edge. -/
def basisFluxQ (f : C × Fin 4) (e : E) (a b : Fin 3) (j : Fin 3) : ℚ :=
  let t := cells f.1
  let p := t.vertex (f.2.succAbove j)
  let n := fun k => -|signedDetQ t.vertex| * (facet t f.2).normal k
  match frame.incident f.1 e with
  | none => 0
  | some (u,v) => n b * whitneyQ t u v p a - n a * whitneyQ t u v p b

theorem basisFlux_corner_eq_rat (h : ℝ) (hh : 0 < h) (f : C × Fin 4) (e : E) (a b : Fin 3) (j : Fin 3) :
    basisFlux frame h hh f e a b (faceCorner j) = h * (basisFluxQ frame f e a b j : ℝ) := by
  cases he : frame.incident f.1 e with
  | none => simp [basisFlux, flux, Frame.basis, he, basisFluxQ, scaledForm]
  | some uv =>
    simp only [basisFlux, flux, normal_eq, scaledForm, facePoint_corner, smul_smul,
      inv_mul_cancel₀ hh.ne', one_smul, Frame.basis, he, Pi.smul_apply, smul_eq_mul, whitney_atQ, basisFluxQ,
      Rat.cast_sub, Rat.cast_mul]
    field_simp

/-- Each internal face is paired once in both directions. A reparametrization of the
reference triangle can change its vertex order while preserving its restricted area.
Coincidence of physical points and opposite tangential traces are checked for a single
global edge at a time, before choosing any field coefficients or test function. -/
structure FacetCertificate (h : ℝ) where
  positive : 0 < h
  mate : Equiv.Perm (C × Fin 4)
  involution : Function.Involutive mate
  differentCell : ∀ f, mate f ≠ f → (mate f).1 ≠ f.1
  exterior : ∀ f, mate f = f → ∀ q ∈ faceReference,
    facePoint (cells f.1) h f.2 q ∉ interior (meshDomain cells h)
  reparam : C × Fin 4 → FacePoint ≃ᵐ FacePoint
  preservesArea : ∀ f, MeasurePreserving (reparam f)
    (volume.restrict faceReference) (volume.restrict faceReference)
  coincident : ∀ f, mate f ≠ f → ∀ q ∈ faceReference,
    facePoint (cells (mate f).1) h (mate f).2 (reparam f q) = facePoint (cells f.1) h f.2 q
  oppositeTrace : ∀ f, mate f ≠ f → ∀ e a b q, q ∈ faceReference →
    basisFlux frame h positive (mate f) e a b (reparam f q) = - basisFlux frame h positive f e a b q

/-- Construct the interface certificate by checking physical point coincidence and the signed
tangential components only at the three face vertices. The reference changes preserve area
and are affine; the Whitney traces on each side are affine as well. -/
def FacetCertificate.ofCorners (h : ℝ) (hh : 0 < h) (mate : Equiv.Perm (C × Fin 4))
    (involution : Function.Involutive mate) (other : ∀ f, mate f ≠ f → (mate f).1 ≠ f.1)
    (exterior : ∀ f, mate f = f → ∀ q ∈ faceReference,
      facePoint (cells f.1) h f.2 q ∉ interior (meshDomain cells h))
    (reparam : C × Fin 4 → FacePoint ≃ᵐ FacePoint)
    (area : ∀ f, MeasurePreserving (reparam f) (volume.restrict faceReference) (volume.restrict faceReference))
    (affine : ∀ f q, reparam f q = faceBlend (fun j => reparam f (faceCorner j)) q)
    (points : ∀ f, mate f ≠ f → ∀ j, facePoint (cells (mate f).1) h (mate f).2 (reparam f (faceCorner j)) =
      facePoint (cells f.1) h f.2 (faceCorner j))
    (traces : ∀ f, mate f ≠ f → ∀ e a b j,
      basisFlux frame h hh (mate f) e a b (reparam f (faceCorner j)) =
        -basisFlux frame h hh f e a b (faceCorner j)) : FacetCertificate frame h := by
  have face_interp (f : C × Fin 4) (q : FacePoint) :
      facePoint (cells f.1) h f.2 q = faceBlend (fun j => facePoint (cells f.1) h f.2 (faceCorner j)) q := by
    simpa only [blend_corner] using point_blend (cells f.1) h f.2 faceCorner q
  have match_points (f : C × Fin 4) (hpair : mate f ≠ f) (q : FacePoint) :
      facePoint (cells (mate f).1) h (mate f).2 (reparam f q) = facePoint (cells f.1) h f.2 q := by
    rw [affine f q, point_blend, face_interp f q]
    simp only [points f hpair]
  refine ⟨hh, mate, involution, other, exterior, reparam, area, fun f hf q _ => match_points f hf q, ?_⟩
  intro f hf e a b q _
  have corner (j : Fin 3) :
      fluxAt frame h hh (mate f) e a b (facePoint (cells f.1) h f.2 (faceCorner j)) =
        -fluxAt frame h hh f e a b (facePoint (cells f.1) h f.2 (faceCorner j)) := by
    calc
      _ = basisFlux frame h hh (mate f) e a b (reparam f (faceCorner j)) :=
        congrArg (fluxAt frame h hh (mate f) e a b) (points f hf j).symm
      _ = _ := traces f hf e a b j
  change fluxAt frame h hh (mate f) e a b (facePoint _ h _ (reparam f q)) =
    -fluxAt frame h hh f e a b (facePoint _ h _ q)
  rw [match_points f hf q, face_interp f q, fluxAt_blend, fluxAt_blend]
  simp only [corner, faceBlend, smul_eq_mul]
  ring

/-- Finite rational checks for matched faces in the common lattice frame. -/
def FacetCertificate.ofRatCorners (h : ℝ) (hh : 0 < h) (mate : Equiv.Perm (C × Fin 4))
    (involution : Function.Involutive mate) (other : ∀ f, mate f ≠ f → (mate f).1 ≠ f.1)
    (exterior : ∀ f, mate f = f → ∀ q ∈ faceReference,
      facePoint (cells f.1) h f.2 q ∉ interior (meshDomain cells h))
    (perm : C × Fin 4 → Equiv.Perm (Fin 3))
    (points : ∀ f, mate f ≠ f → ∀ j,
      (cells (mate f).1).vertex ((mate f).2.succAbove (perm f j)) = (cells f.1).vertex (f.2.succAbove j))
    (traces : ∀ f, mate f ≠ f → ∀ e a b j,
      basisFluxQ frame (mate f) e a b (perm f j) = -basisFluxQ frame f e a b j) : FacetCertificate frame h := by
  let reparam (f : C × Fin 4) := WhitneyPatchFacePermutation.reparam (perm f)
  have atCorner (f : C × Fin 4) (j : Fin 3) : reparam f (faceCorner j) = faceCorner (perm f j) :=
    WhitneyPatchFacePermutation.reparam_corner (perm f) j
  apply FacetCertificate.ofCorners frame h hh mate involution other exterior reparam
    (fun f => WhitneyPatchFacePermutation.measurePreserving_reparam (perm f))
    (fun f q => WhitneyPatchFacePermutation.reparam_affine (perm f) q)
  · intro f hf j
    rw [atCorner, facePoint_corner, facePoint_corner, points f hf]
  · intro f hf e a b j
    rw [atCorner, basisFlux_corner_eq_rat, basisFlux_corner_eq_rat, traces f hf, Rat.cast_neg, mul_neg]

variable [Fintype E]

private theorem field_component (h : ℝ) (x : E → ℝ) (c : C) (p : Point) (k : Fin 3) :
    scaledForm h (frame.field c x) p k = ∑ e, x e * scaledForm h (frame.basis c e) p k := by
  simp only [scaledForm, Frame.field, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

theorem smooth_field (h : ℝ) (x : E → ℝ) (c : C) (k : Fin 3) :
    ContDiff ℝ 1 (fun p => scaledForm h (frame.field c x) p k) := by
  simp only [field_component]
  apply ContDiff.sum
  intro e _
  cases he : frame.incident c e with
  | none => simp [Frame.basis, he, scaledForm, contDiff_const]
  | some ends =>
    simp only [Frame.basis, he, scaledForm, whitney, weight, Plane.atPoint, Fin.sum_univ_three,
      coord, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
    fun_prop

private theorem field_flux (h : ℝ) (hh : 0 < h) (x : E → ℝ) (f : C × Fin 4) (a b : Fin 3) (q : FacePoint) :
    flux (scaledForm h (frame.field f.1 x)) (cells f.1) h hh f.2 a b q =
      ∑ e, x e * basisFlux frame h hh f e a b q := by
  simp only [flux, field_component, Finset.mul_sum, ← Finset.sum_sub_distrib, basisFlux]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- Cellwise equality of the weak antisymmetric partials with the classical Whitney
curls on the mesh interior. Compactly supported smooth tests are included. -/
def WeakCurl [Fintype C] (h : ℝ) : Prop :=
  ∀ (x : E → ℝ) (a b : Fin 3) (ψ : Point → ℝ), ContDiff ℝ 1 ψ →
    tsupport ψ ⊆ interior (meshDomain cells h) →
    (∑ c, ∫ p in cellDomain (cells c) h,
      scaledForm h (frame.field c x) p a * scalarPartial ψ b p -
        scaledForm h (frame.field c x) p b * scalarPartial ψ a p) =
      ∑ c, ∫ p in cellDomain (cells c) h, curlPair a b (curl (scaledForm h (frame.field c x)) p) * ψ p

variable {frame}

private theorem face_measurable : MeasurableSet faceReference := faceReference_isCompact.measurableSet

private theorem FacetCertificate.cancel {h : ℝ} (cert : FacetCertificate frame h)
    (x : E → ℝ) (a b : Fin 3) (ψ : Point → ℝ) (support : tsupport ψ ⊆ interior (meshDomain cells h))
    (f : C × Fin 4) :
    let term := fun g : C × Fin 4 => ∫ q in faceReference,
      ψ (facePoint (cells g.1) h g.2 q) * ∑ e, x e * basisFlux frame h cert.positive g e a b q
    term (cert.mate f) = -term f := by
  let value (g : C × Fin 4) (q : FacePoint) :=
    ψ (facePoint (cells g.1) h g.2 q) * ∑ e, x e * basisFlux frame h cert.positive g e a b q
  change (∫ q in faceReference, value (cert.mate f) q) = -(∫ q in faceReference, value f q)
  by_cases fixed : cert.mate f = f
  · have hz : (∫ q in faceReference, value f q) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro q hq
      simp [value, image_eq_zero_of_notMem_tsupport (fun ht => cert.exterior f fixed q hq (support ht))]
    rw [fixed, hz, neg_zero]
  · rw [← (cert.preservesArea f).integral_comp' (value (cert.mate f)), ← integral_neg]
    apply setIntegral_congr_fun face_measurable
    intro q hq
    simp [value, cert.coincident f fixed q hq, fun e => cert.oppositeTrace f fixed e a b q hq]

/-- On every interior-supported test, the facet involution cancels the boundary terms.
This holds simultaneously for all real coefficients in the shared directed edge frame. -/
theorem FacetCertificate.weakCurl [Fintype C] {h : ℝ} (cert : FacetCertificate frame h) : WeakCurl frame h := by
  intro x a b ψ hψ support
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simp_rw [cell_green _ h cert.positive _ (smooth_field frame h x _) a b ψ hψ]
  let term (f : C × Fin 4) := ∫ q in faceReference,
    ψ (facePoint (cells f.1) h f.2 q) * ∑ e, x e * basisFlux frame h cert.positive f e a b q
  have expansion (c : C) (i : Fin 4) := field_flux frame h cert.positive x (c,i) a b
  simp_rw [expansion]
  change ∑ c, ∑ i, term (c,i) = 0
  rw [← Fintype.sum_prod_type]
  have perm := cert.mate.bijective.sum_comp term
  have cancel (f : C × Fin 4) : term (cert.mate f) = -term f := cert.cancel x a b ψ support f
  simp only [cancel, Finset.sum_neg_distrib] at perm
  linarith

end

/-- info: 'Max.WhitneyPatchWeakCurl.cell_green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cell_green

/-- info: 'Max.WhitneyPatchWeakCurl.facePoint_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms facePoint_corner

/-- info: 'Max.WhitneyPatchWeakCurl.normal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normal_eq

/-- info: 'Max.WhitneyPatchWeakCurl.basisFlux_corner_eq_rat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms basisFlux_corner_eq_rat

/-- info: 'Max.WhitneyPatchWeakCurl.FacetCertificate.ofRatCorners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FacetCertificate.ofRatCorners

/-- info: 'Max.WhitneyPatchWeakCurl.FacetCertificate.weakCurl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FacetCertificate.weakCurl

end Max.WhitneyPatchWeakCurl
