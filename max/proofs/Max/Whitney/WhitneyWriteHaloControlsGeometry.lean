import Max.Remeshing.RemeshingWhitneyNoDwellGeometry

/-!
# Tensor-weighted Whitney assembly on planar triangles

Coefficient coordinates are integrals on listed directed edges. Each triangle
uses its Cartesian affine barycentric gradients and its signed incidence with
those edges. The mass uses the existing reference Lebesgue moment rule.
-/

namespace Max.WhitneyWriteHaloControlsGeometry

open Matrix MeasureTheory
open RemeshingWhitneyControls (Mat realMat)
open RemeshingWhitneyNoDwellGeometry (Point PointQ affineInterpolation dot point referenceBarycentric)

set_option autoImplicit false

abbrev Edge (V : Type*) := V × V
abbrev Face (V : Type*) := Fin 3 → V
abbrev Tensor := Mat 2 2

structure Mesh (v e f : ℕ) where
  vertex : Fin v → PointQ
  edge : Fin e → Edge (Fin v)
  face : Fin f → Face (Fin v)
  tensor : Fin f → Tensor

def det {R : Type*} [Ring R] (x y : R × R) : R := x.1 * y.2 - x.2 * y.1

def triangleDet (p : Fin 3 → PointQ) : ℚ := det (p 1 - p 0) (p 2 - p 0)

def area (p : Fin 3 → PointQ) : ℚ := |triangleDet p| / 2

def facePoints {v e f : ℕ} (m : Mesh v e f) (i : Fin f) : Fin 3 → PointQ :=
  m.vertex ∘ m.face i

def localBoundary : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (1, 2), (2, 0)]

def edgeSign {V : Type*} [DecidableEq V] (e : Edge V) (a b : V) : ℚ :=
  if e = (a, b) then 1 else if e = (b, a) then -1 else 0

def boundaryEntry {V : Type*} [DecidableEq V] (t : Face V) (e : Edge V) : ℚ :=
  ∑ k, edgeSign e (t (localBoundary k).1) (t (localBoundary k).2)

def curl {v e f : ℕ} (m : Mesh v e f) : Mat f e :=
  of fun i j => boundaryEntry (m.face i) (m.edge j)

def gradient (p : Fin 3 → PointQ) (i : Fin 3) : PointQ :=
  let u := p 1 - p 0
  let v := p 2 - p 0
  let d := triangleDet p
  let g₁ : PointQ := (v.2 / d, -v.1 / d)
  let g₂ : PointQ := (-u.2 / d, u.1 / d)
  ![-(g₁ + g₂), g₁, g₂] i

def barycentric {R : Type*} [Ring R] (v g x : R × R) (i : Fin 3) : R :=
  (if i = 0 then 1 else 0) + dot g (x - v)

def whitneyQ {V : Type*} [DecidableEq V] (v : V → PointQ)
    (t : Face V) (e : Edge V) (x : PointQ) : PointQ :=
  let g := gradient (v ∘ t)
  let b i := barycentric (v (t 0)) (g i) x i
  ∑ k,
    let a := (localBoundary k).1
    let c := (localBoundary k).2
    edgeSign e (t a) (t c) • (b a • g c - b c • g a)

def applyTensor {R : Type*} [Semiring R] (E : Matrix (Fin 2) (Fin 2) R)
    (x : R × R) : R × R :=
  (E 0 0 * x.1 + E 0 1 * x.2, E 1 0 * x.1 + E 1 1 * x.2)

def affineMass (p u v : Fin 3 → PointQ) : ℚ :=
  |triangleDet p| * RemeshingWhitneyNoDwellGeometry.affineMass
    RemeshingWhitneyNoDwellGeometry.coarseFace u v

/-- Cell integral against a constant material-weighted vector. -/
def constantMoment {V : Type*} [DecidableEq V] (v : V → PointQ) (t : Face V)
    (E : Tensor) (e : Edge V) (w : PointQ) : ℚ :=
  affineMass (v ∘ t) (fun i => whitneyQ v t e (v (t i))) (fun _ => applyTensor E w)

/-- Consistent mass from the signed Whitney basis and the exact affine moment rule. -/
def cellMass {V : Type*} [DecidableEq V] (v : V → PointQ) (t : Face V) (E : Tensor)
    (e e' : Edge V) : ℚ :=
  affineMass (v ∘ t) (fun i => whitneyQ v t e (v (t i)))
    (fun i => applyTensor E (whitneyQ v t e' (v (t i))))

def electricMass {v e f : ℕ} (m : Mesh v e f) : Mat e e :=
  of fun i j => ∑ k, cellMass m.vertex (m.face k) (m.tensor k) (m.edge i) (m.edge j)

/-- Each magnetic basis form is constant with unit oriented cell flux. -/
def magneticMass {v e f : ℕ} (m : Mesh v e f) (ν : ℚ) : Mat f f :=
  diagonal fun k => ν / area (facePoints m k)

/-- Exact line integral of an affine one-form on a directed segment. -/
def segmentIntegral {V : Type*} (v : V → PointQ) (e : Edge V) (w : PointQ → PointQ) : ℚ :=
  let a := v e.1
  let b := v e.2
  dot (w ((1 / 2 : ℚ) • (a + b))) (b - a)

/-- The parent used for each fine edge must contain that segment. -/
def electricInjection {vc vf ec ef fc ff : ℕ} (c : Mesh vc ec fc) (f : Mesh vf ef ff)
    (owner : Fin ef → Fin fc) : Mat ef ec :=
  of fun i j => segmentIntegral f.vertex (f.edge i)
    (whitneyQ c.vertex (c.face (owner i)) (c.edge j))

/-- Oriented indicator of a nondegenerate fine edge segment contained in a coarse edge. -/
def subsegmentSign {V W : Type*} (coarseVertex : V → PointQ) (fineVertex : W → PointQ)
    (e : Edge V) (s : Edge W) : ℚ :=
  let a := coarseVertex e.1
  let axis := coarseVertex e.2 - a
  let x := fineVertex s.1 - a
  let y := fineVertex s.2 - a
  let width := dot axis axis
  let t := dot x axis
  let u := dot y axis
  if det axis x = 0 ∧ det axis y = 0 ∧ 0 ≤ t ∧ t ≤ width ∧ 0 ≤ u ∧ u ≤ width then
    if t < u then 1 else if u < t then -1 else 0
  else 0

def electricAgglomeration {vc vf ec ef fc ff : ℕ} (c : Mesh vc ec fc) (f : Mesh vf ef ff) :
    Mat ec ef := of fun i j => subsegmentSign c.vertex f.vertex (c.edge i) (f.edge j)

/-- A constant coarse top form has fine flux proportional to signed area. -/
def magneticInjection {vc vf ec ef fc ff : ℕ} (c : Mesh vc ec fc) (f : Mesh vf ef ff)
    (parent : Fin ff → Fin fc) : Mat ff fc :=
  of fun i j => if parent i = j then triangleDet (facePoints f i) / triangleDet (facePoints c j) else 0

/-- Sum fine fluxes with each child oriented as its parent. -/
def fluxSum {vc vf ec ef fc ff : ℕ} (c : Mesh vc ec fc) (f : Mesh vf ef ff)
    (parent : Fin ff → Fin fc) : Mat fc ff :=
  of fun i j => if parent j = i then
    let orientations := triangleDet (facePoints c i) * triangleDet (facePoints f j)
    if 0 < orientations then 1 else if orientations < 0 then -1 else 0
  else 0

noncomputable section

private def chartLinear (p : Fin 3 → PointQ) : Point →L[ℝ] Point :=
  let u := point (p 1) - point (p 0)
  let v := point (p 2) - point (p 0)
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y := ContinuousLinearMap.snd ℝ ℝ ℝ
  (u.1 • x + v.1 • y).prod (u.2 • x + v.2 • y)

private theorem chartLinear_apply (p : Fin 3 → PointQ) (x : Point) :
    chartLinear p x = x.1 • (point (p 1) - point (p 0)) +
      x.2 • (point (p 2) - point (p 0)) := by
  ext <;> simp [chartLinear, mul_comm]

def chart (p : Fin 3 → PointQ) (x : Point) : Point :=
  chartLinear p x + point (p 0)

theorem chart_apply (p : Fin 3 → PointQ) (x : Point) :
    chart p x = x.1 • (point (p 1) - point (p 0)) +
      x.2 • (point (p 2) - point (p 0)) + point (p 0) := by
  rw [chart, chartLinear_apply]

def carrier (p : Fin 3 → PointQ) : Set Point :=
  chart p '' TetrahedronMoments.triangle 1

private theorem chart_det (p : Fin 3 → PointQ) :
    (chartLinear p).det = (triangleDet p : ℝ) := by
  change LinearMap.det (chartLinear p).toLinearMap = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, chartLinear_apply, triangleDet, det, point, mul_comm]

private theorem referenceClosed : IsClosed (TetrahedronMoments.triangle 1) :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

theorem integral_chart (p : Fin 3 → PointQ) (hp : triangleDet p ≠ 0) (w : Point → ℝ) :
    (∫ x in carrier p, w x) =
      |(triangleDet p : ℝ)| * ∫ x in TetrahedronMoments.triangle 1, w (chart p x) := by
  letI : (volume : Measure Point).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hd : LinearMap.det (chartLinear p).toLinearMap ≠ 0 := by
    change (chartLinear p).det ≠ 0
    rw [chart_det, Rat.cast_ne_zero]
    exact hp
  have hinj := (LinearMap.equivOfDetNeZero (chartLinear p).toLinearMap hd).injective
  unfold carrier chart
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume referenceClosed.measurableSet
    (f' := fun _ => chartLinear p)
    (fun x _ => ((chartLinear p).hasFDerivAt.add_const (point (p 0))).hasFDerivWithinAt)
    (fun _ _ _ _ h => hinj (add_right_cancel h)) w]
  simp only [chart_det, smul_eq_mul, integral_const_mul]

private theorem reference_chart (x : Point) :
    RemeshingWhitneyNoDwellGeometry.faceChart RemeshingWhitneyNoDwellGeometry.coarseFace x = x := by
  let p := RemeshingWhitneyNoDwellGeometry.facePoint RemeshingWhitneyNoDwellGeometry.coarseFace
  change chartLinear p x + point (p 0) = x
  rw [chartLinear_apply]
  ext <;> norm_num [p, RemeshingWhitneyNoDwellGeometry.facePoint,
    RemeshingWhitneyNoDwellGeometry.coarseFace, RemeshingWhitneyNoDwellGeometry.vertex,
    point, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

/-- Physical Cartesian integration from the affine samples on a general triangle. -/
theorem integral_affineMass (p u v : Fin 3 → PointQ) (hp : triangleDet p ≠ 0)
    (w z : Point → Point) (hw : ∀ x, w (chart p x) = affineInterpolation u x)
    (hz : ∀ x, z (chart p x) = affineInterpolation v x) :
    (∫ x in carrier p, dot (w x) (z x)) = (affineMass p u v : ℝ) := by
  have href : RemeshingWhitneyNoDwellGeometry.triangleDet
      RemeshingWhitneyNoDwellGeometry.coarseFace ≠ 0 :=
    ne_of_gt RemeshingWhitneyNoDwellGeometry.counterclockwise.1
  have integralRef := RemeshingWhitneyNoDwellGeometry.integral_affineMass
    RemeshingWhitneyNoDwellGeometry.coarseFace href (affineInterpolation u) (affineInterpolation v)
    u v (fun x => congrArg _ (reference_chart x)) (fun x => congrArg _ (reference_chart x))
  rw [RemeshingWhitneyNoDwellGeometry.coarse_carrier] at integralRef
  rw [integral_chart p hp]
  simp_rw [hw, hz, integralRef, affineMass, Rat.cast_mul, Rat.cast_abs]

def whitney {V : Type*} [DecidableEq V] (v : V → PointQ)
    (t : Face V) (e : Edge V) (x : Point) : Point :=
  let g i := point (gradient (v ∘ t) i)
  let b i := barycentric (point (v (t 0))) (g i) x i
  ∑ k,
    let a := (localBoundary k).1
    let c := (localBoundary k).2
    (edgeSign e (t a) (t c) : ℝ) • (b a • g c - b c • g a)

private theorem barycentric_point (v g x : PointQ) (i : Fin 3) :
    barycentric (point v) (point g) (point x) i = ((barycentric v g x i : ℚ) : ℝ) := by
  by_cases hi : i = 0 <;> simp [barycentric, dot, point, hi]

theorem point_whitneyQ {V : Type*} [DecidableEq V] (v : V → PointQ)
    (t : Face V) (e : Edge V) (x : PointQ) :
    whitney v t e (point x) = point (whitneyQ v t e x) := by
  unfold whitney whitneyQ
  simp_rw [barycentric_point]
  ext <;> simp [point, Prod.fst_sum, Prod.snd_sum]

private theorem barycentric_chart (p : Fin 3 → PointQ) (v g : Point) (i : Fin 3) (x : Point) :
    barycentric v g (chart p x) i =
      ∑ j, referenceBarycentric x j * barycentric v g (point (p j)) i := by
  by_cases hi : i = 0 <;>
    simp [barycentric, hi, chart, chartLinear_apply, referenceBarycentric, Fin.sum_univ_three,
      dot, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> ring

theorem whitney_interpolation {V : Type*} [DecidableEq V] (v : V → PointQ)
    (t : Face V) (e : Edge V) (p : Fin 3 → PointQ) (x : Point) :
    whitney v t e (chart p x) = affineInterpolation (fun i => whitneyQ v t e (p i)) x := by
  ext <;>
    simp [affineInterpolation, ← point_whitneyQ, whitney, barycentric_chart, Fin.sum_univ_three] <;>
    ring

private theorem applyTensor_interpolation (E : Tensor) (v : Fin 3 → PointQ) (x : Point) :
    applyTensor (realMat E) (affineInterpolation v x) =
      affineInterpolation (fun i => applyTensor E (v i)) x := by
  ext <;> simp [affineInterpolation, applyTensor, realMat, point, Fin.sum_univ_three] <;> ring

/-- Each assembled tensor-weighted entry integrates the two Cartesian Whitney fields. -/
theorem integral_cellMass {V : Type*} [DecidableEq V] (v : V → PointQ)
    (t : Face V) (E : Tensor) (e e' : Edge V) (ht : triangleDet (v ∘ t) ≠ 0) :
    (∫ x in carrier (v ∘ t), dot (whitney v t e x) (applyTensor (realMat E) (whitney v t e' x))) =
      (cellMass v t E e e' : ℝ) := by
  apply integral_affineMass _ _ _ ht
  · exact whitney_interpolation v t e (v ∘ t)
  · intro x
    rw [whitney_interpolation, applyTensor_interpolation]
    rfl

/-- The constant-field load is the corresponding Lebesgue integral on the cell. -/
theorem integral_constantMoment {V : Type*} [DecidableEq V] (v : V → PointQ)
    (t : Face V) (E : Tensor) (e : Edge V) (w : PointQ) (ht : triangleDet (v ∘ t) ≠ 0) :
    (∫ x in carrier (v ∘ t), dot (whitney v t e x) (applyTensor (realMat E) (point w))) =
      (constantMoment v t E e w : ℝ) := by
  apply integral_affineMass _ _ _ ht
  · exact whitney_interpolation v t e (v ∘ t)
  · intro x
    ext <;> simp [applyTensor, affineInterpolation, referenceBarycentric, Fin.sum_univ_three,
      realMat, point, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> ring

end

end Max.WhitneyWriteHaloControlsGeometry

/-- info: 'Max.WhitneyWriteHaloControlsGeometry.integral_cellMass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyWriteHaloControlsGeometry.integral_cellMass
