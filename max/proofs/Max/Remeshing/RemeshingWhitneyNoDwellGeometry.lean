import Max.Remeshing.RemeshingWhitneyControls
import Max.Remeshing.TetrahedronMoments
import Mathlib.LinearAlgebra.Basis.Fin

/-!
# Geometry of the remeshing no-dwell example

An oriented unit right triangle is bisected along the segment from vertex 0 to
the midpoint of edge 12. The Whitney coefficient convention is an integral on
each directed edge or oriented face, in the listed order.
-/

namespace Max.RemeshingWhitneyNoDwellGeometry

open Matrix MeasureTheory Set
open RemeshingWhitneyControls (Mat)

set_option autoImplicit false

abbrev PointQ := ℚ × ℚ
abbrev Point := ℝ × ℝ
abbrev Edge := Fin 4 × Fin 4
abbrev Face := Fin 3 → Fin 4

structure Mesh (e f : ℕ) where
  edge : Fin e → Edge
  face : Fin f → Face

def vertex : Fin 4 → PointQ := ![(0, 0), (1, 0), (0, 1), (1 / 2, 1 / 2)]

def coarseFace : Face := ![0, 1, 2]
def firstChild : Face := ![0, 1, 3]
def secondChild : Face := ![0, 3, 2]

def coarseMesh : Mesh 3 1 := ⟨![(0, 1), (0, 2), (1, 2)], ![coarseFace]⟩
def fineMesh : Mesh 5 2 := ⟨![(0, 1), (0, 2), (0, 3), (1, 3), (2, 3)],
  ![firstChild, secondChild]⟩

abbrev ElectricSize (fine : Bool) : ℕ := if fine then 5 else 3
abbrev MagneticSize (fine : Bool) : ℕ := if fine then 2 else 1

def localMesh : (fine : Bool) → Mesh (ElectricSize fine) (MagneticSize fine)
  | false => coarseMesh
  | true => fineMesh

def componentIsFine (refined : Bool) (i : Fin 3) : Bool := refined && i == 0

/-- Each phase refines at most the component at the origin. -/
def componentMesh (refined : Bool) (i : Fin 3) :
    Mesh (ElectricSize (componentIsFine refined i)) (MagneticSize (componentIsFine refined i)) :=
  localMesh (componentIsFine refined i)

@[simp] theorem componentIsFine_false (i : Fin 3) : componentIsFine false i = false := rfl
@[simp] theorem componentIsFine_zero (refined : Bool) : componentIsFine refined 0 = refined := by
  cases refined <;> rfl
@[simp] theorem componentIsFine_of_ne (refined : Bool) {i : Fin 3} (hi : i ≠ 0) :
    componentIsFine refined i = false := by simp [componentIsFine, hi]

theorem componentMesh_unchanged (refined : Bool) {i : Fin 3} (hi : i ≠ 0) :
    HEq (componentMesh refined i) coarseMesh := by
  have h (fine : Bool) (he : fine = false) : HEq (localMesh fine) coarseMesh := by
    subst fine
    rfl
  exact h _ (componentIsFine_of_ne refined hi)

def facePoint (t : Face) (i : Fin 3) : PointQ := vertex (t i)

def dot {R : Type*} [Ring R] (p q : R × R) : R := p.1 * q.1 + p.2 * q.2
private def det {R : Type*} [Ring R] (p q : R × R) : R := p.1 * q.2 - p.2 * q.1

def triangleDet (t : Face) : ℚ :=
  det (facePoint t 1 - facePoint t 0) (facePoint t 2 - facePoint t 0)

def triangleArea (t : Face) : ℚ := |triangleDet t| / 2

theorem counterclockwise :
    0 < triangleDet coarseFace ∧ 0 < triangleDet firstChild ∧ 0 < triangleDet secondChild :=
  by decide +kernel

private def localBoundary : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (1, 2), (2, 0)]

private def edgeSign (e : Edge) (a b : Fin 4) : ℚ :=
  if e = (a, b) then 1 else if e = (b, a) then -1 else 0

/-- Oriented boundary of a triangle in a global edge coordinate. -/
def boundaryEntry (t : Face) (e : Edge) : ℚ :=
  ∑ k, edgeSign e (t (localBoundary k).1) (t (localBoundary k).2)

def curlMatrix {e f : ℕ} (mesh : Mesh e f) : Mat f e :=
  of fun i j => boundaryEntry (mesh.face i) (mesh.edge j)

/-- Gradients of the three affine barycentric coordinates in Cartesian axes. -/
def barycentricGradient (t : Face) (i : Fin 3) : PointQ :=
  let u := facePoint t 1 - facePoint t 0
  let v := facePoint t 2 - facePoint t 0
  let d := triangleDet t
  let g₁ : PointQ := (v.2 / d, -v.1 / d)
  let g₂ : PointQ := (-u.2 / d, u.1 / d)
  ![-(g₁ + g₂), g₁, g₂] i

def barycentricQ (t : Face) (i : Fin 3) (p : PointQ) : ℚ :=
  (if i = 0 then 1 else 0) + dot (barycentricGradient t i) (p - facePoint t 0)

private def vertexCoordinates (t : Face) : Prop :=
  ∀ i j, barycentricQ t i (facePoint t j) = if i = j then 1 else 0

private theorem vertex_coordinates :
    vertexCoordinates coarseFace ∧ vertexCoordinates firstChild ∧ vertexCoordinates secondChild := by
  unfold vertexCoordinates
  decide +kernel

/-- Restriction of a global edge's Whitney one-form to a face, with its directed sign. -/
def whitneyQ (t : Face) (e : Edge) (p : PointQ) : PointQ :=
  ∑ k,
    let a := (localBoundary k).1
    let b := (localBoundary k).2
    edgeSign e (t a) (t b) •
      (barycentricQ t a p • barycentricGradient t b -
        barycentricQ t b p • barycentricGradient t a)

/-- Reference first-by-first barycentric moments, including the reference area factor. -/
def referenceMoment (i j : Fin 3) : ℚ := (if i = j then 2 else 1) / 24

/-- Exact integral of the dot product of two affine fields given their vertex samples. -/
def affineMass (t : Face) (u v : Fin 3 → PointQ) : ℚ :=
  |triangleDet t| * ∑ i, ∑ j, referenceMoment i j * dot (u i) (v j)

def faceElectricMass (t : Face) (e e' : Edge) : ℚ :=
  affineMass t (fun i => whitneyQ t e (facePoint t i)) (fun i => whitneyQ t e' (facePoint t i))

def electricMass {e f : ℕ} (mesh : Mesh e f) : Mat e e :=
  of fun i j => ∑ k, faceElectricMass (mesh.face k) (mesh.edge i) (mesh.edge j)

/-- The top form on each face has constant coefficient `1 / area` and integral one. -/
def magneticMass {e f : ℕ} (mesh : Mesh e f) : Mat f f :=
  diagonal fun i => 1 / triangleArea (mesh.face i)

theorem coarse_assembly : electricMass coarseMesh = RemeshingWhitneyControls.coarseElectricMass ∧
    magneticMass coarseMesh = RemeshingWhitneyControls.coarseMagneticMass ∧
    curlMatrix coarseMesh = RemeshingWhitneyControls.coarseCurl := by decide +kernel

theorem fine_assembly : electricMass fineMesh = RemeshingWhitneyControls.fineElectricMass ∧
    magneticMass fineMesh = RemeshingWhitneyControls.fineMagneticMass ∧
    curlMatrix fineMesh = RemeshingWhitneyControls.fineCurl := by decide +kernel

/-- The electric read sums the face-boundary circulations, canceling internal edges. -/
def electricRead {e f : ℕ} (mesh : Mesh e f) (j : Fin e) : ℚ :=
  ∑ i, boundaryEntry (mesh.face i) (mesh.edge j)

/-- The magnetic read sums fluxes, with unit weight from each face's unit-integral basis. -/
def magneticRead {e f : ℕ} (mesh : Mesh e f) (i : Fin f) : ℚ :=
  triangleArea (mesh.face i) / triangleArea (mesh.face i)

private def centroid : PointQ := (1 / 3 : ℚ) • ∑ i, facePoint coarseFace i

/-- Unit-circulation affine rotation about the centroid of the coarse triangle. -/
def rotationQ (p : PointQ) : PointQ := (centroid.2 - p.2, p.1 - centroid.1)

/-- Exact oriented segment integration of an affine one-form by its midpoint value. -/
def affineEdgeIntegral (e : Edge) (f : PointQ → PointQ) : ℚ :=
  let a := vertex e.1
  let b := vertex e.2
  dot (f ((1 / 2 : ℚ) • (a + b))) (b - a)

def electricLift {e f : ℕ} (mesh : Mesh e f) (j : Fin e) : ℚ :=
  affineEdgeIntegral (mesh.edge j) rotationQ

/-- Integrate the normalized constant top form on each face of the target mesh. -/
def magneticLift {e f : ℕ} (mesh : Mesh e f) (i : Fin f) : ℚ :=
  triangleArea (mesh.face i) / triangleArea coarseFace

def coarseReadE : Fin 3 → ℚ := electricRead coarseMesh
def fineReadE : Fin 5 → ℚ := electricRead fineMesh
def coarseReadB : Fin 1 → ℚ := magneticRead coarseMesh
def fineReadB : Fin 2 → ℚ := magneticRead fineMesh
def coarseLiftE : Fin 3 → ℚ := electricLift coarseMesh
def fineLiftE : Fin 5 → ℚ := electricLift fineMesh
def coarseLiftB : Fin 1 → ℚ := magneticLift coarseMesh
def fineLiftB : Fin 2 → ℚ := magneticLift fineMesh

theorem coarseReadE_eq : coarseReadE = ![1, -1, 1] := by decide +kernel
theorem fineReadE_eq : fineReadE = ![1, -1, 0, 1, -1] := by decide +kernel
theorem coarseReadB_eq : coarseReadB = ![1] := by decide +kernel
theorem fineReadB_eq : fineReadB = ![1, 1] := by decide +kernel
theorem coarseLiftE_eq : coarseLiftE = ![1 / 3, -1 / 3, 1 / 3] := by decide +kernel
theorem fineLiftE_eq : fineLiftE = ![1 / 3, -1 / 3, 0, 1 / 6, -1 / 6] := by decide +kernel
theorem coarseLiftB_eq : coarseLiftB = ![1] := by decide +kernel
theorem fineLiftB_eq : fineLiftB = ![1 / 2, 1 / 2] := by decide +kernel

/-- The Whitney inclusion evaluates coarse fields on the new oriented edges and faces. -/
theorem geometric_refine :
    (of fun i j => affineEdgeIntegral (fineMesh.edge i) (whitneyQ coarseFace (coarseMesh.edge j))) =
      RemeshingWhitneyControls.refineE ∧
    (of fun i (_ : Fin 1) => magneticLift fineMesh i) = RemeshingWhitneyControls.refineB :=
  by decide +kernel

noncomputable section

def point (p : PointQ) : Point := (p.1, p.2)

private def faceChartLinear (t : Face) : Point →L[ℝ] Point :=
  let u := point (facePoint t 1) - point (facePoint t 0)
  let v := point (facePoint t 2) - point (facePoint t 0)
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y := ContinuousLinearMap.snd ℝ ℝ ℝ
  (u.1 • x + v.1 • y).prod (u.2 • x + v.2 • y)

private theorem faceChartLinear_apply (t : Face) (p : Point) :
    faceChartLinear t p = p.1 • (point (facePoint t 1) - point (facePoint t 0)) +
      p.2 • (point (facePoint t 2) - point (facePoint t 0)) := by
  ext <;> simp [faceChartLinear, mul_comm]

def faceChart (t : Face) (p : Point) : Point := faceChartLinear t p + point (facePoint t 0)

def faceCarrier (t : Face) : Set Point := faceChart t '' TetrahedronMoments.triangle 1

private theorem chart_coarse (p : Point) : faceChart coarseFace p = p := by
  ext <;> norm_num [faceChart, faceChartLinear_apply, point, facePoint, coarseFace, vertex,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private theorem chart_first (p : Point) : faceChart firstChild p = (p.1 + p.2 / 2, p.2 / 2) := by
  ext <;> norm_num [faceChart, faceChartLinear_apply, point, facePoint, firstChild, vertex,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> ring

private theorem chart_second (p : Point) : faceChart secondChild p = (p.1 / 2, p.1 / 2 + p.2) := by
  ext <;> norm_num [faceChart, faceChartLinear_apply, point, facePoint, secondChild, vertex,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] <;> ring

theorem coarse_carrier : faceCarrier coarseFace = TetrahedronMoments.triangle 1 := by
  simp [faceCarrier, chart_coarse]

private theorem mem_firstChild (p : Point) :
    p ∈ faceCarrier firstChild ↔ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 + p.2 ≤ 1 := by
  constructor
  · rintro ⟨q, ⟨hx, hy, hsum⟩, rfl⟩
    rw [chart_first]
    dsimp
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hy, hyx, hsum⟩
    refine ⟨(p.1 - p.2, 2 * p.2), ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩, ?_⟩
    rw [chart_first]
    ext <;> dsimp <;> linarith

private theorem mem_secondChild (p : Point) :
    p ∈ faceCarrier secondChild ↔ 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 + p.2 ≤ 1 := by
  constructor
  · rintro ⟨q, ⟨hx, hy, hsum⟩, rfl⟩
    rw [chart_second]
    dsimp
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hx, hxy, hsum⟩
    refine ⟨(2 * p.1, p.2 - p.1), ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩, ?_⟩
    rw [chart_second]
    ext <;> dsimp <;> linarith

theorem bisected_carrier : faceCarrier firstChild ∪ faceCarrier secondChild = faceCarrier coarseFace := by
  ext p
  rw [mem_union, mem_firstChild, mem_secondChild, coarse_carrier]
  change (_ ∨ _) ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1
  constructor
  · rintro (⟨hy, hyx, hsum⟩ | ⟨hx, hxy, hsum⟩)
    · exact ⟨hy.trans hyx, hy, hsum⟩
    · exact ⟨hx, hx.trans hxy, hsum⟩
  · rintro ⟨hx, hy, hsum⟩
    exact (le_total p.2 p.1).imp (fun h => ⟨hy, h, hsum⟩) (fun h => ⟨hx, h, hsum⟩)

/-- The two triangles meet exactly on the new edge. -/
theorem bisected_intersection :
    faceCarrier firstChild ∩ faceCarrier secondChild =
      {p | p.1 = p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ 1 / 2} := by
  ext p
  rw [mem_inter_iff, mem_firstChild, mem_secondChild, mem_setOf_eq]
  constructor
  · rintro ⟨⟨_, hyx, hsum⟩, hx, hxy, _⟩
    exact ⟨hxy.antisymm hyx, hx, by linarith⟩
  · rintro ⟨hxy, hx, hhalf⟩
    exact ⟨⟨by linarith, hxy.ge, by linarith⟩, hx, hxy.le, by linarith⟩

theorem bisected_interiors_disjoint :
    Disjoint (interior (faceCarrier firstChild)) (interior (faceCarrier secondChild)) := by
  rw [Set.disjoint_left]
  rintro ⟨x, y⟩ hfirst hsecond
  have hsub : interior (faceCarrier firstChild) ∩ interior (faceCarrier secondChild) ⊆
      faceCarrier firstChild ∩ faceCarrier secondChild := inter_subset_inter interior_subset interior_subset
  have hinter : (x, y) ∈ interior (faceCarrier firstChild) ∩ interior (faceCarrier secondChild) :=
    ⟨hfirst, hsecond⟩
  have hxy : x = y := (Set.mem_setOf.mp (bisected_intersection ▸ hsub hinter)).1
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (isOpen_interior.inter isOpen_interior) (x, y) hinter
  have hball : (x + ε / 2, y) ∈ Metric.ball (x, y) ε := by
    rw [Metric.mem_ball, dist_prod_same_right, Real.dist_eq]
    rw [show x + ε / 2 - x = ε / 2 by ring, abs_of_pos (by positivity)]
    linarith
  have heq : x + ε / 2 = y := (Set.mem_setOf.mp (bisected_intersection ▸ hsub (hb hball))).1
  linarith

/-- The three right triangles are translated by two units in the x-direction. -/
def componentOffset (i : Fin 3) : Point := (2 * i.val, 0)

/-- The physical coordinates of a point in one of the three component charts. -/
def componentPoint (i : Fin 3) (p : Point) : Point := p + componentOffset i

@[simp] theorem componentPoint_zero (p : Point) : componentPoint 0 p = p := by
  ext <;> norm_num [componentPoint, componentOffset]

def componentCarrier (i : Fin 3) : Set Point := componentPoint i '' faceCarrier coarseFace

theorem component_carriers_disjoint :
    Pairwise (fun i j : Fin 3 => Disjoint (componentCarrier i) (componentCarrier j)) := by
  have xbounds (i : Fin 3) (p : Point) (hp : p ∈ componentCarrier i) :
      2 * (i.val : ℝ) ≤ p.1 ∧ p.1 ≤ 2 * (i.val : ℝ) + 1 := by
    obtain ⟨q, hq, rfl⟩ := hp
    rw [coarse_carrier] at hq
    rcases hq with ⟨hx, hy, hsum⟩
    dsimp [componentPoint, componentOffset]
    exact ⟨by linarith, by linarith⟩
  intro i j hij
  rw [Set.disjoint_left]
  intro p hp hq
  obtain ⟨hi, hi'⟩ := xbounds i p hp
  obtain ⟨hj, hj'⟩ := xbounds j p hq
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · have hcast : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
    linarith
  · have hcast : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
    linarith

private theorem coarse_faces_cover : (⋃ k, faceCarrier (coarseMesh.face k)) = faceCarrier coarseFace := by
  ext p
  simp only [mem_iUnion]
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k
    exact hk
  · exact fun hp => ⟨0, hp⟩

private theorem fine_faces_cover : (⋃ k, faceCarrier (fineMesh.face k)) = faceCarrier coarseFace := by
  rw [← bisected_carrier]
  ext p
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr hk
  · exact fun hp => hp.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)

private theorem local_faces_cover (fine : Bool) :
    (⋃ k, faceCarrier ((localMesh fine).face k)) = faceCarrier coarseFace := by
  cases fine
  · exact coarse_faces_cover
  · exact fine_faces_cover

/-- The two phases have the same translated support in every component. -/
theorem component_faces_cover (refined : Bool) (i : Fin 3) :
    componentPoint i '' (⋃ k, faceCarrier ((componentMesh refined i).face k)) = componentCarrier i := by
  rw [componentMesh, local_faces_cover, componentCarrier]

private theorem interval_beta (t : ℝ) (a b : ℕ) :
    (∫ x in 0..t, (t - x) ^ a * x ^ b) =
      t ^ (a + b + 1) * ((a.factorial : ℝ) * b.factorial / (a + b + 1).factorial) := by
  induction a generalizing b with
  | zero =>
    simp only [pow_zero, one_mul, Nat.zero_add, Nat.factorial_zero, integral_pow,
      zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp
    norm_num
  | succ a ih =>
    have sub (x : ℝ) : (t - x) ^ (a + 1) * x ^ b =
        t * ((t - x) ^ a * x ^ b) - (t - x) ^ a * x ^ (b + 1) := by
      rw [pow_succ, pow_succ x]
      ring
    have cont (k : ℕ) : Continuous (fun x : ℝ => (t - x) ^ a * x ^ k) := by fun_prop
    simp_rw [sub]
    rw [intervalIntegral.integral_sub (((cont b).intervalIntegrable _ _).const_mul t)
      ((cont (b + 1)).intervalIntegrable _ _), intervalIntegral.integral_const_mul, ih b, ih (b + 1),
      show a + 1 + b + 1 = (a + b + 1) + 1 by omega,
      show a + (b + 1) + 1 = (a + b + 1) + 1 by omega,
      Nat.factorial_succ (a + b + 1), Nat.factorial_succ a, Nat.factorial_succ b,
      pow_succ t (a + b + 1)]
    push_cast
    field_simp
    ring

private def referenceMonomial (a b c : ℕ) (p : Point) : ℝ :=
  (1 - p.1 - p.2) ^ a * p.1 ^ b * p.2 ^ c

private theorem integral_referenceMonomial (a b c : ℕ) :
    (∫ p in TetrahedronMoments.triangle 1, referenceMonomial a b c p) =
      (a.factorial : ℝ) * b.factorial * c.factorial / (2 + a + b + c).factorial := by
  have inner (x : ℝ) :
      (∫ y in 0..1 - x, referenceMonomial a b c (x, y)) =
        ((a.factorial : ℝ) * c.factorial / (a + c + 1).factorial) *
          ((1 - x) ^ (a + c + 1) * x ^ b) := by
    calc
      _ = ∫ y in 0..1 - x, x ^ b * ((1 - x - y) ^ a * y ^ c) := by
        exact intervalIntegral.integral_congr fun y _ => by unfold referenceMonomial; dsimp; ring
      _ = _ := by rw [intervalIntegral.integral_const_mul, interval_beta]; ring
  rw [TetrahedronMoments.integral_triangle 1 zero_le_one
    (f := referenceMonomial a b c) (by unfold referenceMonomial; fun_prop)]
  simp_rw [inner]
  rw [intervalIntegral.integral_const_mul, interval_beta, one_pow, one_mul,
    show a + c + 1 + b + 1 = 2 + a + b + c by omega]
  field_simp

def referenceBarycentric (p : Point) : Fin 3 → ℝ := ![1 - p.1 - p.2, p.1, p.2]

/-- Every reference second moment is a Lebesgue integral on the closed unit triangle. -/
theorem integral_referenceMoment (i j : Fin 3) :
    (∫ p in TetrahedronMoments.triangle 1, referenceBarycentric p i * referenceBarycentric p j) =
      (referenceMoment i j : ℝ) := by
  let e (k : Fin 3) : ℕ := (if i = k then 1 else 0) + (if j = k then 1 else 0)
  have monomial (p : Point) : referenceBarycentric p i * referenceBarycentric p j =
      referenceMonomial (e 0) (e 1) (e 2) p := by
    fin_cases i <;> fin_cases j <;>
      norm_num [e, referenceBarycentric, referenceMonomial, Matrix.cons_val, Fin.ext_iff, pow_two] <;>
      ring
  simp_rw [monomial, integral_referenceMonomial]
  fin_cases i <;> fin_cases j <;> norm_num [e, referenceMoment, Fin.ext_iff, Nat.factorial_succ]

private theorem reference_closed : IsClosed (TetrahedronMoments.triangle 1) :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

private theorem integrableOn_triangle {f : Point → ℝ} (hf : Continuous f) :
    IntegrableOn f (TetrahedronMoments.triangle 1) := by
  have box := isCompact_Icc (a := (0 : ℝ)) (b := 1)
  apply (hf.continuousOn.integrableOn_compact (box.prod box)).mono_set
  intro p ⟨hx, hy, hsum⟩
  exact ⟨⟨hx, by linarith⟩, hy, by linarith⟩

private theorem faceChart_det (t : Face) : (faceChartLinear t).det = (triangleDet t : ℝ) := by
  change LinearMap.det (faceChartLinear t).toLinearMap = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, faceChartLinear_apply, triangleDet, det, point, mul_comm]

/-- The determinant weights Lebesgue integration on each face and any of its translates. -/
theorem integral_faceChart_translate (t : Face) (hd : triangleDet t ≠ 0) (offset : Point)
    (f : Point → ℝ) :
    (∫ x in (fun p => faceChart t p + offset) '' TetrahedronMoments.triangle 1, f x) =
      |(triangleDet t : ℝ)| * ∫ p in TetrahedronMoments.triangle 1, f (faceChart t p + offset) := by
  letI : (volume : Measure Point).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hd' : LinearMap.det (faceChartLinear t).toLinearMap ≠ 0 := by
    change (faceChartLinear t).det ≠ 0
    rw [faceChart_det, Rat.cast_ne_zero]
    exact hd
  have hinj : Function.Injective (faceChartLinear t) := by
    intro x y hxy
    apply (LinearMap.equivOfDetNeZero (faceChartLinear t).toLinearMap hd').injective
    exact hxy
  unfold faceChart
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume reference_closed.measurableSet
    (f' := fun _ => faceChartLinear t)
    (fun p _ => ((faceChartLinear t).hasFDerivAt.add_const (point (facePoint t 0))).add_const
      offset |>.hasFDerivWithinAt)
    (fun _ _ _ _ h => hinj (add_right_cancel (add_right_cancel h))) f]
  simp only [faceChart_det, smul_eq_mul, integral_const_mul]

theorem integral_faceChart (t : Face) (hd : triangleDet t ≠ 0) (f : Point → ℝ) :
    (∫ x in faceCarrier t, f x) =
      |(triangleDet t : ℝ)| * ∫ p in TetrahedronMoments.triangle 1, f (faceChart t p) := by
  simpa only [faceCarrier, add_zero] using integral_faceChart_translate t hd 0 f

private theorem continuous_referenceBarycentric (i : Fin 3) :
    Continuous (fun p => referenceBarycentric p i) := by
  fin_cases i <;> simp [referenceBarycentric, Matrix.cons_val] <;> fun_prop

def affineInterpolation (u : Fin 3 → PointQ) (p : Point) : Point :=
  ∑ i, referenceBarycentric p i • point (u i)

private theorem point_dot (u v : PointQ) : dot (point u) (point v) = ((dot u v : ℚ) : ℝ) := by
  simp [point, dot]

private theorem dot_affineInterpolation (u v : Fin 3 → PointQ) (p : Point) :
    dot (affineInterpolation u p) (affineInterpolation v p) =
      ∑ i, ∑ j, dot (point (u i)) (point (v j)) * (referenceBarycentric p i * referenceBarycentric p j) := by
  simp only [affineInterpolation, dot, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  rw [Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Physical Cartesian integral for fields with the stated affine vertex samples. -/
theorem integral_affineMass (t : Face) (hd : triangleDet t ≠ 0) (f g : Point → Point)
    (u v : Fin 3 → PointQ) (hf : ∀ p, f (faceChart t p) = affineInterpolation u p)
    (hg : ∀ p, g (faceChart t p) = affineInterpolation v p) :
    (∫ x in faceCarrier t, dot (f x) (g x)) = (affineMass t u v : ℝ) := by
  have cont (i j : Fin 3) : Continuous (fun p => dot (point (u i)) (point (v j)) *
      (referenceBarycentric p i * referenceBarycentric p j)) :=
    continuous_const.mul ((continuous_referenceBarycentric i).mul (continuous_referenceBarycentric j))
  rw [integral_faceChart t hd]
  simp_rw [hf, hg, dot_affineInterpolation]
  rw [integral_finsetSum _ (fun i _ => integrableOn_triangle (continuous_finsetSum _ fun j _ => cont i j))]
  simp_rw [integral_finsetSum _ (fun j _ => integrableOn_triangle (cont _ j)), integral_const_mul,
    integral_referenceMoment, point_dot]
  push_cast [affineMass]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem integral_triangleArea (t : Face) (hd : triangleDet t ≠ 0) :
    (∫ _ in faceCarrier t, (1 : ℝ)) = (triangleArea t : ℝ) := by
  rw [integral_faceChart t hd]
  have hone : (∫ _ in TetrahedronMoments.triangle 1, (1 : ℝ)) = 1 / 2 := by
    simpa [referenceMonomial, Nat.factorial_succ] using integral_referenceMonomial 0 0 0
  rw [hone]
  push_cast [triangleArea]
  ring

def barycentric (t : Face) (i : Fin 3) (p : Point) : ℝ :=
  (if i = 0 then 1 else 0) + dot (point (barycentricGradient t i)) (p - point (facePoint t 0))

/-- Cartesian components of the piecewise affine Whitney form on the given face. -/
def whitney (t : Face) (e : Edge) (p : Point) : Point :=
  ∑ k,
    let a := (localBoundary k).1
    let b := (localBoundary k).2
    (edgeSign e (t a) (t b) : ℝ) •
      (barycentric t a p • point (barycentricGradient t b) -
        barycentric t b p • point (barycentricGradient t a))

private theorem barycentric_point (t : Face) (i : Fin 3) (p : PointQ) :
    barycentric t i (point p) = (barycentricQ t i p : ℝ) := by
  by_cases hi : i = 0 <;> simp [barycentric, barycentricQ, point, dot, hi]

theorem point_whitneyQ (t : Face) (e : Edge) (p : PointQ) :
    whitney t e (point p) = point (whitneyQ t e p) := by
  unfold whitney whitneyQ
  simp_rw [barycentric_point]
  ext <;> simp [point, Prod.fst_sum, Prod.snd_sum]

private theorem barycentric_affine (t : Face) (i : Fin 3) (a b : Point) (s : ℝ) :
    barycentric t i (a + s • (b - a)) =
      barycentric t i a + s * (barycentric t i b - barycentric t i a) := by
  simp [barycentric, dot]
  ring

theorem whitney_affine (t : Face) (e : Edge) (a b : Point) (s : ℝ) :
    whitney t e (a + s • (b - a)) = whitney t e a + s • (whitney t e b - whitney t e a) := by
  ext <;> simp [whitney, barycentric_affine, Fin.sum_univ_three] <;> ring

private theorem point_sub (a b : PointQ) : point (a - b) = point a - point b := by
  ext <;> simp [point]

theorem whitney_cartesian (t : Face) (e : Edge) (p : Point) :
    whitney t e p = point (whitneyQ t e (0, 0)) +
      p.1 • point (whitneyQ t e (1, 0) - whitneyQ t e (0, 0)) +
      p.2 • point (whitneyQ t e (0, 1) - whitneyQ t e (0, 0)) := by
  simp only [point_sub, ← point_whitneyQ]
  ext <;> simp [point, whitney, barycentric, dot, Fin.sum_univ_three] <;> ring

private theorem barycentric_interpolation (t : Face) (i : Fin 3) (p : Point) :
    barycentric t i (faceChart t p) =
      ∑ j, referenceBarycentric p j * barycentric t i (point (facePoint t j)) := by
  by_cases hi : i = 0 <;>
    simp [barycentric, hi, faceChart, faceChartLinear_apply, referenceBarycentric, Fin.sum_univ_three,
      dot, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- The actual Cartesian formulas pull back to the reference barycentric coordinates. -/
theorem barycentric_chart (t : Face) (ht : t = coarseFace ∨ t = firstChild ∨ t = secondChild)
    (i : Fin 3) (p : Point) : barycentric t i (faceChart t p) = referenceBarycentric p i := by
  have h : vertexCoordinates t := by
    rcases ht with rfl | rfl | rfl
    · exact vertex_coordinates.1
    · exact vertex_coordinates.2.1
    · exact vertex_coordinates.2.2
  unfold vertexCoordinates at h
  rw [barycentric_interpolation]
  simp [barycentric_point, h, apply_ite]

theorem whitney_interpolation (t : Face) (e : Edge) (p : Point) :
    whitney t e (faceChart t p) =
      affineInterpolation (fun i => whitneyQ t e (facePoint t i)) p := by
  ext <;>
    simp [affineInterpolation, ← point_whitneyQ, whitney, barycentric_interpolation, Fin.sum_univ_three] <;>
    ring

/-- The assembled local entry equals the Lebesgue integral of the physical Whitney fields. -/
theorem integral_faceElectricMass (t : Face) (hd : triangleDet t ≠ 0) (e e' : Edge) :
    (∫ x in faceCarrier t, dot (whitney t e x) (whitney t e' x)) = (faceElectricMass t e e' : ℝ) :=
  integral_affineMass t hd _ _ _ _ (whitney_interpolation t e) (whitney_interpolation t e')

def rotation (p : Point) : Point := ((centroid.2 : ℝ) - p.2, p.1 - (centroid.1 : ℝ))

theorem rotation_formula (p : Point) : rotation p = (1 / 3 - p.2, p.1 - 1 / 3) := by
  have h : centroid = (1 / 3, 1 / 3) := by decide +kernel
  simp [rotation, h]

theorem point_rotationQ (p : PointQ) : rotation (point p) = point (rotationQ p) := by
  ext <;> simp [rotation, rotationQ, point]

theorem rotation_interpolation (t : Face) (p : Point) :
    rotation (faceChart t p) = affineInterpolation (fun i => rotationQ (facePoint t i)) p := by
  simp only [affineInterpolation, ← point_rotationQ]
  ext <;> simp [rotation, faceChart, faceChartLinear_apply, referenceBarycentric, Fin.sum_univ_three,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> ring

theorem rotation_affine (a b : Point) (s : ℝ) :
    rotation (a + s • (b - a)) = rotation a + s • (rotation b - rotation a) := by
  ext <;> simp [rotation] <;> ring

/-- Integrating a field in translated coordinates leaves its local integral unchanged. -/
theorem integral_component_translate (i : Fin 3) (t : Face) (ht : triangleDet t ≠ 0) (f : Point → ℝ) :
    (∫ x in componentPoint i '' faceCarrier t, f (x - componentOffset i)) = ∫ x in faceCarrier t, f x := by
  rw [integral_faceChart t ht, faceCarrier, Set.image_image]
  simp only [componentPoint]
  rw [integral_faceChart_translate t ht]
  simp only [add_sub_cancel_right]

private theorem integral_component_constant (i : Fin 3) (t : Face) (ht : triangleDet t ≠ 0) (c : ℚ) :
    (∫ _ in componentPoint i '' faceCarrier t, (c : ℝ)) = ((c * triangleArea t : ℚ) : ℝ) := by
  rw [integral_component_translate i t ht (fun _ => (c : ℝ))]
  calc
    _ = (c : ℝ) * (∫ _ in faceCarrier t, (1 : ℝ)) := by rw [← integral_const_mul]; simp
    _ = _ := by rw [integral_triangleArea t ht, Rat.cast_mul]

theorem integral_componentElectricMass (i : Fin 3) (t : Face) (ht : triangleDet t ≠ 0) (e e' : Edge) :
    (∫ x in componentPoint i '' faceCarrier t,
      dot (whitney t e (x - componentOffset i)) (whitney t e' (x - componentOffset i))) =
      (faceElectricMass t e e' : ℝ) := by
  rw [integral_component_translate i t ht (fun y => dot (whitney t e y) (whitney t e' y)),
    integral_faceElectricMass t ht]

theorem electricMass_eq_integrals {e f : ℕ} (mesh : Mesh e f)
    (ht : ∀ k, triangleDet (mesh.face k) ≠ 0) (i : Fin 3) (a b : Fin e) :
    (electricMass mesh a b : ℝ) = ∑ k, ∫ x in componentPoint i '' faceCarrier (mesh.face k),
      dot (whitney (mesh.face k) (mesh.edge a) (x - componentOffset i))
        (whitney (mesh.face k) (mesh.edge b) (x - componentOffset i)) := by
  simp [electricMass, integral_componentElectricMass i _ (ht _)]

private theorem cast_density (a : ℚ) : ((1 / a : ℚ) : ℝ) = (1 : ℝ) / (a : ℝ) := by simp

theorem integral_componentMagneticMass {e f : ℕ} (mesh : Mesh e f) (k : Fin f) (i : Fin 3)
    (ht : triangleDet (mesh.face k) ≠ 0) :
    (∫ _ in componentPoint i '' faceCarrier (mesh.face k),
      ((1 : ℝ) / (triangleArea (mesh.face k) : ℝ)) ^ 2) = (magneticMass mesh k k : ℝ) := by
  rw [← cast_density, ← Rat.cast_pow, integral_component_constant i _ ht]
  have ha : triangleArea (mesh.face k) ≠ 0 := div_ne_zero (abs_ne_zero.mpr ht) (by norm_num)
  simp only [magneticMass, Matrix.diagonal_apply_eq]
  norm_cast
  field_simp

theorem integral_componentMagneticRead {e f : ℕ} (mesh : Mesh e f) (k : Fin f) (i : Fin 3)
    (ht : triangleDet (mesh.face k) ≠ 0) :
    (∫ _ in componentPoint i '' faceCarrier (mesh.face k),
      (1 : ℝ) / (triangleArea (mesh.face k) : ℝ)) = (magneticRead mesh k : ℝ) := by
  rw [← cast_density, integral_component_constant i _ ht]
  simp [magneticRead, div_eq_mul_inv, mul_comm]

theorem integral_componentMagneticLift {e f : ℕ} (mesh : Mesh e f) (k : Fin f) (i : Fin 3)
    (ht : triangleDet (mesh.face k) ≠ 0) :
    (∫ _ in componentPoint i '' faceCarrier (mesh.face k), (1 : ℝ) / (triangleArea coarseFace : ℝ)) =
      (magneticLift mesh k : ℝ) := by
  rw [← cast_density, integral_component_constant i _ ht]
  simp [magneticLift, div_eq_mul_inv, mul_comm]

def lineIntegral (a b : Point) (f : Point → Point) : ℝ :=
  ∫ s in (0 : ℝ)..1, dot (f (a + s • (b - a))) (b - a)

private theorem integral_affine_unit (a b : ℝ) :
    (∫ s in (0 : ℝ)..1, a + b * s) = a + b / 2 := by
  have hb : Continuous (fun s : ℝ => b * s) := continuous_const.mul continuous_id
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  norm_num
  ring

theorem lineIntegral_affine (a b : Point) (f : Point → Point)
    (hf : ∀ s : ℝ, f (a + s • (b - a)) = f a + s • (f b - f a)) :
    lineIntegral a b f = dot (f (a + (1 / 2 : ℝ) • (b - a))) (b - a) := by
  have h (s : ℝ) : dot (f a + s • (f b - f a)) (b - a) =
      dot (f a) (b - a) + dot (f b - f a) (b - a) * s := by
    simp [dot]
    ring
  simp_rw [lineIntegral, hf, h, integral_affine_unit]
  ring

theorem lineIntegral_affineEdgeIntegral (e : Edge) (fQ : PointQ → PointQ) (f : Point → Point)
    (hQ : ∀ p, f (point p) = point (fQ p))
    (hf : ∀ a b : Point, ∀ s : ℝ, f (a + s • (b - a)) = f a + s • (f b - f a)) :
    lineIntegral (point (vertex e.1)) (point (vertex e.2)) f = (affineEdgeIntegral e fQ : ℝ) := by
  rw [lineIntegral_affine _ _ _ (hf _ _)]
  have hmid : point ((1 / 2 : ℚ) • (vertex e.1 + vertex e.2)) =
      point (vertex e.1) + (1 / 2 : ℝ) • (point (vertex e.2) - point (vertex e.1)) := by
    ext <;> simp [point] <;> ring
  rw [← hmid, hQ, ← point_sub, point_dot]
  rfl

theorem lineIntegral_componentPoint (i : Fin 3) (a b : Point) (f : Point → Point) :
    lineIntegral (componentPoint i a) (componentPoint i b) (fun x => f (x - componentOffset i)) =
      lineIntegral a b f := by
  simp only [lineIntegral, componentPoint]
  apply intervalIntegral.integral_congr
  intro s _
  rw [show b + componentOffset i - (a + componentOffset i) = b - a by abel]
  dsimp only
  rw [show a + componentOffset i + s • (b - a) - componentOffset i = a + s • (b - a) by abel]

theorem lineIntegral_componentElectricLift {e f : ℕ} (mesh : Mesh e f) (k : Fin e) (i : Fin 3) :
    lineIntegral (componentPoint i (point (vertex (mesh.edge k).1)))
      (componentPoint i (point (vertex (mesh.edge k).2))) (fun x => rotation (x - componentOffset i)) =
      (electricLift mesh k : ℝ) := by
  rw [lineIntegral_componentPoint]
  exact lineIntegral_affineEdgeIntegral (mesh.edge k) rotationQ rotation point_rotationQ rotation_affine

theorem lineIntegral_whitney (t : Face) (source target : Edge) :
    lineIntegral (point (vertex target.1)) (point (vertex target.2)) (whitney t source) =
      (affineEdgeIntegral target (whitneyQ t source) : ℝ) :=
  lineIntegral_affineEdgeIntegral target _ _ (point_whitneyQ t source) (whitney_affine t source)

/-- The total boundary circulation is the sum of the oriented face circulations. -/
theorem sum_face_circulations {e f : ℕ} (mesh : Mesh e f) (E : Fin e → ℚ) :
    (∑ k, ∑ j, boundaryEntry (mesh.face k) (mesh.edge j) * E j) = ∑ j, electricRead mesh j * E j := by
  rw [Finset.sum_comm]
  simp only [electricRead, Finset.sum_mul]

theorem bisected_intersection_null : volume (faceCarrier firstChild ∩ faceCarrier secondChild) = 0 := by
  have heq : MeasurableSet {p : Point | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hnull : volume {p : Point | p.1 = p.2} = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply heq]
    have h (x : ℝ) : Prod.mk x ⁻¹' {p : Point | p.1 = p.2} = {x} := by
      ext y
      simp [eq_comm]
    simp only [h, measure_singleton, lintegral_zero]
  exact measure_mono_null (by rw [bisected_intersection]; exact fun _ h => h.1) hnull

end

end Max.RemeshingWhitneyNoDwellGeometry

/-- info: 'Max.RemeshingWhitneyNoDwellGeometry.coarse_assembly' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellGeometry.coarse_assembly

/-- info: 'Max.RemeshingWhitneyNoDwellGeometry.fine_assembly' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellGeometry.fine_assembly

/-- info: 'Max.RemeshingWhitneyNoDwellGeometry.geometric_refine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellGeometry.geometric_refine

/-- info: 'Max.RemeshingWhitneyNoDwellGeometry.bisected_interiors_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellGeometry.bisected_interiors_disjoint

/-- info: 'Max.RemeshingWhitneyNoDwellGeometry.bisected_intersection_null' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellGeometry.bisected_intersection_null

/-- info: 'Max.RemeshingWhitneyNoDwellGeometry.component_carriers_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellGeometry.component_carriers_disjoint

/-- info: 'Max.RemeshingWhitneyNoDwellGeometry.component_faces_cover' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellGeometry.component_faces_cover

/-- info: 'Max.RemeshingWhitneyNoDwellGeometry.barycentric_chart' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellGeometry.barycentric_chart

/-- info: 'Max.RemeshingWhitneyNoDwellGeometry.integral_referenceMoment' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellGeometry.integral_referenceMoment

/-- info: 'Max.RemeshingWhitneyNoDwellGeometry.electricMass_eq_integrals' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellGeometry.electricMass_eq_integrals

/-- info: 'Max.RemeshingWhitneyNoDwellGeometry.integral_componentMagneticMass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellGeometry.integral_componentMagneticMass

/-- info: 'Max.RemeshingWhitneyNoDwellGeometry.integral_componentMagneticRead' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellGeometry.integral_componentMagneticRead

/-- info: 'Max.RemeshingWhitneyNoDwellGeometry.integral_componentMagneticLift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellGeometry.integral_componentMagneticLift

/-- info: 'Max.RemeshingWhitneyNoDwellGeometry.lineIntegral_componentElectricLift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellGeometry.lineIntegral_componentElectricLift

/-- info: 'Max.RemeshingWhitneyNoDwellGeometry.lineIntegral_whitney' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyNoDwellGeometry.lineIntegral_whitney
