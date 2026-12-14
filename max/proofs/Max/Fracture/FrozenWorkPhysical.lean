import Max.Fracture.FrozenWorkReceipt
import Max.Remeshing.AffineTetrahedralOverlap

/-! Cartesian Whitney cross Grams for three axial splits of the same bipyramid.
Every pair uses the same twelve integration cells (three ring sectors and four
axial intervals). The relative edges point from the five boundary vertices
to the inserted axial vertex. -/

namespace Max.FrozenWorkPhysical

open Matrix MeasureTheory TetrahedronMoments AffineTetrahedralOverlap FrozenWorkReceipt

set_option autoImplicit false

abbrev Edge := Fin 5
abbrev Sector := Fin 3
abbrev Slab := Fin 4
abbrev Corner := Fin 4
abbrev Split := Fin 3
abbrev NativeCell := Sector × Bool
abbrev OverlayCell := Sector × Slab

def splitA : Split := 0
def splitB : Split := 1
def splitD : Split := 2

-- Heights are Cartesian z-coordinates multiplied by three.
def splitHeight : Split → ℤ := ![-1, 0, 1]
def lower : Slab → ℤ := ![-3, -1, 0, 1]
def upper : Slab → ℤ := ![-1, 0, 1, 3]

def ringX : Sector → ℤ := ![1, 0, -1]
def ringY : Sector → ℤ := ![0, 1, -1]
def nextRing : Sector → Sector := ![1, 2, 0]

def vertices (s : Sector) (lo hi : ℤ) : Vertices :=
  ![![0, 0, (lo : ℚ) / 3], ![0, 0, (hi : ℚ) / 3],
    ![ringX s, ringY s, 0], ![ringX (nextRing s), ringY (nextRing s), 0]]

def lowerChild (s : Split) (l : Slab) : Bool := decide (lower l < splitHeight s)
def childLo (s : Split) (l : Slab) : ℤ := if lowerChild s l then -3 else splitHeight s
def childHi (s : Split) (l : Slab) : ℤ := if lowerChild s l then splitHeight s else 3

/-- Local outer vertex of an inward edge present on a native tetrahedron. -/
def incident (c : NativeCell) (e : Edge) : Option Corner :=
  if e.val = (if c.2 then 0 else 1) then some (if c.2 then 0 else 1)
  else if e.val = 2 + c.1.val then some 2
  else if e.val = 2 + (nextRing c.1).val then some 3
  else none

def cornerOf (s : Split) (r : Sector) (l : Slab) (e : Edge) : Option Corner :=
  incident (r, lowerChild s l) e

def inserted (s : Split) (l : Slab) : Corner := if lowerChild s l then 1 else 0

/-- Child barycentric coordinate gradients multiplied by its scaled axial width.
The 2×2 Cartesian determinant of each ordered ring pair is one. -/
def gradientNum (r : Sector) (lo hi : ℤ) (v : Corner) (k : Fin 3) : ℤ :=
  let c := nextRing r
  let eta : Fin 3 → ℤ := ![ringY c, -ringX c, 0]
  let theta : Fin 3 → ℤ := ![-ringY r, ringX r, 0]
  let t := -(eta k + theta k)
  ![hi * t - (if k = 2 then 3 else 0), -lo * t + (if k = 2 then 3 else 0),
    (hi - lo) * eta k, (hi - lo) * theta k] v

/-- Child barycentric coordinate numerators at the four vertices of the overlay cell. -/
def weightNum (lo hi : ℤ) (l : Slab) (v atVertex : Corner) : ℤ :=
  if atVertex.val < 2 then
    let z := if atVertex = 0 then lower l else upper l
    ![hi - z, z - lo, 0, 0] v
  else if atVertex = v then hi - lo else 0

/-- All child widths divide twelve. Multiplying a Whitney value by 144 clears
both barycentric denominators, independently of the split and overlay cell. -/
def whitneyNum (s : Split) (r : Sector) (l : Slab) (e : Edge) (v : Corner) (k : Fin 3) : ℤ :=
  let lo := childLo s l
  let hi := childHi s l
  let q := inserted s l
  match cornerOf s r l e with
  | none => 0
  | some i => (144 / ((hi - lo) * (hi - lo))) *
      (weightNum lo hi l i v * gradientNum r lo hi q k -
       weightNum lo hi l q v * gradientNum r lo hi i k)

private def integerMass (u v : Corner → Fin 3 → ℤ) : ℤ :=
  ∑ k, ((∑ x, u x k * v x k) + (∑ x, u x k) * ∑ x, v x k)

/-- Rational degree-two Cartesian moment, assembled on the common refinement.
The denominator is 3 (scaled z), 120 (reference moment), and 144² (fields). -/
def gram (t s : Split) (i j : Edge) : ℚ :=
  ((∑ r : Sector, ∑ l : Slab, (upper l - lower l) *
    integerMass (whitneyNum t r l i) (whitneyNum s r l j) : ℤ) : ℚ) / (3 * 120 * 144 ^ 2)

/-- The signed pairing of coefficient expansions in the five inward edges. -/
def pairing (t s : Split) : Pairing Edge Edge :=
  LinearMap.mk₂ ℚ (fun d a => d ⬝ᵥ ((gram t s : Matrix Edge Edge ℚ) *ᵥ a))
    (fun _ _ _ => add_dotProduct _ _ _) (fun _ _ _ => smul_dotProduct _ _ _)
    (fun _ _ _ => by rw [Matrix.mulVec_add, dotProduct_add])
    (fun _ _ _ => by rw [Matrix.mulVec_smul, dotProduct_smul])

theorem basis_pairing (t s : Split) (i j : Edge) :
    gram t s i j = pairing t s (Pi.single i 1) (Pi.single j 1) := by
  change _ = Pi.single i 1 ⬝ᵥ ((gram t s : Matrix Edge Edge ℚ) *ᵥ Pi.single j 1)
  simp [single_dotProduct]

/-- The integer gradients are precisely the Cartesian gradients of the child
barycentric basis: their affine functions take the Kronecker values at every
native child vertex. The overlay numerators evaluate those same functions. -/
theorem barycentric_coordinates_verified :
    ∀ (s : Split) (r : Sector) (l : Slab) (i v : Corner),
      let lo := childLo s l
      let hi := childHi s l
      let cell := vertices r lo hi
      let patch := vertices r (lower l) (upper l)
      let f := fun x : VecQ => (if i = 0 then (hi - lo : ℤ) else 0 : ℤ) +
        ∑ k, (gradientNum r lo hi i k : ℚ) * (x k - cell 0 k)
      f (cell v) = (if i = v then (hi - lo : ℤ) else 0 : ℤ) ∧
      f (patch v) = (weightNum lo hi l i v : ℚ) := by
  decide +kernel

theorem cell_widths_verified : ∀ (s : Split) (l : Slab),
    let w := childHi s l - childLo s l
    0 < w ∧ 144 / (w*w) * (w*w) = 144 ∧
    childLo s l ≤ lower l ∧ upper l ≤ childHi s l := by decide +kernel

/-- At every overlay vertex the stored Cartesian value is the oriented
Whitney field λᵢ∇λq − λq∇λᵢ, extended by zero off its support. -/
theorem whitney_vertex_values :
    ∀ (s : Split) (r : Sector) (l : Slab) (e : Edge) (v : Corner) (k : Fin 3),
      let lo := childLo s l
      let hi := childHi s l
      let w : ℚ := (hi - lo : ℤ)
      let weight := fun a => (weightNum lo hi l a v : ℚ) / w
      let grad := fun a => (gradientNum r lo hi a k : ℚ) / w
      let q := inserted s l
      (whitneyNum s r l e v k : ℚ) / 144 = match cornerOf s r l e with
        | none => 0
        | some i => weight i * grad q - weight q * grad i := by
  decide +kernel

theorem jacobians_verified : ∀ (r : Sector) (l : Slab),
    signedDetQ (vertices r (lower l) (upper l)) = ((upper l - lower l : ℤ) : ℚ) / 3 ∧
    0 < upper l - lower l := by decide +kernel

def patch (r : Sector) (l : Slab) : Tet where
  vertex := vertices r (lower l) (upper l)
  nondegenerate := by
    rw [(jacobians_verified r l).1]
    positivity [(jacobians_verified r l).2]

private def nativeVertices (s : Split) (c : NativeCell) : Vertices :=
  if c.2 then vertices c.1 (-3) (splitHeight s) else vertices c.1 (splitHeight s) 3

def mesh (s : Split) (c : NativeCell) : Tet where
  vertex := nativeVertices s c
  nondegenerate := (by decide +kernel : ∀ t k, signedDetQ (nativeVertices t k) ≠ 0) s c

def overlay (k : OverlayCell) : Tet := patch k.1 k.2
def owner (s : Split) (k : OverlayCell) : NativeCell := (k.1, lowerChild s k.2)

private theorem overlay_inside : ∀ (s : Split) (k : OverlayCell) (i j : Corner),
    0 ≤ (facet (mesh s (owner s k)) i).atQ ((overlay k).vertex j) := by decide +kernel

private theorem overlay_separated : ∀ k l : OverlayCell, k ≠ l →
    FacetSeparates (overlay k) (overlay l) ∨ FacetSeparates (overlay l) (overlay k) := by
  unfold FacetSeparates
  decide +kernel

private theorem overlay_volumes : ∀ (s : Split) (i : NativeCell),
    ∑ k ∈ Finset.univ.filter (fun k => owner s k = i), volumeQ (overlay k) =
    volumeQ (mesh s i) := by decide +kernel

/-- The integration cells form an actual common refinement of any two splits:
every native overlap is exhausted up to a Lebesgue null set. -/
theorem common_refinement (t s : Split) (i j : NativeCell) :
    (carrier (mesh t i) ∩ carrier (mesh s j) : Set Point) =ᵐ[volume]
      ⋃ k ∈ Finset.univ.filter (fun k => owner t k = i ∧ owner s k = j), carrier (overlay k) :=
  (Certificate.ofFacetChecks (overlay_inside t) (overlay_inside s) overlay_separated
    (overlay_volumes t) (overlay_volumes s)).physicalOverlap i j

noncomputable section

private theorem reference_product (i j : Corner) :
    (∫ p in reference, barycentric p i * barycentric p j) =
      (if i = j then 2 else 1) / 120 := by
  let e (k : Corner) : ℕ := (if i = k then 1 else 0) + (if j = k then 1 else 0)
  have mono (p : Point) : barycentric p i * barycentric p j =
      monomial (e 0) (e 1) (e 2) (e 3) p := by
    fin_cases i <;> fin_cases j <;> simp [e, barycentric, monomial, pow_two, mul_comm]
  simp_rw [mono, integral_monomial]
  fin_cases i <;> fin_cases j <;> norm_num [e, Nat.factorial_succ, Fin.ext_iff]

private def scalarField (u : Corner → ℤ) (p : Point) : ℝ :=
  ∑ i, barycentric p i * (u i : ℝ)

private theorem scalarField_continuous (u : Corner → ℤ) : Continuous (scalarField u) :=
  continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_barycentric).mul continuous_const

private theorem scalarField_product (u v : Corner → ℤ) :
    (∫ p in reference, scalarField u p * scalarField v p) =
      ((∑ i, u i * v i) + (∑ i, u i) * ∑ j, v j : ℤ) / (120 : ℝ) := by
  have expand (p : Point) : scalarField u p * scalarField v p =
      ∑ i, ∑ j, ((u i : ℝ) * v j) * (barycentric p i * barycentric p j) := by
    unfold scalarField
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hc (i j : Corner) : Continuous (fun p => ((u i : ℝ) * v j) *
      (barycentric p i * barycentric p j)) :=
    continuous_const.mul (((continuous_apply i).comp continuous_barycentric).mul
      ((continuous_apply j).comp continuous_barycentric))
  simp_rw [expand]
  rw [integral_finsetSum _ (fun i _ => integrableOn_reference
    (continuous_finsetSum _ fun j _ => hc i j))]
  simp_rw [integral_finsetSum _ (fun j _ => integrableOn_reference (hc _ j)),
    integral_const_mul, reference_product]
  simp only [Fin.sum_univ_four]
  push_cast
  norm_num [Fin.ext_iff]
  ring

/-- Cartesian dot product of the two affine fields after undoing their integer scales. -/
private def fieldProduct (u v : Corner → Fin 3 → ℤ) (p : Point) : ℝ :=
  (∑ k, scalarField (fun i => u i k) p * scalarField (fun j => v j k) p) / 144 ^ 2

private theorem reference_fieldProduct (u v : Corner → Fin 3 → ℤ) :
    (∫ p in reference, fieldProduct u v p) = integerMass u v / (120 * 144 ^ 2 : ℝ) := by
  unfold fieldProduct
  have integ (k : Fin 3) : IntegrableOn (fun p => scalarField (fun i => u i k) p *
      scalarField (fun j => v j k) p) reference :=
    integrableOn_reference ((scalarField_continuous _).mul (scalarField_continuous _))
  rw [integral_div, integral_finsetSum _ (fun k _ => integ k)]
  simp_rw [scalarField_product]
  rw [← Finset.sum_div]
  unfold integerMass
  push_cast
  ring

private def origin (t : Tet) : Point := (t.vertex 0 0, t.vertex 0 1, t.vertex 0 2)

private theorem jacobian (t : Tet) : |(chart t).toContinuousLinearMap.det| =
    (|signedDetQ t.vertex| : ℝ) := by
  have h := integral_affine_image (chart t) (origin t) (fun _ => (1 : ℝ))
  have one : (∫ _ in reference, (1 : ℝ)) = 1 / 6 := by
    simpa [monomial, Nat.factorial_succ] using integral_monomial 0 0 0 0
  change (∫ _ in carrier t, (1 : ℝ)) = _ at h
  rw [one] at h
  have hvol : (∫ _ in carrier t, (1 : ℝ)) = volume.real (carrier t) := by simp
  rw [hvol, realVolume, volumeQ] at h
  push_cast at h
  linarith

/-- Cartesian plane for the native barycentric coordinate. Each normal is
the Cartesian gradient, with the offset fixed at the first native vertex. -/
def nativeCoordinate (s : Split) (c : NativeCell) (i : Corner) : Plane :=
  let lo := if c.2 then -3 else splitHeight s
  let hi := if c.2 then splitHeight s else 3
  let grad := fun k => (gradientNum c.1 lo hi i k : ℚ) / (hi - lo : ℤ)
  ⟨(if i = 0 then 1 else 0) - ∑ k, grad k * nativeVertices s c 0 k, grad⟩

theorem coordinates_normalized : ∀ (s : Split) (c : NativeCell),
    Normalized (mesh s c) (nativeCoordinate s c) := by
  unfold Normalized
  decide +kernel

/-- As an affine function on a native cell, each Cartesian component of
the Whitney field is λᵢ∂ₖλq − λq∂ₖλᵢ. -/
def edgePlane (s : Split) (c : NativeCell) (e : Edge) (k : Fin 3) : Plane :=
  let q := nativeCoordinate s c (if c.2 then 1 else 0)
  match incident c e with
  | none => ⟨0, fun _ => 0⟩
  | some i =>
    let u := nativeCoordinate s c i
    ⟨u.offset * q.normal k - q.offset * u.normal k,
      fun j => u.normal j * q.normal k - q.normal j * u.normal k⟩

theorem edgePlane_whitney (s : Split) (c : NativeCell) (e : Edge) (k : Fin 3) (p : Point) :
    (edgePlane s c e k).atPoint p =
      match incident c e with
      | none => 0
      | some i =>
        let q := nativeCoordinate s c (if c.2 then 1 else 0)
        let u := nativeCoordinate s c i
        u.atPoint p * q.normal k - q.atPoint p * u.normal k := by
  cases h : incident c e with
  | none => simp [edgePlane, h, Plane.atPoint]
  | some i => simp [edgePlane, h, Plane.atPoint, Fin.sum_univ_three]; ring

private theorem edgePlane_vertices : ∀ (s : Split) (r : Sector) (l : Slab) (e : Edge)
    (k : Fin 3) (v : Corner),
    (edgePlane s (owner s (r,l)) e k).atQ ((patch r l).vertex v) =
      (whitneyNum s r l e v k : ℚ) / 144 := by decide +kernel

private theorem plane_interpolate (g : Plane) (t : Tet) (p : Point) :
    g.atPoint (physicalPoint t p) = ∑ v, barycentric p v * (g.atQ (t.vertex v) : ℝ) := by
  have evaluate (v : VecQ) : g.atQ v = g.offset + ∑ k, g.normal k * v k := rfl
  simp [Plane.atPoint, coord_physicalPoint, evaluate, Fin.sum_univ_three,
    Fin.sum_univ_four, barycentric, Matrix.cons_val]
  ring

private theorem native_interpolate (s : Split) (r : Sector) (l : Slab) (e : Edge)
    (k : Fin 3) (p : Point) :
    (edgePlane s (owner s (r,l)) e k).atPoint (physicalPoint (patch r l) p) =
      scalarField (fun i => whitneyNum s r l e i k) p / 144 := by
  rw [plane_interpolate]
  simp_rw [edgePlane_vertices]
  push_cast
  simp only [scalarField, Finset.sum_div, mul_div_assoc]

/-- Physical L² pairing of two inward basis functions, integrated against
Lebesgue volume on the twelve Cartesian common-refinement tetrahedra. -/
def basisIntegral (t s : Split) (i j : Edge) : ℝ :=
  ∑ r : Sector, ∑ l : Slab,
    ∫ p in carrier (patch r l), fieldProduct (whitneyNum t r l i) (whitneyNum s r l j)
      ((chart (patch r l)).symm (p - origin (patch r l)))

theorem gram_eq_basisIntegral (t s : Split) (i j : Edge) :
    (gram t s i j : ℝ) = basisIntegral t s i j := by
  unfold basisIntegral gram
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro l _
  let P := patch r l
  change _ = ∫ p in (fun x => chart P x + origin P) '' reference,
    fieldProduct _ _ ((chart P).symm (p - origin P))
  rw [integral_affine_image]
  simp only [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply, reference_fieldProduct,
    jacobian]
  have det : signedDetQ P.vertex = ((upper l - lower l : ℤ) : ℚ) / 3 :=
    (jacobians_verified r l).1
  have sign := (jacobians_verified r l).2
  have pos : 0 ≤ (signedDetQ P.vertex : ℝ) := by
    exact_mod_cast (show 0 ≤ signedDetQ P.vertex by rw [det]; positivity)
  rw [abs_of_nonneg pos, det]
  push_cast
  ring

/-- The integrated affine interpolants equal the original native Whitney
functions throughout each physical tetrahedron. The two parent cells are
selected independently, with their overlap certified by `common_refinement`. -/
theorem basisIntegral_eq_native (t s : Split) (i j : Edge) :
    basisIntegral t s i j =
      ∑ r : Sector, ∑ l : Slab, ∫ p in carrier (patch r l), ∑ k : Fin 3,
        (edgePlane t (owner t (r,l)) i k).atPoint p * (edgePlane s (owner s (r,l)) j k).atPoint p := by
  unfold basisIntegral
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  funext p
  let P := patch r l
  let x := (chart P).symm (p - origin P)
  have hx : physicalPoint P x = p := by
    change chart P ((chart P).symm (p - origin P)) + origin P = p
    simp
  change fieldProduct _ _ x = _
  conv_rhs => rw [← hx]
  dsimp only [P]
  simp_rw [native_interpolate]
  simp only [fieldProduct, Finset.sum_div, div_mul_div_comm, pow_two]

/-- The pairing of arbitrary signed expansions in the two five-edge bases,
with the underlying integrals in physical Cartesian coordinates. -/
theorem pairing_eq_integrals (t s : Split) (d a : Edge → ℚ) :
    (pairing t s d a : ℝ) = ∑ i, ∑ j, (d i : ℝ) * a j * basisIntegral t s i j := by
  change ((d ⬝ᵥ ((gram t s : Matrix Edge Edge ℚ) *ᵥ a) : ℚ) : ℝ) = _
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Rat.cast_sum, Rat.cast_mul,
    gram_eq_basisIntegral]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end

end Max.FrozenWorkPhysical

/-- info: 'Max.FrozenWorkPhysical.common_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenWorkPhysical.common_refinement

/-- info: 'Max.FrozenWorkPhysical.gram_eq_basisIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenWorkPhysical.gram_eq_basisIntegral

/-- info: 'Max.FrozenWorkPhysical.basisIntegral_eq_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenWorkPhysical.basisIntegral_eq_native
