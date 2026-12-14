import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! Exact assembly on the four cones from the centre of a regular tetrahedron.
Each edge coordinate is shared by all cells that contain its oriented edge. -/

namespace Max.SymmetricTetrahedralAssembly

open Matrix MvPolynomial
open scoped BigOperators

set_option autoImplicit false

noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.vecHead Matrix.vecTail

@[local simp] private theorem fin3_two (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl
@[local simp] private theorem fin4_two (h : 2 < 4) : (⟨2, h⟩ : Fin 4) = 2 := rfl
@[local simp] private theorem fin4_three (h : 3 < 4) : (⟨3, h⟩ : Fin 4) = 3 := rfl

abbrev Point := Fin 3 → ℝ
abbrev Edges := Fin 4 → ℝ
abbrev CellPolynomial := MvPolynomial (Fin 4) ℝ

def vertex (i : Fin 4) : Point := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]] i

/-- Cell `i` omits outer vertex `i`. The three corners of each cone are
ordered by the coordinate sign change taking the first cone to it. -/
def corner (i : Fin 4) (j : Fin 3) : Fin 4 :=
  ![![1, 2, 3], ![0, 3, 2], ![3, 0, 1], ![2, 1, 0]] i j

theorem corner_inventory (i j : Fin 4) : (∃ k, corner i k = j) ↔ j ≠ i := by
  fin_cases i <;> fin_cases j <;> decide

def dot (p q : Point) : ℝ := p 0 * q 0 + p 1 * q 1 + p 2 * q 2

def outerWeight (i : Fin 4) (p : Point) : ℝ := (1 + dot p (vertex i)) / 4

def centreWeight (i : Fin 4) (p : Point) : ℝ := 1 + dot p (vertex i)

def edgeGradient (i j : Fin 4) : Point := fun k => (vertex j k - vertex i k) / 4

def edgeWeight (i j : Fin 4) (p : Point) : ℝ := dot p (edgeGradient i j)

theorem edgeWeight_eq_difference (i j : Fin 4) (p : Point) :
    edgeWeight i j p = outerWeight j p - outerWeight i p := by
  simp only [edgeWeight, outerWeight, edgeGradient, dot]
  ring

def outerTetrahedron : Set Point := {p | ∀ j, 0 ≤ outerWeight j p}

def cell (i : Fin 4) : Set Point := {p | 0 ≤ outerWeight i p ∧ ∀ j, outerWeight i p ≤ outerWeight j p}

theorem outerWeight_sum (p : Point) : ∑ j, outerWeight j p = 1 := by
  simp [Fin.sum_univ_four, outerWeight, dot, vertex]
  ring

theorem outerWeight_reconstruct (p : Point) (k : Fin 3) :
    (∑ j, outerWeight j p * vertex j k) = p k := by
  fin_cases k <;> simp [Fin.sum_univ_four, outerWeight, dot, vertex] <;> ring

theorem cell_cover (p : Point) : (∃ i, p ∈ cell i) ↔ p ∈ outerTetrahedron := by
  constructor
  · rintro ⟨i, nonneg, least⟩ j
    exact nonneg.trans (least j)
  · intro hp
    obtain ⟨i, _, least⟩ := Finset.exists_min_image Finset.univ (fun j => outerWeight j p)
      Finset.univ_nonempty
    exact ⟨i, hp i, fun j => least j (Finset.mem_univ _)⟩

theorem cell_overlap (i j : Fin 4) {p : Point} (hi : p ∈ cell i) (hj : p ∈ cell j) :
    outerWeight i p = outerWeight j p := le_antisymm (hi.2 j) (hj.2 i)

def referencePoint (i : Fin 4) (t : Fin 4 → ℝ) : Point := fun k =>
  t 1 * vertex (corner i 0) k + t 2 * vertex (corner i 1) k + t 3 * vertex (corner i 2) k

theorem reference_det (i : Fin 4) :
    Matrix.det (fun k j => vertex (corner i j) k : Matrix (Fin 3) (Fin 3) ℝ) = -4 := by
  fin_cases i <;> norm_num [Matrix.det_fin_three, corner, vertex]

theorem reference_weights (i : Fin 4) (t : Fin 4 → ℝ)
    (ht : t 0 + t 1 + t 2 + t 3 = 1) :
    centreWeight i (referencePoint i t) = t 0 ∧
      edgeWeight i (corner i 0) (referencePoint i t) = t 1 ∧
      edgeWeight i (corner i 1) (referencePoint i t) = t 2 ∧
      edgeWeight i (corner i 2) (referencePoint i t) = t 3 := by
  fin_cases i <;> norm_num [centreWeight, edgeWeight, edgeGradient, referencePoint, corner, dot, vertex] <;>
    exact ⟨by linarith only [ht], by ring, by ring, by ring⟩

def cellVector (i : Fin 4) (e : Edges) : Point := fun k =>
  ∑ j, e j * edgeGradient i j k

/-- Whitney reconstruction for the edges oriented from the centre to an outer vertex. -/
def physicalField (i : Fin 4) (e : Edges) (p : Point) : Point := fun k =>
  centreWeight i p * cellVector i e k - dot p (cellVector i e) * vertex i k

theorem physicalField_whitney (i : Fin 4) (e : Edges) (p : Point) (k : Fin 3) :
    physicalField i e p k = ∑ j, e j *
      (centreWeight i p * edgeGradient i j k - edgeWeight i j p * vertex i k) := by
  simp only [physicalField, cellVector, edgeWeight, dot, Fin.sum_univ_four]
  ring

private theorem dot_edgeGradient (i j : Fin 4) (p : Point) :
    dot p (edgeGradient i j) = (dot p (vertex j) - dot p (vertex i)) / 4 := by
  simp only [dot, edgeGradient]
  ring

private theorem dot_cellVector (i : Fin 4) (e : Edges) (p : Point) :
    dot p (cellVector i e) = ∑ j, e j * dot p (edgeGradient i j) := by
  simp only [dot, cellVector, Fin.sum_univ_four]
  ring

private theorem dot_physicalField (i : Fin 4) (e : Edges) (p q : Point) :
    dot q (physicalField i e p) =
      centreWeight i p * dot q (cellVector i e) - dot p (cellVector i e) * dot q (vertex i) := by
  simp only [dot, physicalField]
  ring

/-- A tangent to the common face has the same field pairing in either cone. -/
theorem common_face_trace (i j : Fin 4) (e : Edges) (p q : Point)
    (hi : p ∈ cell i) (hj : p ∈ cell j) (tangent : dot q (vertex i) = dot q (vertex j)) :
    dot q (physicalField i e p) = dot q (physicalField j e p) := by
  have weights := cell_overlap i j hi hj
  unfold outerWeight at weights
  have face : dot p (vertex i) = dot p (vertex j) := by linarith only [weights]
  simp only [dot_physicalField, centreWeight, dot_cellVector, dot_edgeGradient, face, tangent]

/-- The outer face has zero tangential field with the boundary edge coordinates fixed to zero. -/
theorem outer_face_trace (i : Fin 4) (e : Edges) (p q : Point)
    (face : outerWeight i p = 0) (tangent : dot q (vertex i) = 0) :
    dot q (physicalField i e p) = 0 := by
  have centre : centreWeight i p = 0 := by
    unfold outerWeight at face
    unfold centreWeight
    linarith only [face]
  simp [dot_physicalField, centre, tangent]

theorem vertex_dot (i j : Fin 4) : dot (vertex i) (vertex j) = if i = j then 3 else -1 := by
  fin_cases i <;> fin_cases j <;> norm_num [dot, vertex, Fin.ext_iff]

/-- The affine reconstruction has its shared coefficient as the component along
the parameter direction from the centre to vertex `j`. -/
theorem radial_edge_tangent (i j : Fin 4) (present : j ≠ i) (e : Edges) (t : ℝ) :
    dot (vertex j) (physicalField i e (fun k => t * vertex j k)) = e j := by
  have direction (p : Point) : dot (fun k => t * vertex j k) p = t * dot (vertex j) p := by
    simp only [dot]
    ring
  have edge_value (k : Fin 4) : dot (vertex j) (edgeGradient i k) = if j = k then 1 else 0 := by
    rw [dot_edgeGradient, vertex_dot, vertex_dot, if_neg present]
    split <;> norm_num
  have component : dot (vertex j) (cellVector i e) = e j := by
    rw [dot_cellVector]
    simp [edge_value, mul_ite]
  rw [dot_physicalField, centreWeight, direction, vertex_dot, if_neg present, component,
    direction, component]
  ring

theorem radial_edge_circulation (i j : Fin 4) (present : j ≠ i) (e : Edges) :
    (∫ t in (0 : ℝ)..1, dot (vertex j) (physicalField i e (fun k => t * vertex j k))) = e j := by
  simp [radial_edge_tangent i j present]

/-- Derivative of the affine Whitney field, in coordinate direction `a`. -/
def fieldDerivative (i : Fin 4) (e : Edges) (a k : Fin 3) : ℝ :=
  vertex i a * cellVector i e k - cellVector i e a * vertex i k

theorem physicalField_derivative (i : Fin 4) (e : Edges) (p : Point) (a k : Fin 3) :
    HasDerivAt (fun t : ℝ => physicalField i e (fun j => p j + t * (if j = a then 1 else 0)) k)
      (fieldDerivative i e a k) 0 := by
  have affine (t : ℝ) :
      physicalField i e (fun j => p j + t * (if j = a then 1 else 0)) k =
        physicalField i e p k + t * fieldDerivative i e a k := by
    fin_cases a <;> norm_num [physicalField, centreWeight, dot, fieldDerivative, Fin.ext_iff] <;> ring
  simp_rw [affine]
  simpa only [one_mul, zero_add, id_eq] using
    HasDerivAt.fun_add (hasDerivAt_const (0 : ℝ) (physicalField i e p k))
      (HasDerivAt.mul_const (hasDerivAt_id (0 : ℝ)) (fieldDerivative i e a k))

def cross (p q : Point) : Point :=
  ![p 1 * q 2 - p 2 * q 1, p 2 * q 0 - p 0 * q 2, p 0 * q 1 - p 1 * q 0]

def physicalCurl (i : Fin 4) (e : Edges) : Point :=
  ![fieldDerivative i e 1 2 - fieldDerivative i e 2 1,
    fieldDerivative i e 2 0 - fieldDerivative i e 0 2,
    fieldDerivative i e 0 1 - fieldDerivative i e 1 0]

theorem physicalCurl_cross (i : Fin 4) (e : Edges) (k : Fin 3) :
    physicalCurl i e k = 2 * cross (vertex i) (cellVector i e) k := by
  fin_cases k <;> simp [physicalCurl, fieldDerivative, cross] <;> ring

/-- The oriented circulation of the single interior nodal basis function. -/
def gradient : Edges := fun _ => -1

theorem gradient_field (i : Fin 4) (p : Point) (k : Fin 3) :
    physicalField i gradient p k = vertex i k := by
  have cell_gradient : cellVector i gradient = vertex i := by
    funext a
    fin_cases a <;> simp [cellVector, gradient, edgeGradient, Fin.sum_univ_four, vertex] <;> ring
  simp only [physicalField, cell_gradient, centreWeight]
  ring

/-- The absolute determinant four multiplies the reference simplex factorial moments. -/
def factorialMoment (a b c d : ℕ) : ℝ :=
  4 * a.factorial * b.factorial * c.factorial * d.factorial /
    ((a + b + c + d + 3).factorial : ℝ)

def cellIntegral : CellPolynomial →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun a => factorialMoment (a 0) (a 1) (a 2) (a 3)

theorem cellIntegral_monomial_coefficient (a : Fin 4 →₀ ℕ) (r : ℝ) :
    cellIntegral (monomial a r) = r * factorialMoment (a 0) (a 1) (a 2) (a 3) := by
  change Finsupp.linearCombination ℝ _ (Finsupp.single a r) = _
  simp only [Finsupp.linearCombination_single, smul_eq_mul]

theorem cellIntegral_monomial (a b c d : ℕ) :
    cellIntegral (X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ d) = factorialMoment a b c d := by
  simp [X_pow_eq_monomial, monomial_mul, cellIntegral_monomial_coefficient, Finsupp.add_apply, Fin.ext_iff]

private theorem cellIntegral_second (i j : Fin 4) :
    cellIntegral (X i * X j) = if i = j then 1 / 15 else 1 / 30 := by
  rw [X, X, monomial_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [cellIntegral_monomial_coefficient, factorialMoment, Finsupp.add_apply,
      Finsupp.single_apply, Nat.factorial, Fin.ext_iff]

theorem cellIntegral_one : cellIntegral 1 = 2 / 3 := by
  have h := cellIntegral_monomial 0 0 0 0
  norm_num [factorialMoment, Nat.factorial] at h ⊢
  exact h

private def affine (a : Fin 4 → ℝ) : CellPolynomial := ∑ j, a j • X j

private theorem cellIntegral_affine_mul (a b : Fin 4 → ℝ) :
    cellIntegral (affine a * affine b) =
      ∑ i, ∑ j, (a i * b j) * (if i = j then 1 / 15 else 1 / 30) := by
  rw [affine, Finset.sum_mul]
  simp only [affine, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul,
    cellIntegral_second, mul_assoc, mul_left_comm]

private def fieldPolynomialCoefficients (i : Fin 4) (r : Point) (k : Fin 3) : Fin 4 → ℝ :=
  ![r k, -dot (vertex (corner i 0)) r * vertex i k,
    -dot (vertex (corner i 1)) r * vertex i k, -dot (vertex (corner i 2)) r * vertex i k]

private def vectorFieldPolynomial (i : Fin 4) (r : Point) (k : Fin 3) : CellPolynomial :=
  affine (fieldPolynomialCoefficients i r k)

def fieldPolynomial (i : Fin 4) (e : Edges) (k : Fin 3) : CellPolynomial :=
  vectorFieldPolynomial i (cellVector i e) k

theorem fieldPolynomial_eval (i : Fin 4) (e : Edges) (k : Fin 3) (t : Fin 4 → ℝ)
    (ht : t 0 + t 1 + t 2 + t 3 = 1) :
    eval t (fieldPolynomial i e k) = physicalField i e (referencePoint i t) k := by
  rw [physicalField, (reference_weights i t ht).1]
  simp [fieldPolynomial, vectorFieldPolynomial, affine, fieldPolynomialCoefficients, smul_eq_C_mul,
    Fin.sum_univ_four, referencePoint, dot]
  ring

def massForm (e f : Edges) : ℝ :=
  ∑ i, ∑ k, cellIntegral (fieldPolynomial i e k * fieldPolynomial i f k)

def curlForm (e f : Edges) : ℝ :=
  ∑ i, cellIntegral 1 * dot (physicalCurl i e) (physicalCurl i f)

set_option maxHeartbeats 700000 in
set_option maxRecDepth 1500 in
private theorem cell_mass (i : Fin 4) (r s : Point) :
    (∑ k, cellIntegral (vectorFieldPolynomial i r k * vectorFieldPolynomial i s k)) =
      (7 / 15) * dot r s + (1 / 15) * dot (vertex i) r * dot (vertex i) s := by
  simp only [vectorFieldPolynomial, cellIntegral_affine_mul, Fin.sum_univ_three, Fin.sum_univ_four]
  fin_cases i <;> simp (config := { decide := true }) [fieldPolynomialCoefficients, corner, vertex, dot] <;>
    ring

private theorem cell_curl (i : Fin 4) (e f : Edges) :
    cellIntegral 1 * dot (physicalCurl i e) (physicalCurl i f) =
      (8 / 3) * (3 * dot (cellVector i e) (cellVector i f) -
        dot (vertex i) (cellVector i e) * dot (vertex i) (cellVector i f)) := by
  simp only [cellIntegral_one, dot, physicalCurl_cross, cross]
  fin_cases i <;> norm_num [vertex] <;> ring

def edgeSum (e : Edges) : ℝ := ∑ j, e j

theorem massForm_exact (e f : Edges) :
    massForm e f = (8 / 15) * dotProduct e f + (11 / 30) * edgeSum e * edgeSum f := by
  simp only [massForm, fieldPolynomial, cell_mass]
  norm_num [Fin.sum_univ_four, dotProduct, edgeSum, cellVector, edgeGradient, dot, vertex]
  ring

theorem curlForm_exact (e f : Edges) :
    curlForm e f = (16 / 3) * dotProduct e f - (4 / 3) * edgeSum e * edgeSum f := by
  simp only [curlForm, cell_curl]
  norm_num [Fin.sum_univ_four, dotProduct, edgeSum, cellVector, edgeGradient, dot, vertex]
  ring

def edgeUnit (j : Fin 4) : Edges := fun k => if j = k then 1 else 0

private theorem edgeSum_unit (j : Fin 4) : edgeSum (edgeUnit j) = 1 := by
  simp [edgeSum, edgeUnit]

private theorem dotProduct_unit (j k : Fin 4) :
    dotProduct (edgeUnit j) (edgeUnit k) = if j = k then 1 else 0 := by
  simp [dotProduct, edgeUnit]

def assembledMass : Matrix (Fin 4) (Fin 4) ℝ := fun j k => massForm (edgeUnit j) (edgeUnit k)

def assembledCurl : Matrix (Fin 4) (Fin 4) ℝ := fun j k => curlForm (edgeUnit j) (edgeUnit k)

theorem assembledMass_entry (j k : Fin 4) : assembledMass j k =
    (if j = k then 8 / 15 else 0) + 11 / 30 := by
  rw [assembledMass, massForm_exact, dotProduct_unit, edgeSum_unit, edgeSum_unit]
  split <;> simp_all

theorem assembledCurl_entry (j k : Fin 4) : assembledCurl j k =
    (if j = k then 16 / 3 else 0) - 4 / 3 := by
  rw [assembledCurl, curlForm_exact, dotProduct_unit, edgeSum_unit, edgeSum_unit]
  split <;> simp_all

theorem mass_constraint (e : Edges) : massForm gradient e = -2 * edgeSum e := by
  rw [massForm_exact]
  simp [gradient, edgeSum, dotProduct, Fin.sum_univ_four]
  ring

def complementary (e : Edges) : Prop := massForm gradient e = 0

theorem complementary_iff (e : Edges) : complementary e ↔ edgeSum e = 0 := by
  rw [complementary, mass_constraint, mul_eq_zero]
  norm_num

def chart (x y z : ℝ) : Edges := fun i => dot (vertex i) ![x, y, z]

theorem cellVector_chart (i : Fin 4) (x y z : ℝ) : cellVector i (chart x y z) = ![x, y, z] := by
  funext k
  fin_cases k <;> norm_num [cellVector, chart, edgeGradient, dot, Fin.sum_univ_four, vertex] <;> ring

theorem chart_complementary (x y z : ℝ) : complementary (chart x y z) := by
  rw [complementary_iff]
  simp [edgeSum, chart, dot, Fin.sum_univ_four, vertex]
  ring

def chartCoordinates (e : Edges) : Point := fun k => (∑ j, e j * vertex j k) / 4

theorem chart_inverse (x y z : ℝ) : chartCoordinates (chart x y z) = ![x, y, z] := by
  funext k
  fin_cases k <;> norm_num [chartCoordinates, chart, dot, Fin.sum_univ_four, vertex] <;> ring

theorem chart_full {e : Edges} (he : complementary e) :
    chart (chartCoordinates e 0) (chartCoordinates e 1) (chartCoordinates e 2) = e := by
  have hsum := (complementary_iff e).mp he
  simp only [edgeSum, Fin.sum_univ_four] at hsum
  funext i
  fin_cases i <;> norm_num [chart, chartCoordinates, dot, Fin.sum_univ_four, vertex] <;> linarith only [hsum]

def graphEnergy (ell : ℝ) (e : Edges) : ℝ := massForm e e + ell ^ 2 * curlForm e e

theorem graphEnergy_chart (x y z : ℝ) :
    graphEnergy 1 (chart x y z) = (352 / 15) * (x ^ 2 + y ^ 2 + z ^ 2) := by
  have hsum := (complementary_iff (chart x y z)).mp (chart_complementary x y z)
  rw [graphEnergy, massForm_exact, curlForm_exact, hsum]
  norm_num [dotProduct, chart, Fin.sum_univ_four, dot, vertex]
  ring

theorem firstCell_mass_chart (x y z : ℝ) :
    (∑ k, cellIntegral (fieldPolynomial 0 (chart x y z) k ^ 2)) =
      (7 * (x ^ 2 + y ^ 2 + z ^ 2) + (x + y + z) ^ 2) / 15 := by
  simp only [fieldPolynomial, cellVector_chart, pow_two]
  rw [cell_mass]
  simp [dot, vertex]
  ring

def reducedSextic (x y z : ℝ) : ℝ :=
  (16 / 315) * (98 * (x ^ 6 + y ^ 6 + z ^ 6) +
    599 * (x ^ 4 * y ^ 2 + x ^ 4 * z ^ 2 + y ^ 4 * x ^ 2 + y ^ 4 * z ^ 2 +
      z ^ 4 * x ^ 2 + z ^ 4 * y ^ 2) + 2499 * x ^ 2 * y ^ 2 * z ^ 2)

def sixthMoment (e : Edges) : ℝ := ∑ i, cellIntegral ((∑ k, fieldPolynomial i e k ^ 2) ^ 3)

private theorem C_eq_smul_one (a : ℝ) : (C a : CellPolynomial) = a • (1 : CellPolynomial) := by
  simp [smul_eq_C_mul]

private def projectedWeight (a b c : ℝ) : CellPolynomial := a • X 1 + b • X 2 + c • X 3

private def projectedMoment (m n : ℕ) (a b c : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (j + 1),
    (a ^ k * b ^ (j - k) * c ^ (n - j)) *
      (n.choose j * (j.choose k : ℝ) * factorialMoment m k (j - k) (n - j))

private theorem cellIntegral_projectedWeight (m n : ℕ) (a b c : ℝ) :
    cellIntegral (X 0 ^ m * projectedWeight a b c ^ n) = projectedMoment m n a b c := by
  simp only [projectedMoment, projectedWeight, add_pow (a • (X 1 : CellPolynomial) + b • X 2),
    add_pow (a • (X 1 : CellPolynomial)) (b • X 2)]
  simp only [Finset.mul_sum, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp only [smul_pow, ← C_eq_coe_nat, C_eq_smul_one, smul_mul_assoc, mul_smul_comm,
    mul_one, map_smul, smul_eq_mul]
  rw [show cellIntegral (X 0 ^ m * (X 1 ^ k * X 2 ^ (j - k) * X 3 ^ (n - j))) = _ from
    by simpa only [mul_assoc] using cellIntegral_monomial m k (j - k) (n - j)]
  ring

private def normPolynomial (s t a b c : ℝ) : CellPolynomial :=
  C s * X 0 ^ 2 + C t * X 0 * projectedWeight a b c + 3 * projectedWeight a b c ^ 2

private theorem vectorFieldPolynomial_expand (i : Fin 4) (r : Point) (k : Fin 3) :
    vectorFieldPolynomial i r k = C (r k) * X 0 - C (vertex i k) *
      projectedWeight (dot (vertex (corner i 0)) r) (dot (vertex (corner i 1)) r)
        (dot (vertex (corner i 2)) r) := by
  simp [vectorFieldPolynomial, affine, fieldPolynomialCoefficients, projectedWeight,
    Fin.sum_univ_four, smul_eq_C_mul, C_mul, C_neg]
  ring

private theorem squaredField_normPolynomial (i : Fin 4) (r : Point) :
    (∑ k, vectorFieldPolynomial i r k ^ 2) =
      normPolynomial (dot r r) (-2 * dot (vertex i) r)
        (dot (vertex (corner i 0)) r) (dot (vertex (corner i 1)) r) (dot (vertex (corner i 2)) r) := by
  simp only [normPolynomial, vectorFieldPolynomial_expand]
  generalize projectedWeight (dot (vertex (corner i 0)) r) (dot (vertex (corner i 1)) r)
    (dot (vertex (corner i 2)) r) = q
  fin_cases i <;> norm_num [Fin.sum_univ_three, dot, vertex, C_add, C_mul, C_neg, map_ofNat] <;> ring

private theorem cellIntegral_normCube (s t a b c : ℝ) :
    cellIntegral (normPolynomial s t a b c ^ 3) =
      s ^ 3 * projectedMoment 6 0 a b c + 3 * s ^ 2 * t * projectedMoment 5 1 a b c +
      (9 * s ^ 2 + 3 * s * t ^ 2) * projectedMoment 4 2 a b c +
      (18 * s * t + t ^ 3) * projectedMoment 3 3 a b c +
      (27 * s + 9 * t ^ 2) * projectedMoment 2 4 a b c +
      27 * t * projectedMoment 1 5 a b c + 27 * projectedMoment 0 6 a b c := by
  let u : CellPolynomial := X 0
  let v := projectedWeight a b c
  have expanded : normPolynomial s t a b c ^ 3 =
      C (s ^ 3) * (u ^ 6 * v ^ 0) + C (3 * s ^ 2 * t) * (u ^ 5 * v ^ 1) +
      C (9 * s ^ 2 + 3 * s * t ^ 2) * (u ^ 4 * v ^ 2) +
      C (18 * s * t + t ^ 3) * (u ^ 3 * v ^ 3) +
      C (27 * s + 9 * t ^ 2) * (u ^ 2 * v ^ 4) + C (27 * t) * (u ^ 1 * v ^ 5) +
      C 27 * (u ^ 0 * v ^ 6) := by
    simp [normPolynomial, u, v, C_add, C_mul, C_pow, map_ofNat]
    ring
  rw [expanded]
  simp only [u, v, map_add cellIntegral, ← smul_eq_C_mul, cellIntegral.map_smul, smul_eq_mul,
    cellIntegral_projectedWeight]

private def cyclic (p : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ := p x y z + p y z x + p z x y

private def permutations (p : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  cyclic p x y z + cyclic p x z y

private def baseSextic (x y z : ℝ) : ℝ :=
  (1 / 315) * (392 * cyclic (fun a _ _ => a ^ 6) x y z +
    210 * permutations (fun a b _ => a ^ 5 * b) x y z +
    2396 * permutations (fun a b _ => a ^ 4 * b ^ 2) x y z -
    2782 * cyclic (fun a b c => a ^ 4 * b * c) x y z +
    648 * cyclic (fun a b _ => a ^ 3 * b ^ 3) x y z -
    2456 * permutations (fun a b c => a ^ 3 * b ^ 2 * c) x y z +
    9996 * x ^ 2 * y ^ 2 * z ^ 2)

set_option maxHeartbeats 1500000 in
private theorem baseSextic_exact (x y z : ℝ) :
    cellIntegral (normPolynomial (x * x + y * y + z * z) (-2 * (x + y + z))
      (x - y - z) (-x + y - z) (-x - y + z) ^ 3) = baseSextic x y z := by
  rw [cellIntegral_normCube]
  norm_num [projectedMoment, factorialMoment, Finset.sum_range_succ, Nat.choose, Nat.factorial,
    baseSextic, permutations, cyclic]
  ring

/-- Coordinate sign changes identify the four local squared fields with the
first cone's field before application of the common integration functional. -/
private theorem cellSixth_symmetry (i : Fin 4) (x y z : ℝ) :
    cellIntegral ((∑ k, fieldPolynomial i (chart x y z) k ^ 2) ^ 3) =
      baseSextic (vertex i 0 * x) (vertex i 1 * y) (vertex i 2 * z) := by
  simp only [fieldPolynomial, cellVector_chart, squaredField_normPolynomial, ← baseSextic_exact]
  apply congrArg (fun q : CellPolynomial => cellIntegral (q ^ 3))
  congr 1 <;> (fin_cases i <;> simp [dot, corner, vertex] <;> ring1)

theorem sixthMoment_chart (x y z : ℝ) : sixthMoment (chart x y z) = reducedSextic x y z := by
  simp only [sixthMoment, cellSixth_symmetry, Fin.sum_univ_four]
  simp [vertex, baseSextic, permutations, cyclic, reducedSextic]
  ring

/-- The rational circulation that attains the sharp sixth-moment quotient. -/
theorem sharp_lower_direction :
    let e := chart 1 1 1
    e = ![3, -1, -1, -1] ∧ complementary e ∧ graphEnergy 1 e = 352 / 5 ∧
      sixthMoment e = 34064 / 105 ∧ sixthMoment e / graphEnergy 1 e ^ 3 = 53225 / 57243648 := by
  have circulation : chart 1 1 1 = ![3, -1, -1, -1] := by
    funext i
    fin_cases i <;> norm_num [chart, vertex, dot]
  have energy : graphEnergy 1 (chart 1 1 1) = 352 / 5 := by
    norm_num [graphEnergy_chart]
  have moment : sixthMoment (chart 1 1 1) = 34064 / 105 := by
    norm_num [sixthMoment_chart, reducedSextic]
  refine ⟨circulation, chart_complementary 1 1 1, energy, moment, ?_⟩
  rw [energy, moment]
  norm_num

theorem sharp_lower {K : ℝ}
    (bound : ∀ e : Edges, complementary e → sixthMoment e ≤ K * graphEnergy 1 e ^ 3) :
    53225 / 57243648 ≤ K := by
  obtain ⟨_, admitted, energy, _, quotient⟩ := sharp_lower_direction
  rw [← quotient]
  apply (div_le_iff₀ (pow_pos ?_ 3)).2 (bound _ admitted)
  rw [energy]
  norm_num

end

end Max.SymmetricTetrahedralAssembly

/-- info: 'Max.SymmetricTetrahedralAssembly.common_face_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SymmetricTetrahedralAssembly.common_face_trace

/-- info: 'Max.SymmetricTetrahedralAssembly.radial_edge_circulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SymmetricTetrahedralAssembly.radial_edge_circulation

/-- info: 'Max.SymmetricTetrahedralAssembly.massForm_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SymmetricTetrahedralAssembly.massForm_exact

/-- info: 'Max.SymmetricTetrahedralAssembly.curlForm_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SymmetricTetrahedralAssembly.curlForm_exact

/-- info: 'Max.SymmetricTetrahedralAssembly.sixthMoment_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SymmetricTetrahedralAssembly.sixthMoment_chart

/-- info: 'Max.SymmetricTetrahedralAssembly.sharp_lower_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SymmetricTetrahedralAssembly.sharp_lower_direction
