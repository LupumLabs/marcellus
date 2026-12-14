import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Constant-current aliasing at mesh ratio two

Use the unit cylinder `[0,1] × T²`, with periodic transverse axes. Each
transverse axis has pairs of consecutive field intervals. The conduction
cells have twice the field width and their line samples visit the odd
transverse field vertices. The conduction current density is the constant
unit longitudinal vector. All quantities below are in unit-length
coordinates, and the curl graph norm uses a unit reference length.

We express the edge field in **field values**, rather than voltages, for
the longitudinal block. Along each longitudinal interval the edge basis is
constant. Transversely the basis is periodic nodal P1 in each direction.
The two other edge components are orthogonal to the longitudinal component
in the L² mass and have zero load for both constructions.
-/

namespace Max.TransferAlias

open Matrix
open scoped BigOperators Kronecker Matrix MatrixOrder

noncomputable section

set_option autoImplicit false

/-- (Conduction interval, even or odd field vertex). There are at least four field intervals. -/
abbrev Vertex (n : ℕ) := Fin (n + 2) × Bool

/-- Transverse coefficients of the longitudinal field on one field interval. -/
abbrev Transverse (n : ℕ) := Vertex n → Vertex n → ℝ

def width (n : ℕ) : ℝ := 1 / (2 * (n + 2 : ℕ) : ℝ)

theorem width_pos (n : ℕ) : 0 < width n := by
  unfold width
  positivity

theorem width_mul_pairs (n : ℕ) : width n * (n + 2 : ℕ) = 1 / 2 := by
  unfold width
  have hn : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

theorem vertex_count (n : ℕ) : Fintype.card (Vertex n) = 2 * (n + 2) := by
  simp [Vertex, Nat.mul_comm]

theorem width_mul_intervals (n : ℕ) : width n * (2 * (n + 2) : ℕ) = 1 := by
  unfold width
  have hn : ((2 * (n + 2) : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  rfl

def coordinate {n : ℕ} (k : Vertex n) : ℝ :=
  (2 * (k.1.val : ℝ) + if k.2 then 1 else 0) * width n

def conductionCenter {n : ℕ} (k : Fin (n + 2)) : ℝ :=
  (2 * (k.val : ℝ) + 1) * width n

theorem sample_is_odd_vertex {n : ℕ} (k : Fin (n + 2)) :
    coordinate (k, true) = conductionCenter k := by rfl

def next {n : ℕ} (k : Vertex n) : Vertex n :=
  (if k.2 then k.1 + 1 else k.1, !k.2)

def prev {n : ℕ} (k : Vertex n) : Vertex n :=
  (if k.2 then k.1 else k.1 - 1, !k.2)

def alternating {n : ℕ} (k : Vertex n) : ℝ := if k.2 then 1 else -1

@[simp] theorem alternating_next {n : ℕ} (k : Vertex n) :
    alternating (next k) = -alternating k := by
  rcases k with ⟨k, b⟩
  cases b <;> simp [alternating, next]

@[simp] theorem alternating_prev {n : ℕ} (k : Vertex n) :
    alternating (prev k) = -alternating k := by
  rcases k with ⟨k, b⟩
  cases b <;> simp [alternating, prev]

/-- Exact interval integral of the P1 functions with the indicated endpoint values.
The product on the reference interval has coefficients
`u0*v0`, `u0*(v1-v0)+(u1-u0)*v0`, `(u1-u0)*(v1-v0)`.
Its three polynomial moments are 1, 1/2, and 1/3. -/
def p1Inner (h u0 u1 v0 v1 : ℝ) : ℝ :=
  h * (u0 * v0 + (u0 * (v1 - v0) + (u1 - u0) * v0) / 2 +
    (u1 - u0) * (v1 - v0) / 3)

theorem p1Inner_formula (h u0 u1 v0 v1 : ℝ) :
    p1Inner h u0 u1 v0 v1 = h / 6 * (2 * u0 * v0 + u0 * v1 + u1 * v0 + 2 * u1 * v1) := by
  unfold p1Inner
  ring

/-- The mass row for a hat is the contribution of each incident interval. -/
def mass1 {n : ℕ} (h : ℝ) (u : Vertex n → ℝ) (k : Vertex n) : ℝ :=
  p1Inner h (u (prev k)) (u k) 0 1 + p1Inner h (u k) (u (next k)) 1 0

theorem mass1_stencil {n : ℕ} (h : ℝ) (u : Vertex n → ℝ) (k : Vertex n) :
    mass1 h u k = h / 6 * (u (prev k) + 4 * u k + u (next k)) := by
  simp only [mass1, p1Inner_formula]
  ring

/-- The tensor mass acts by the two one-dimensional periodic P1 masses. -/
def mass {n : ℕ} (h : ℝ) (u : Transverse n) : Transverse n :=
  fun y z => mass1 h (fun a => mass1 h (u a) z) y

def sampled1 {n : ℕ} (h : ℝ) (k : Vertex n) : ℝ :=
  ∑ cell : Fin (n + 2), if k = (cell, true) then 2 * h else 0

private theorem sampled1_parity {n : ℕ} (h : ℝ) (k : Vertex n) :
    sampled1 h k = if k.2 then 2 * h else 0 := by
  classical
  rcases k with ⟨i, b⟩
  cases b <;> simp [sampled1]

/-- Integral of a field hat against unit current, from the two incident intervals. -/
def integratedHat (h : ℝ) : ℝ :=
  p1Inner h 1 1 0 1 + p1Inner h 1 1 1 0

theorem integratedHat_eq (h : ℝ) : integratedHat h = h := by
  unfold integratedHat p1Inner
  ring

/-- Apply the conjugate line quadrature and the physical volume functional to each basis test. -/
def pathLoad {n : ℕ} (h : ℝ) : Transverse n := fun y z => sampled1 h y * sampled1 h z

def volumeLoad {n : ℕ} (h : ℝ) : Transverse n := fun _ _ => integratedHat h ^ 2

def loadError {n : ℕ} (h : ℝ) : Transverse n :=
  fun y z => pathLoad h y z - volumeLoad h y z

theorem loadError_formula {n : ℕ} (h : ℝ) (y z : Vertex n) :
    loadError h y z = h ^ 2 * (alternating y * (1 + alternating z) + alternating z) := by
  rcases y with ⟨a, y⟩
  rcases z with ⟨b, z⟩
  cases y <;> cases z <;> simp only [loadError, pathLoad, volumeLoad, integratedHat_eq,
    sampled1_parity, alternating, Bool.false_eq_true, ↓reduceIte] <;> ring

def relativePattern {n : ℕ} : Transverse n :=
  fun y z => (1 + 3 * alternating y) * (1 + 3 * alternating z)

def errorPattern {n : ℕ} : Transverse n := fun y z => relativePattern y z - 1

theorem volume_riesz {n : ℕ} (h : ℝ) (y z : Vertex n) :
    mass h (fun _ _ => 1) y z = volumeLoad h y z := by
  simp only [mass, mass1_stencil, volumeLoad, integratedHat_eq]
  ring

theorem path_riesz {n : ℕ} (h : ℝ) (y z : Vertex n) :
    mass h relativePattern y z = pathLoad h y z := by
  rcases y with ⟨a, y⟩
  rcases z with ⟨b, z⟩
  cases y <;> cases z <;>
    simp only [mass, mass1_stencil, relativePattern, pathLoad, sampled1_parity,
      alternating, next, prev, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> ring

/-- The pointwise mass equation certifies the Riesz representer without an approximate inverse. -/
theorem error_riesz {n : ℕ} (h : ℝ) (y z : Vertex n) :
    mass h errorPattern y z = loadError h y z := by
  rw [show mass h errorPattern y z =
      mass h relativePattern y z - mass h (fun _ _ => 1) y z by
    simp only [mass, mass1_stencil, errorPattern]
    ring]
  rw [path_riesz, volume_riesz]
  rfl

def pairing {n : ℕ} (u v : Transverse n) : ℝ := ∑ y, ∑ z, u y z * v y z

theorem pairCount (n : ℕ) (f : Bool → ℝ) :
    (∑ k : Vertex n, f k.2) = (n + 2 : ℕ) * (f true + f false) := by
  simp [Fintype.sum_prod_type, mul_add]

theorem pairedParity (n : ℕ) (f : Bool → Bool → ℝ) :
    (∑ y : Vertex n, ∑ z : Vertex n, f y.2 z.2) =
      ((n + 2 : ℕ) : ℝ) ^ 2 *
        (f true true + f true false + f false true + f false false) := by
  calc
    _ = ∑ y : Vertex n, ((n + 2 : ℕ) : ℝ) * (f y.2 true + f y.2 false) := by
      apply Finset.sum_congr rfl
      intro y _
      exact pairCount n (f y.2)
    _ = _ := by rw [pairCount n (fun b => ((n + 2 : ℕ) : ℝ) * (f b true + f b false))]; ring

private theorem ratioSquared_aux (n : ℕ) (h : ℝ) :
    pairing (loadError (n := n) h) errorPattern = ((n + 2 : ℕ) : ℝ) ^ 2 * (60 * h ^ 2) := by
  let f (a b : Bool) : ℝ := (((if a then 2 * h else 0) * (if b then 2 * h else 0)) - h ^ 2) *
    (((1 + 3 * (if a then 1 else -1)) * (1 + 3 * (if b then 1 else -1))) - 1)
  have eval : pairing (loadError (n := n) h) errorPattern = ∑ y : Vertex n, ∑ z : Vertex n, f y.2 z.2 := by
    simp only [f, pairing, loadError, pathLoad, volumeLoad, integratedHat_eq,
      sampled1_parity, errorPattern, relativePattern, alternating]
  rw [eval, pairedParity n f]
  have hscale : f true true + f true false + f false true + f false false = 60 * h ^ 2 := by
    dsimp [f]
    ring
  rw [hscale]

theorem strong_error_sq (n : ℕ) :
    pairing (loadError (n := n) (width n)) errorPattern = 15 := by
  rw [ratioSquared_aux, show ((n + 2 : ℕ) : ℝ) ^ 2 * (60 * width n ^ 2) =
      60 * (width n * (n + 2 : ℕ)) ^ 2 by ring, width_mul_pairs]
  norm_num

theorem reference_work (n : ℕ) :
    pairing (volumeLoad (n := n) (width n)) (fun _ _ => 1) = 1 := by
  simp only [pairing, volumeLoad, integratedHat_eq, mul_one]
  rw [pairedParity n (fun _ _ => width n ^ 2)]
  rw [show ((n + 2 : ℕ) : ℝ) ^ 2 *
      (width n ^ 2 + width n ^ 2 + width n ^ 2 + width n ^ 2) =
      4 * (width n * (n + 2 : ℕ)) ^ 2 by ring, width_mul_pairs]
  norm_num

theorem sampled_work (n : ℕ) :
    pairing (pathLoad (n := n) (width n)) (fun _ _ => 1) = 1 := by
  let f (a b : Bool) : ℝ := (if a then 2 * width n else 0) * (if b then 2 * width n else 0)
  have eval : pairing (pathLoad (n := n) (width n)) (fun _ _ => 1) = ∑ y : Vertex n, ∑ z : Vertex n, f y.2 z.2 := by
    simp only [f, pairing, pathLoad, sampled1_parity, mul_one]
  rw [eval, pairedParity n f]
  have hscale : f true true + f true false + f false true + f false false = 4 * width n ^ 2 := by
    dsimp [f]
    ring
  rw [hscale, show ((n + 2 : ℕ) : ℝ) ^ 2 * (4 * width n ^ 2) =
      4 * (width n * (n + 2 : ℕ)) ^ 2 by ring, width_mul_pairs]
  norm_num

/-- In the longitudinal direction the field value is constant on an interval.
The block mass is its transverse mass times the interval length, and both
loads receive exactly the same interval-length factor. -/
theorem longitudinal_block_riesz {n : ℕ} (h : ℝ) (y z : Vertex n) :
    h * mass h errorPattern y z =
      h * pathLoad h y z - h * volumeLoad h y z := by
  rw [error_riesz, loadError, mul_sub]

theorem full_strong_error_sq (n : ℕ) :
    (∑ _x : Vertex n, width n * pairing (loadError (n := n) (width n)) errorPattern) = 15 := by
  rw [pairCount n (fun _ => width n * pairing (loadError (n := n) (width n)) errorPattern),
    strong_error_sq]
  rw [show ((n + 2 : ℕ) : ℝ) * (width n * 15 + width n * 15) =
      30 * (width n * (n + 2 : ℕ)) by ring, width_mul_pairs]
  norm_num

/-! ## Positivity and the sharp L² bound on arbitrary longitudinal fields -/

private theorem next_prev {n : ℕ} (k : Vertex n) : next (prev k) = k := by
  rcases k with ⟨j, b⟩
  cases b <;> simp [next, prev]

private theorem prev_next {n : ℕ} (k : Vertex n) : prev (next k) = k := by
  rcases k with ⟨j, b⟩
  cases b <;> simp [next, prev]

private def adjacentSum (n : ℕ) : Matrix (Vertex n) (Vertex n) ℝ :=
  fun i j => (if j = i then 1 else 0) + (if j = next i then 1 else 0)

private theorem adjacent_action {n : ℕ} (u : Vertex n → ℝ) (i : Vertex n) :
    ((adjacentSum n) *ᵥ u) i = u i + u (next i) := by
  simp [adjacentSum, mulVec, dotProduct, add_mul, Finset.sum_add_distrib]

private theorem adjacent_adjoint_action {n : ℕ} (u : Vertex n → ℝ) (i : Vertex n) :
    ((adjacentSum n)ᴴ *ᵥ u) i = u i + u (prev i) := by
  have hNext (j : Vertex n) : i = next j ↔ j = prev i := by
    constructor
    · intro e
      rw [e, prev_next]
    · rintro rfl
      rw [next_prev]
  simp [adjacentSum, mulVec, dotProduct, conjTranspose_apply, hNext, add_mul,
    Finset.sum_add_distrib, eq_comm (a := i)]

/-- The P1 mass is the sum of a positive diagonal and the Gram form of adjacent sums. -/
private def axisMass (n : ℕ) (h : ℝ) : Matrix (Vertex n) (Vertex n) ℝ :=
  (h / 3) • 1 + (h / 6) • ((adjacentSum n)ᴴ * adjacentSum n)

private theorem axis_mass_action {n : ℕ} (h : ℝ) (u : Vertex n → ℝ) (i : Vertex n) :
    (axisMass n h *ᵥ u) i = mass1 h u i := by
  rw [axisMass, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, adjacent_adjoint_action, adjacent_action,
    next_prev, mass1_stencil]
  ring

private theorem axis_mass_positive (n : ℕ) {h : ℝ} (hh : 0 < h) : (axisMass n h).PosDef := by
  apply PosDef.add_posSemidef (PosDef.one.smul (div_pos hh (by norm_num : (0 : ℝ) < 3)))
  exact (posSemidef_conjTranspose_mul_self (adjacentSum n)).smul (by positivity : (0 : ℝ) ≤ h / 6)

abbrev CrossSection (n : ℕ) := Vertex n × Vertex n

/-- A field coefficient in every longitudinal interval and at each transverse vertex. -/
abbrev LongitudinalIndex (n : ℕ) := Vertex n × CrossSection n

private def crossSectionMass (n : ℕ) (h : ℝ) : Matrix (CrossSection n) (CrossSection n) ℝ :=
  axisMass n h ⊗ₖ axisMass n h

private theorem cross_section_mass_action {n : ℕ} (h : ℝ) (u : CrossSection n → ℝ) (y z : Vertex n) :
    (crossSectionMass n h *ᵥ u) (y, z) = mass h (fun a b => u (a, b)) y z := by
  rw [mass, ← axis_mass_action]
  change (∑ p : CrossSection n, (axisMass n h y p.1 * axisMass n h z p.2) * u p) =
    ∑ a : Vertex n, axisMass n h y a * mass1 h (fun b => u (a, b)) z
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [← axis_mass_action]
  simp only [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

private def longitudinalMass (n : ℕ) : Matrix (LongitudinalIndex n) (LongitudinalIndex n) ℝ :=
  (width n • (1 : Matrix (Vertex n) (Vertex n) ℝ)) ⊗ₖ crossSectionMass n (width n)

private theorem longitudinal_mass_action {n : ℕ} (u : LongitudinalIndex n → ℝ) (x y z : Vertex n) :
    (longitudinalMass n *ᵥ u) (x, y, z) = width n * mass (width n) (fun a b => u (x, a, b)) y z := by
  rw [← cross_section_mass_action (width n) (fun yz => u (x, yz)) y z]
  change (∑ p : LongitudinalIndex n, ((width n • (1 : Matrix (Vertex n) (Vertex n) ℝ)) x p.1 *
    crossSectionMass n (width n) (y, z) p.2) * u p) =
    width n * ∑ yz : CrossSection n, crossSectionMass n (width n) (y, z) yz * u (x, yz)
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  simp only [Matrix.smul_apply, smul_eq_mul, one_apply]
  rw [Finset.sum_eq_single x]
  · simp [mul_assoc]
  · intro b _ hbx
    simp [Ne.symm hbx]
  · simp

private theorem longitudinal_mass_positive (n : ℕ) : (longitudinalMass n).PosDef := by
  apply PosDef.kronecker (PosDef.one.smul (width_pos n))
  exact (axis_mass_positive n (width_pos n)).kronecker (axis_mass_positive n (width_pos n))

/-- Squared L² norm of an arbitrary longitudinal test on the tensor mesh. -/
def longitudinalL2Sq {n : ℕ} (u : LongitudinalIndex n → ℝ) : ℝ :=
  u ⬝ᵥ (longitudinalMass n *ᵥ u)

theorem longitudinal_l2_nonneg {n : ℕ} (u : LongitudinalIndex n → ℝ) : 0 ≤ longitudinalL2Sq u := by
  simpa [longitudinalL2Sq] using (longitudinal_mass_positive n).posSemidef.dotProduct_mulVec_nonneg u

theorem longitudinal_l2_slices {n : ℕ} (u : LongitudinalIndex n → ℝ) :
    longitudinalL2Sq u = ∑ x, width n * pairing (fun y z => u (x, y, z))
      (mass (width n) (fun y z => u (x, y, z))) := by
  change (∑ p : LongitudinalIndex n, u p * (longitudinalMass n *ᵥ u) p) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type]
  simp only [longitudinal_mass_action, pairing, Finset.mul_sum, mul_left_comm]

/-- Path deposition minus the matched volume load on a longitudinal test. -/
def errorWork {n : ℕ} (u : LongitudinalIndex n → ℝ) : ℝ :=
  u ⬝ᵥ (fun p => width n * loadError (width n) p.2.1 p.2.2)

private theorem matrix_cauchy {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : Matrix ι ι ℝ} (ha : a.PosSemidef) (u v : ι → ℝ) :
    (u ⬝ᵥ (a *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (a *ᵥ u)) * (v ⬝ᵥ (a *ᵥ v)) := by
  obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  have factor (x y : ι → ℝ) : x ⬝ᵥ ((star b * b) *ᵥ y) = (b *ᵥ x) ⬝ᵥ (b *ᵥ y) := by
    rw [star_eq_conjTranspose, ← mulVec_mulVec, dotProduct_mulVec]
    congr 1
    funext i
    simp [vecMul, mulVec, dotProduct, mul_comm]
  rw [factor u v, factor u u, factor v v]
  simpa only [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (b *ᵥ u) (b *ᵥ v)

def longitudinalRepresenter {n : ℕ} : LongitudinalIndex n → ℝ :=
  fun p => errorPattern p.2.1 p.2.2

private theorem longitudinal_load_riesz (n : ℕ) :
    longitudinalMass n *ᵥ longitudinalRepresenter = fun p => width n * loadError (width n) p.2.1 p.2.2 := by
  funext p
  rcases p with ⟨x, y, z⟩
  simp only [longitudinal_mass_action, longitudinalRepresenter, error_riesz]

theorem longitudinal_attains (n : ℕ) :
    longitudinalL2Sq (longitudinalRepresenter (n := n)) = 15 ∧
      errorWork (longitudinalRepresenter (n := n)) = 15 := by
  rw [longitudinalL2Sq, longitudinal_load_riesz]
  suffices errorWork (longitudinalRepresenter (n := n)) = 15 from ⟨this, this⟩
  unfold errorWork
  change (∑ p : LongitudinalIndex n,
    longitudinalRepresenter p * (width n * loadError (width n) p.2.1 p.2.2)) = 15
  convert full_strong_error_sq n using 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum, longitudinalRepresenter, pairing, mul_left_comm, mul_comm]

/-- Every longitudinal test satisfies the sharp squared dual inequality.
The attaining test varies freely in the finite-dimensional tensor space.
The omitted orthogonal field components only add nonnegative squared norm. -/
theorem longitudinal_L2_bound {n : ℕ} (u : LongitudinalIndex n → ℝ) :
    errorWork u ^ 2 ≤ 15 * longitudinalL2Sq u := by
  have h := matrix_cauchy (longitudinal_mass_positive n).posSemidef u longitudinalRepresenter
  rw [longitudinal_load_riesz n] at h
  change errorWork u ^ 2 ≤ longitudinalL2Sq u * errorWork (longitudinalRepresenter (n := n)) at h
  rw [(longitudinal_attains n).2, mul_comm] at h
  exact h

/-- The unit test is the volume load's representer and has squared norm one. -/
theorem longitudinal_reference_mass (n : ℕ) :
    (longitudinalMass n *ᵥ (fun _ => 1)) = fun p => width n * volumeLoad (width n) p.2.1 p.2.2 := by
  funext p
  rcases p with ⟨x, y, z⟩
  rw [longitudinal_mass_action, volume_riesz]

theorem longitudinal_reference_norm_sq (n : ℕ) :
    longitudinalL2Sq (n := n) (fun _ => 1) = 1 := by
  rw [longitudinalL2Sq, longitudinal_reference_mass]
  change (∑ p : LongitudinalIndex n, 1 * (width n * volumeLoad (width n) p.2.1 p.2.2)) = 1
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ _x : Vertex n, width n := by
      apply Finset.sum_congr rfl
      intro _ _
      simp only [one_mul, ← Finset.mul_sum]
      rw [Fintype.sum_prod_type, ← show pairing (volumeLoad (n := n) (width n)) (fun _ _ => 1) =
        ∑ y : Vertex n, ∑ z : Vertex n, volumeLoad (width n) y z by simp [pairing], reference_work, mul_one]
    _ = 1 := by
      rw [pairCount n (fun _ => width n)]
      rw [show ((n + 2 : ℕ) : ℝ) * (width n + width n) = 2 * (width n * (n + 2 : ℕ)) by ring,
        width_mul_pairs]
      norm_num

/-! ## Averaging under matching end traces -/

/-- The x integral of the reconstructed longitudinal field, in unit-length coordinates. -/
def longitudinalAverage {n : ℕ} (u : LongitudinalIndex n → ℝ) : Transverse n :=
  fun y z => ∑ x, width n * u (x, y, z)

theorem longitudinal_average_preserves_error {n : ℕ} (u : LongitudinalIndex n → ℝ) :
    errorWork u = pairing (loadError (width n)) (longitudinalAverage u) := by
  change (∑ p : LongitudinalIndex n, u p * (width n * loadError (width n) p.2.1 p.2.2)) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc
    _ = ∑ yz : CrossSection n, loadError (width n) yz.1 yz.2 * longitudinalAverage u yz.1 yz.2 := by
      apply Finset.sum_congr rfl
      intro yz _
      simp only [longitudinalAverage, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

/-- Forward differences of a tangential component sum to the actual end trace jump. -/
theorem longitudinal_trace_jump {m : ℕ} (t : Fin (m + 1) → ℝ) :
    (∑ x : Fin m, (t x.succ - t x.castSucc)) = t (Fin.last m) - t 0 := by
  rw [Finset.sum_sub_distrib]
  have h0 := Fin.sum_univ_succ t
  have h1 := Fin.sum_univ_castSucc t
  linarith only [h0, h1]

/-- The curl component averaged in x keeps its transverse derivative and
loses the longitudinal derivative of the tangential field when the end
traces match. Here `d` is the transverse derivative integrated per interval. -/
theorem matching_end_trace_curl_average {m : ℕ} (d : Fin m → ℝ) (t : Fin (m + 1) → ℝ)
    (matching : t (Fin.last m) = t 0) :
    (∑ x : Fin m, (d x - (t x.succ - t x.castSucc))) = ∑ x : Fin m, d x := by
  rw [Finset.sum_sub_distrib, longitudinal_trace_jump, matching, sub_self, sub_zero]

/-- Jensen's inequality for the longitudinal average of a component that is
constant in each equally sized field interval. -/
theorem longitudinal_average_contraction {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) :
    ((∑ x, f x) / (m : ℝ)) ^ 2 ≤ (∑ x, f x ^ 2) / (m : ℝ) := by
  have hpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h : (∑ x, f x) ^ 2 ≤ (∑ x, f x ^ 2) * (m : ℝ) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun _ => (1 : ℝ))
  apply (le_div_iff₀ hpos).2
  calc
    _ = (∑ x, f x) ^ 2 / (m : ℝ) := by field_simp
    _ ≤ _ := (div_le_iff₀ hpos).2 h

/-! ## A curl-free probe at a free end trace -/

/-- The longitudinal vertex index has both end planes. The remaining axes are periodic. -/
abbrev CylinderVertex (n : ℕ) := Fin (2 * (n + 2) + 1) × Vertex n × Vertex n

/-- Nodal values of the Q1 potential supported in the first longitudinal layer. -/
def boundaryPotential {n : ℕ} (p : CylinderVertex n) : ℝ :=
  if p.1.val = 0 then alternating p.2.1 else 0

def boundaryGradient {n : ℕ} (tail head : CylinderVertex n) : ℝ :=
  boundaryPotential head - boundaryPotential tail

theorem layer_curl_zero {n : ℕ} (a b c d : CylinderVertex n) :
    boundaryGradient a b + boundaryGradient b c + boundaryGradient c d + boundaryGradient d a = 0 := by
  unfold boundaryGradient
  ring

theorem layer_nonzero_tangent_jump {n : ℕ} (y z : Vertex n) :
    boundaryGradient ((0, y, z) : CylinderVertex n) (0, next y, z) ≠
      boundaryGradient (Fin.last (2 * (n + 2)), y, z) (Fin.last (2 * (n + 2)), next y, z) := by
  rcases y with ⟨y, b⟩
  cases b <;> norm_num [boundaryGradient, boundaryPotential, alternating, next]

/-- The integral of the gradient's longitudinal component. The first element
contributes its length times the longitudinal derivative. The other elements
have zero potential at both ends. -/
def integratedBoundaryGradient (n : ℕ) : Transverse n :=
  fun y _ => width n * ((0 - alternating y) / width n)

private theorem boundary_gradient_integral (n : ℕ) (y z : Vertex n) :
    integratedBoundaryGradient n y z = -alternating y := by
  unfold integratedBoundaryGradient
  have hh : width n ≠ 0 := (width_pos n).ne'
  field_simp
  exact zero_sub _

theorem longitudinal_integral_is_first_edge (n : ℕ) (y z : Vertex n) :
    integratedBoundaryGradient n y z = boundaryGradient ((0, y, z) : CylinderVertex n) (1, y, z) := by
  rw [boundary_gradient_integral]
  norm_num [boundaryGradient, boundaryPotential]

theorem longitudinal_gradient_away_from_first_edge {n : ℕ} (x x' : Fin (2 * (n + 2) + 1))
    (y z : Vertex n) (hx : x.val ≠ 0) (hx' : x'.val ≠ 0) :
    boundaryGradient (x, y, z) (x', y, z) = 0 := by
  simp [boundaryGradient, boundaryPotential, hx, hx']

theorem boundary_probe_work (n : ℕ) :
    pairing (loadError (n := n) (width n)) (integratedBoundaryGradient n) = -1 := by
  let f (a b : Bool) : ℝ :=
    ((if a then 2 * width n else 0) * (if b then 2 * width n else 0) - width n ^ 2) *
      -(if a then 1 else -1)
  have eval : pairing (loadError (n := n) (width n)) (integratedBoundaryGradient n) =
      ∑ y : Vertex n, ∑ z : Vertex n, f y.2 z.2 := by
    simp only [pairing, loadError, pathLoad, volumeLoad, integratedHat_eq, sampled1_parity,
      boundary_gradient_integral, alternating, f]
  rw [eval, pairedParity n f]
  have hscale : f true true + f true false + f false true + f false false = -4 * width n ^ 2 := by
    simp [f]
    ring
  rw [hscale, show ((n + 2 : ℕ) : ℝ) ^ 2 * (-4 * width n ^ 2) =
    -4 * (width n * (n + 2 : ℕ)) ^ 2 by ring, width_mul_pairs]
  norm_num

/-- Exact integral of the square of the derivative of one P1 element. -/
def derivativeEnergy (h a b : ℝ) : ℝ := (b - a) ^ 2 / h

/-- Integral of the squared gradient of the product of two local P1 factors.
The first factor is the longitudinal end hat. The transverse periodic
factor alternates. The third coordinate integrates to one. -/
def endLayerNormSq (n : ℕ) : ℝ :=
  ∑ y : Vertex n, (
    derivativeEnergy (width n) 1 0 *
      p1Inner (width n) (alternating y) (alternating (next y)) (alternating y) (alternating (next y)) +
    p1Inner (width n) 1 0 1 0 * derivativeEnergy (width n) (alternating y) (alternating (next y)))

private theorem layer_cell_energy (n : ℕ) (y : Vertex n) :
    derivativeEnergy (width n) 1 0 *
        p1Inner (width n) (alternating y) (alternating (next y)) (alternating y) (alternating (next y)) +
      p1Inner (width n) 1 0 1 0 * derivativeEnergy (width n) (alternating y) (alternating (next y)) =
      5 / 3 := by
  have hh : width n ≠ 0 := (width_pos n).ne'
  rcases y with ⟨y, b⟩
  rw [alternating_next]
  cases b <;> norm_num [derivativeEnergy, p1Inner_formula, alternating] <;> field_simp <;> norm_num

theorem layer_norm_sq (n : ℕ) : endLayerNormSq n = 5 / (3 * width n) := by
  simp only [endLayerNormSq, layer_cell_energy]
  rw [pairCount n (fun _ => 5 / 3)]
  have hh : width n ≠ 0 := (width_pos n).ne'
  field_simp
  nlinarith only [width_mul_pairs n]

def lowerBoundSq (n : ℕ) : ℝ :=
  pairing (loadError (n := n) (width n)) (integratedBoundaryGradient n) ^ 2 / endLayerNormSq n

/-- The graph-norm denominator is this L² norm because the test is curl-free. -/
theorem free_trace_lower_bound (n : ℕ) : lowerBoundSq n = 3 * width n / 5 := by
  rw [lowerBoundSq, boundary_probe_work, layer_norm_sq]
  have hh : width n ≠ 0 := (width_pos n).ne'
  field_simp

/-- Any first-order dual-norm bound would give a uniform squared quotient
bound (C h^2) on these concrete free-trace probes. Every real (C) fails. -/
theorem no_uniform_first_order_free_trace (C : ℝ) :
    ∃ n, C * width n ^ 2 < lowerBoundSq n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (5 * C / 6)
  refine ⟨n, ?_⟩
  rw [free_trace_lower_bound]
  have hc : C < (6 / 5 : ℝ) * (n + 2 : ℕ) := by
    push_cast
    linarith only [hn]
  have hp := mul_lt_mul_of_pos_right hc (width_pos n)
  have hb : C * width n < 3 / 5 := by
    rw [show (6 / 5 : ℝ) * (n + 2 : ℕ) * width n =
      (6 / 5 : ℝ) * (width n * (n + 2 : ℕ)) by ring, width_mul_pairs] at hp
    linarith only [hp]
  calc
    C * width n ^ 2 = (C * width n) * width n := by ring
    _ < (3 / 5) * width n := mul_lt_mul_of_pos_right hb (width_pos n)
    _ = 3 * width n / 5 := by ring

theorem four_interval_regression :
    pairing (loadError (n := 0) (width 0)) errorPattern = 15 ∧
      pairing (loadError (n := 0) (width 0)) (integratedBoundaryGradient 0) = -1 ∧
      endLayerNormSq 0 = 20 / 3 ∧ lowerBoundSq 0 = 3 / 20 := by
  rw [strong_error_sq, boundary_probe_work, layer_norm_sq, free_trace_lower_bound]
  norm_num [width]

end

end Max.TransferAlias

/-- info: 'Max.TransferAlias.longitudinal_L2_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TransferAlias.longitudinal_L2_bound

/-- info: 'Max.TransferAlias.longitudinal_attains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TransferAlias.longitudinal_attains

/-- info: 'Max.TransferAlias.four_interval_regression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TransferAlias.four_interval_regression

/-- info: 'Max.TransferAlias.no_uniform_first_order_free_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TransferAlias.no_uniform_first_order_free_trace
