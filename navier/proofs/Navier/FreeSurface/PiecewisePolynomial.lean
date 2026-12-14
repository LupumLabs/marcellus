import Navier.Semantics.FreeSurfacePolynomialDenotation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Piecewise

/-! Exact local algebra for the bounded Q32 mesh and shared-node bubble packet.

Coefficients here are rational denotations of admitted words. No native decoder,
admission routine, bounded arithmetic result, or continuum residual is qualified
by this module. Coordinates are normalized depth r, not physical height z.
-/

namespace Navier.FreeSurface.PiecewisePolynomial

open Polynomial Finset
open Navier.Semantics.FreeSurfacePolynomial
open Navier.Semantics.FreeSurfacePolynomialDenotation

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

/-- Low-to-high monomial coefficients. -/
def dense {n : Nat} (a : Fin n → ℚ) : Polynomial ℚ :=
  ∑ i, monomial i.val (a i)

theorem moment_sum {ι : Type} (s : Finset ι) (f : ι → Polynomial ℚ) :
    moment (∑ i ∈ s, f i) = ∑ i ∈ s, moment (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [moment_zero]
  | @insert i s hi ih => simp only [sum_insert hi, moment_add, ih]

theorem dense_moment {n : Nat} (a : Fin n → ℚ) :
    moment (dense a) = ∑ i, a i / (i.val + 1 : ℚ) := by
  simp only [dense, moment_sum, moment_monomial]

theorem dense_product_moment {n m : Nat} (a : Fin n → ℚ) (b : Fin m → ℚ) :
    moment (dense a * dense b) =
      ∑ i, ∑ j, a i * b j / (i.val + j.val + 1 : ℚ) := by
  simp only [dense, sum_mul, mul_sum, moment_sum, monomial_mul_monomial,
    moment_monomial, Nat.cast_add]
  rw [sum_comm]

theorem dense_weighted_moment {n : Nat} (a : Fin n → ℚ) (k : Nat) :
    moment (dense a * X ^ k) = ∑ i, a i / (i.val + k + 1 : ℚ) := by
  simp only [dense, sum_mul, moment_sum, monomial_mul_X_pow, moment_monomial,
    Nat.cast_add]

/-- The shared nodal values are stored once; all bubbles vanish at both ends. -/
def localPolynomial {n : Nat} (left right : ℚ) (bubble : Fin n → ℚ) : Polynomial ℚ :=
  (1 - X) * C left + X * C right + X * (1 - X) * dense bubble

theorem local_expansion {n : Nat} (left right : ℚ) (bubble : Fin n → ℚ) :
    localPolynomial left right bubble = C left + C (right - left) * X +
      ∑ i, (monomial (i.val + 1) (bubble i) - monomial (i.val + 2) (bubble i)) := by
  have bubbles : X * (1 - X) * dense bubble =
      ∑ i, (monomial (i.val + 1) (bubble i) - monomial (i.val + 2) (bubble i)) := by
    rw [dense, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sub, mul_one, sub_mul, X_mul_monomial]
    rw [← pow_two, X_pow_mul_monomial]
  rw [localPolynomial, bubbles, map_sub]
  ring

@[simp] theorem local_left {n : Nat} (left right : ℚ) (bubble : Fin n → ℚ) :
    (localPolynomial left right bubble).eval 0 = left := by simp [localPolynomial]

@[simp] theorem local_right {n : Nat} (left right : ℚ) (bubble : Fin n → ℚ) :
    (localPolynomial left right bubble).eval 1 = right := by simp [localPolynomial]

theorem local_moment {n : Nat} (left right : ℚ) (bubble : Fin n → ℚ) :
    moment (localPolynomial left right bubble) = (left + right) / 2 +
      ∑ i, bubble i / ((i.val + 2 : ℚ) * (i.val + 3 : ℚ)) := by
  rw [local_expansion, moment_add, moment_add, moment_C, moment_sum]
  have linear : moment (C (right - left) * X) = (right - left) / 2 := by
    rw [C_mul_X_eq_monomial, moment_monomial]
    norm_num
  rw [linear]
  have term : ∀ i : Fin n,
      moment (monomial (i.val + 1) (bubble i) - monomial (i.val + 2) (bubble i)) =
        bubble i / ((i.val + 2 : ℚ) * (i.val + 3 : ℚ)) := by
    intro i
    rw [moment_sub, moment_monomial, moment_monomial]
    push_cast
    field_simp
    ring
  simp_rw [term]
  ring

theorem local_degree {n : Nat} (left right : ℚ) (bubble : Fin n → ℚ) :
    (localPolynomial left right bubble).natDegree ≤ n + 1 := by
  rw [local_expansion]
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    apply max_le
    · simp
    · exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by omega))
  · apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_monomial_le _).trans (by omega))
      ((natDegree_monomial_le _).trans (by omega))

theorem forward_derivative (p : Polynomial ℚ) : (forwardRat p).derivative = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [forwardRat_add, derivative_add, hp, hq]
  | monomial n a =>
    rw [forwardRat_monomial, derivative_monomial_succ]
    congr 1
    have hn : (n : ℚ) + 1 ≠ 0 := by positivity
    exact div_mul_cancel₀ a hn

@[simp] theorem forward_left (p : Polynomial ℚ) : (forwardRat p).eval 0 = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [forwardRat_add, eval_add, hp, hq, add_zero]
  | monomial n a => simp [forwardRat_monomial]

theorem forward_right (p : Polynomial ℚ) : (forwardRat p).eval 1 = moment p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [forwardRat_add, eval_add, moment_add, hp, hq]
  | monomial n a => simp [forwardRat_monomial, moment_monomial]

theorem forward_degree (p : Polynomial ℚ) : (forwardRat p).natDegree ≤ p.natDegree + 1 := by
  rw [forwardRat, Polynomial.sum_def]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_monomial_le _).trans (Nat.add_le_add_right (le_natDegree_of_mem_supp i hi) 1)

/-- A local primitive with an inherited, not independently admitted, left value. -/
def primitive (width initial : ℚ) (p : Polynomial ℚ) : Polynomial ℚ :=
  C initial + C width * forwardRat p

@[simp] theorem primitive_left (width initial : ℚ) (p : Polynomial ℚ) :
    (primitive width initial p).eval 0 = initial := by simp [primitive]

theorem primitive_right (width initial : ℚ) (p : Polynomial ℚ) :
    (primitive width initial p).eval 1 = initial + width * moment p := by
  simp [primitive, forward_right]

theorem primitive_derivative (width initial : ℚ) (p : Polynomial ℚ) :
    (primitive width initial p).derivative = C width * p := by
  simp [primitive, derivative_mul, forward_derivative]

theorem primitive_degree (width initial : ℚ) (p : Polynomial ℚ) :
    (primitive width initial p).natDegree ≤ p.natDegree + 1 := by
  apply (natDegree_add_le _ _).trans
  apply max_le
  · simp
  · exact natDegree_mul_le.trans (by simpa using forward_degree p)

/-- The exact prefix, excluding element k, supplies every primitive constant. -/
def cumulative {n : Nat} (increments : Fin n → ℚ) (k : Nat) : ℚ :=
  ∑ i, if i.val < k then increments i else 0

@[simp] theorem prefix_zero {n : Nat} (increments : Fin n → ℚ) : cumulative increments 0 = 0 := by
  simp [cumulative]

theorem prefix_step {n : Nat} (increments : Fin n → ℚ) (i : Fin n) :
    cumulative increments (i.val + 1) = cumulative increments i.val + increments i := by
  classical
  have split (j : Fin n) :
      (if j.val < i.val + 1 then increments j else 0) =
        (if j.val < i.val then increments j else 0) + if j = i then increments i else 0 := by
    by_cases same : j = i
    · simp [same]
    · have ne : j.val ≠ i.val := fun h => same (Fin.ext h)
      by_cases before : j.val < i.val <;> simp [same, before, show (j.val < i.val + 1) ↔ j.val < i.val by omega]
  simp only [cumulative, split, sum_add_distrib]
  simp

structure Mesh (n : Nat) where
  count_positive : 0 < n
  count_bounded : n ≤ 15
  nodes : Fin (n + 1) → Nat
  first : nodes 0 = 0
  last : nodes (Fin.last n) = 2 ^ 32
  increasing : StrictMono nodes

def Mesh.node {n : Nat} (mesh : Mesh n) (i : Fin (n + 1)) : ℚ :=
  (mesh.nodes i : ℚ) / 2 ^ 32

def Mesh.left {n : Nat} (mesh : Mesh n) (i : Fin n) : ℚ := mesh.node i.castSucc
def Mesh.right {n : Nat} (mesh : Mesh n) (i : Fin n) : ℚ := mesh.node i.succ
def Mesh.width {n : Nat} (mesh : Mesh n) (i : Fin n) : ℚ := mesh.right i - mesh.left i

@[simp] theorem Mesh.first_node {n : Nat} (mesh : Mesh n) : mesh.node 0 = 0 := by
  simp [Mesh.node, mesh.first]

@[simp] theorem Mesh.last_node {n : Nat} (mesh : Mesh n) : mesh.node (Fin.last n) = 1 := by
  norm_num [Mesh.node, mesh.last]

theorem Mesh.width_positive {n : Nat} (mesh : Mesh n) (i : Fin n) : 0 < mesh.width i := by
  have h : mesh.nodes i.castSucc < mesh.nodes i.succ := mesh.increasing (by simp)
  have hq : (mesh.nodes i.castSucc : ℚ) < (mesh.nodes i.succ : ℚ) := by exact_mod_cast h
  dsimp [Mesh.width, Mesh.right, Mesh.left, Mesh.node]
  exact sub_pos.mpr ((div_lt_div_iff_of_pos_right (by norm_num)).mpr hq)

structure Field (n degree : Nat) where
  mesh : Mesh n
  degree_min : 2 ≤ degree
  degree_max : degree ≤ 8
  nodal : Fin (n + 1) → ℚ
  bubble : Fin n → Fin (degree - 1) → ℚ

def Field.polynomial {n degree : Nat} (field : Field n degree) (i : Fin n) : Polynomial ℚ :=
  localPolynomial (field.nodal i.castSucc) (field.nodal i.succ) (field.bubble i)

def Field.BottomZero {n degree : Nat} (field : Field n degree) : Prop := field.nodal 0 = 0

theorem Field.degree_bound {n degree : Nat} (field : Field n degree) (i : Fin n) :
    (field.polynomial i).natDegree ≤ degree := by
  exact (local_degree _ _ _).trans (by have h := field.degree_min; omega)

theorem Field.primitive_degree_bound {n degree : Nat} (field : Field n degree)
    (i : Fin n) (initial : ℚ) :
    (primitive (field.mesh.width i) initial (field.polynomial i)).natDegree ≤ degree + 1 :=
  (primitive_degree _ _ _).trans (Nat.add_le_add_right (field.degree_bound i) 1)

def Field.increment {n degree : Nat} (field : Field n degree) (i : Fin n) : ℚ :=
  field.mesh.width i * moment (field.polynomial i)

def Field.integrated {n degree : Nat} (field : Field n degree) (i : Fin n) : Polynomial ℚ :=
  primitive (field.mesh.width i) (cumulative field.increment i.val) (field.polynomial i)

theorem Field.integrated_left {n degree : Nat} (field : Field n degree) (i : Fin n) :
    (field.integrated i).eval 0 = cumulative field.increment i.val := by
  simp [Field.integrated]

theorem Field.integrated_right {n degree : Nat} (field : Field n degree) (i : Fin n) :
    (field.integrated i).eval 1 = cumulative field.increment (i.val + 1) := by
  rw [Field.integrated, primitive_right, prefix_step]
  rfl

theorem Field.integrated_starts_zero {n degree : Nat} (field : Field n degree) :
    (field.integrated ⟨0, field.mesh.count_positive⟩).eval 0 = 0 := by
  rw [field.integrated_left]
  exact prefix_zero _

/-- Adjacent elements inherit the same value, rather than two rounded copies. -/
theorem Field.integrated_join {n degree : Nat} (field : Field n degree)
    (i j : Fin n) (adjacent : j.val = i.val + 1) :
    (field.integrated i).eval 1 = (field.integrated j).eval 0 := by
  rw [field.integrated_right, field.integrated_left, adjacent]

theorem Field.nodal_join {n degree : Nat} (field : Field n degree)
    (i j : Fin n) (adjacent : j.val = i.val + 1) :
    (field.polynomial i).eval 1 = (field.polynomial j).eval 0 := by
  simp only [Field.polynomial, local_left, local_right]
  congr 1
  exact Fin.ext adjacent.symm

theorem Field.integrated_normalized_derivative {n degree : Nat} (field : Field n degree)
    (i : Fin n) (s : ℚ) :
    (field.integrated i).derivative.eval s / field.mesh.width i =
      (field.polynomial i).eval s := by
  rw [Field.integrated, primitive_derivative, eval_mul, eval_C]
  exact mul_div_cancel_left₀ _ (ne_of_gt (field.mesh.width_positive i))

theorem Field.integrated_derivative_join {n degree : Nat} (field : Field n degree)
    (i j : Fin n) (adjacent : j.val = i.val + 1) :
    (field.integrated i).derivative.eval 1 / field.mesh.width i =
      (field.integrated j).derivative.eval 0 / field.mesh.width j := by
  rw [field.integrated_normalized_derivative, field.integrated_normalized_derivative]
  exact field.nodal_join i j adjacent

theorem Field.integrated_bottom_slope {n degree : Nat} (field : Field n degree)
    (bottom : field.BottomZero) :
    (field.integrated ⟨0, field.mesh.count_positive⟩).derivative.eval 0 /
      field.mesh.width ⟨0, field.mesh.count_positive⟩ = 0 := by
  rw [field.integrated_normalized_derivative]
  simpa [Field.polynomial, Field.BottomZero] using bottom

end
end Navier.FreeSurface.PiecewisePolynomial
