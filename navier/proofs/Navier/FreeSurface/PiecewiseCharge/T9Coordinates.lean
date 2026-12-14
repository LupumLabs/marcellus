import Navier.FreeSurface.PiecewisePolynomialIntegral
import Mathlib.RingTheory.Polynomial.ShiftedLegendre

/-! The original T9 packet coordinates, before word decoding. All coefficients
are exact rationals. The source bridge supplies their original-word meanings.
-/

namespace Navier.FreeSurface.PiecewiseCharge

open Polynomial Finset
open Navier.Semantics.FreeSurfacePolynomialDenotation
open PiecewisePolynomial

set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section

def nodesQ32 : Fin 10 → Nat :=
  ![0, 2^20, 2^22, 2^24, 2^26, 2^32-2^26, 2^32-2^24,
    2^32-2^22, 2^32-2^20, 2^32]

def t9 : Mesh 9 where
  count_positive := by decide
  count_bounded := by decide
  nodes := nodesQ32
  first := by norm_num [nodesQ32]
  last := by norm_num [nodesQ32, Fin.last]
  increasing := by decide

/-- Mathlib uses P_j(1-2s), hence the explicit parity factor. -/
def legendre (j : Nat) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (j+1), monomial k
    (((-1 : ℚ)^j) * ((-1 : ℚ)^k * (j.choose k : ℚ) * ((j+k).choose j : ℚ)))

theorem legendre_mathlib (j : Nat) : legendre j =
    C ((-1 : ℚ)^j) * (Polynomial.shiftedLegendre j).map (Int.castRingHom ℚ) := by
  ext k
  simp only [legendre, finsetSum_coeff, coeff_C_mul, coeff_map,
    coeff_shiftedLegendre, coeff_monomial]
  by_cases h : k < j+1
  · simp [h]
  · have hj : j < k := by omega
    simp [h, Nat.choose_eq_zero_of_lt hj]

def bubble (j : Nat) : Polynomial ℚ := forwardRat (legendre j)

@[simp] theorem bubble_left (j : Nat) : (bubble j).eval 0 = 0 := by
  exact forward_left _

theorem bubble_right (j : Fin 7) : (bubble (j.val + 1)).eval 1 = 0 := by
  rw [bubble, forward_right]
  simp only [legendre, moment_sum, moment_monomial]
  fin_cases j <;> norm_num [Finset.sum_range_succ, Nat.choose]

theorem bubble_derivative (j : Nat) : (bubble j).derivative = legendre j :=
  forward_derivative _

theorem bubble_degree (j : Nat) : (bubble j).natDegree ≤ j + 1 := by
  apply (forward_degree _).trans
  apply Nat.add_le_add_right
  unfold legendre
  apply natDegree_sum_le_of_forall_le
  intro k hk
  exact (natDegree_monomial_le _).trans (by simpa using Nat.le_of_lt_succ (mem_range.mp hk))

/-- E hats and E(p-1) bubbles; endpoints are shared, never duplicated. -/
def localShape (p : Nat) (nodal : Fin 10 → ℚ) (b : Fin 9 → Fin p → ℚ)
    (e : Fin 9) : Polynomial ℚ :=
  (1-X) * C (nodal e.castSucc) + X * C (nodal e.succ) +
    ∑ j, C (b e j) * bubble (j.val + 1)

@[simp] theorem local_left (p : Nat) (nodal : Fin 10 → ℚ)
    (b : Fin 9 → Fin p → ℚ) (e : Fin 9) :
    (localShape p nodal b e).eval 0 = nodal e.castSucc := by
  simp [localShape, Polynomial.eval_finsetSum]

theorem local_right (p : Nat) (hp : p ≤ 7) (nodal : Fin 10 → ℚ)
    (b : Fin 9 → Fin p → ℚ) (e : Fin 9) :
    (localShape p nodal b e).eval 1 = nodal e.succ := by
  have zero (j : Fin p) : (bubble (j.val + 1)).eval 1 = 0 :=
    bubble_right ⟨j.val, lt_of_lt_of_le j.isLt hp⟩
  simp [localShape, Polynomial.eval_finsetSum, zero]

theorem local_join (p : Nat) (hp : p ≤ 7) (nodal : Fin 10 → ℚ)
    (b : Fin 9 → Fin p → ℚ) (e f : Fin 9) (adjacent : f.val = e.val + 1) :
    (localShape p nodal b e).eval 1 = (localShape p nodal b f).eval 0 := by
  rw [local_right p hp, local_left]
  congr 1
  exact Fin.ext adjacent.symm

theorem local_degree (p : Nat) (nodal : Fin 10 → ℚ)
    (b : Fin 9 → Fin p → ℚ) (e : Fin 9) :
    (localShape p nodal b e).natDegree ≤ p + 1 := by
  unfold localShape
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (by
        have h := natDegree_sub_le (1 : Polynomial ℚ) X
        simpa using h.trans (by simp))
    · exact natDegree_mul_le.trans (by simp)
  · apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_mul_le.trans (by simpa using bubble_degree (j.val+1))).trans
      (by omega)

abbrev Primal := Fin 54 → ℚ
abbrev Dual := Fin 72 → ℚ

def primalNode (a : Primal) (i : Fin 10) : ℚ :=
  if h : i.val = 0 then 0 else a ⟨i.val-1, by omega⟩

def primalLocal (a : Primal) : Fin 9 → Polynomial ℚ :=
  localShape 5 (primalNode a) (fun e j => a ⟨9+5*e.val+j.val, by omega⟩)

def dualNode (a : Dual) (i : Fin 10) : ℚ :=
  if h : i.val < 9 then a ⟨i.val,by omega⟩ else 0

def dualLocal (a : Dual) : Fin 9 → Polynomial ℚ :=
  localShape 7 (dualNode a) (fun e j => a ⟨9+7*e.val+j.val, by omega⟩)

theorem primal_bottom (a : Primal) : (primalLocal a 0).eval 0 = 0 := by
  simp [primalLocal, primalNode]

theorem dual_top (a : Dual) : (dualLocal a 8).eval 1 = 0 := by
  rw [dualLocal, local_right 7 (by omega)]
  norm_num [dualNode]

theorem primal_join (a : Primal) (e f : Fin 9) (adjacent : f.val=e.val+1) :
    (primalLocal a e).eval 1 = (primalLocal a f).eval 0 :=
  local_join 5 (by omega) _ _ e f adjacent

theorem dual_join (a : Dual) (e f : Fin 9) (adjacent : f.val=e.val+1) :
    (dualLocal a e).eval 1 = (dualLocal a f).eval 0 :=
  local_join 7 (by omega) _ _ e f adjacent

theorem primal_degree (a : Primal) (e : Fin 9) : (primalLocal a e).natDegree ≤ 6 :=
  local_degree 5 _ _ e

theorem dual_degree (a : Dual) (e : Fin 9) : (dualLocal a e).natDegree ≤ 8 :=
  local_degree 7 _ _ e

theorem primalLocal_add (a b : Primal) : primalLocal (a+b)=primalLocal a+primalLocal b := by
  funext e
  have nodes (i : Fin 10) : primalNode (a+b) i=primalNode a i+primalNode b i := by
    by_cases h : i.val=0 <;> simp [primalNode,h]
  simp only [primalLocal,localShape,nodes,Pi.add_apply,map_add,mul_add,add_mul,
    sum_add_distrib]
  ring

theorem primalLocal_smul (r : ℚ) (a : Primal) : primalLocal (r • a)=r • primalLocal a := by
  funext e
  have nodes (i : Fin 10) : primalNode (r • a) i=r*primalNode a i := by
    by_cases h : i.val=0 <;> simp [primalNode,h]
  simp only [primalLocal,localShape,nodes,Pi.smul_apply,smul_eq_mul,map_mul]
  simp only [Polynomial.smul_eq_C_mul,mul_add,mul_sum,mul_assoc]
  ring

theorem dualLocal_add (a b : Dual) : dualLocal (a+b)=dualLocal a+dualLocal b := by
  funext e
  have nodes (i : Fin 10) : dualNode (a+b) i=dualNode a i+dualNode b i := by
    by_cases h : i.val<9 <;> simp [dualNode,h]
  simp only [dualLocal,localShape,nodes,Pi.add_apply,map_add,mul_add,add_mul,
    sum_add_distrib]
  ring

theorem dualLocal_smul (r : ℚ) (a : Dual) : dualLocal (r • a)=r • dualLocal a := by
  funext e
  have nodes (i : Fin 10) : dualNode (r • a) i=r*dualNode a i := by
    by_cases h : i.val<9 <;> simp [dualNode,h]
  simp only [dualLocal,localShape,nodes,Pi.smul_apply,smul_eq_mul,map_mul]
  simp only [Polynomial.smul_eq_C_mul,mul_add,mul_sum,mul_assoc]
  ring

end
end Navier.FreeSurface.PiecewiseCharge
