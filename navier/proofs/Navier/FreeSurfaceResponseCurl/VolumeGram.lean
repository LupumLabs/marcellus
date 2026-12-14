import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Exact tensor integration of signed samples on the unit depth–time slab.
The entries of each Gram matrix are obtained by multiplying the Lagrange
polynomials and using the unit-interval monomial moments. -/

namespace Navier.FreeSurfaceResponseCurl.VolumeGram

open Polynomial
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def depthNode : Fin 10 → ℚ := ![0, 1 / 16, 1 / 8, 1 / 4, 3 / 8, 1 / 2, 5 / 8, 3 / 4, 7 / 8, 1]

def timeNode : Fin 3 → ℚ := ![0, 1 / 2, 1]

theorem depthNode_injective : Function.Injective depthNode := by
  intro i j equal
  fin_cases i <;> fin_cases j
  all_goals first | rfl | norm_num [depthNode] at equal

theorem timeNode_injective : Function.Injective timeNode := by
  intro i j equal
  fin_cases i <;> fin_cases j
  all_goals first | rfl | norm_num [timeNode] at equal

/-- The product of the factors \((X-x_j)/(x_i-x_j)\) for all \(j\ne i\). -/
def basis {n : ℕ} (node : Fin n → ℚ) (i : Fin n) : Polynomial ℚ :=
  Lagrange.basis Finset.univ node i

theorem basis_coeff_eq_numerator {n : ℕ} (node : Fin n → ℚ) (i : Fin n) (p : ℕ) :
    (basis node i).coeff p =
      (∏ j ∈ Finset.univ.erase i, (X - C (node j))).coeff p /
        (∏ j ∈ Finset.univ.erase i, (node i - node j)) := by
  rw [basis, Lagrange.basis]
  simp only [Lagrange.basisDivisor, Finset.prod_mul_distrib, ← map_prod,
    ← Finset.prod_inv_distrib, coeff_C_mul, div_eq_mul_inv]
  exact mul_comm _ _

def realBasis {n : ℕ} (node : Fin n → ℚ) (i : Fin n) : Polynomial ℝ :=
  (basis node i).map (algebraMap ℚ ℝ)

private theorem realBasis_eq {n : ℕ} (node : Fin n → ℚ) (i : Fin n) :
    realBasis node i = Lagrange.basis Finset.univ (fun j => (node j : ℝ)) i := by
  rw [realBasis, basis, Lagrange.basis, Lagrange.basis, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Lagrange.basisDivisor]

private theorem realNode_injOn {n : ℕ} {node : Fin n → ℚ} (hn : Function.Injective node) :
    Set.InjOn (fun j => (node j : ℝ)) (Finset.univ : Finset (Fin n)) := by
  intro i _ j _ equal
  change (node i : ℝ) = (node j : ℝ) at equal
  exact hn (by exact_mod_cast equal)

private theorem eval_basis_at_node {n : ℕ} {node : Fin n → ℚ} (hn : Function.Injective node)
    (i k : Fin n) : (realBasis node i).eval (node k : ℝ) = if i = k then 1 else 0 := by
  rw [realBasis_eq]
  by_cases h : i = k
  · subst k
    rw [if_pos rfl, Lagrange.eval_basis_self (realNode_injOn hn) (Finset.mem_univ i)]
  · rw [if_neg h]
    exact Lagrange.eval_basis_of_ne (v := fun j => (node j : ℝ)) h (Finset.mem_univ k)

private theorem eval_eq_sum {n : ℕ} {node : Fin n → ℚ} (hn : Function.Injective node)
    (p : Polynomial ℝ) (hp : p.natDegree < n) (x : ℝ) :
    p.eval x = ∑ i, p.eval (node i : ℝ) * (realBasis node i).eval x := by
  have degree : p.degree < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact p.degree_le_natDegree.trans_lt (by exact_mod_cast hp)
  have h := congrArg (Polynomial.eval x) (Lagrange.eq_interpolate (realNode_injOn hn) degree)
  simpa only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, realBasis_eq] using h

/-- Interpolate the signed data with the tensor Lagrange basis. Depth is the first index. -/
def interpolate (g : Fin 10 → Fin 3 → ℚ) (r theta : ℝ) : ℝ :=
  ∑ u : Fin 10 × Fin 3, (g u.1 u.2 : ℝ) *
    (realBasis depthNode u.1).eval r * (realBasis timeNode u.2).eval theta

theorem interpolate_at_node (g : Fin 10 → Fin 3 → ℚ) (i : Fin 10) (j : Fin 3) :
    interpolate g (depthNode i : ℝ) (timeNode j : ℝ) = (g i j : ℝ) := by
  rw [interpolate, Fintype.sum_prod_type]
  simp [eval_basis_at_node depthNode_injective, eval_basis_at_node timeNode_injective,
    Finset.sum_ite_eq', mul_ite]

/-- Separate degree bounds identify the full field from the thirty signed samples. -/
theorem interpolate_eq (g : Fin 10 → Fin 3 → ℚ) (f : ℝ → ℝ → ℝ)
    (depthPolynomial : ∀ theta, ∃ p : Polynomial ℝ, p.natDegree ≤ 9 ∧ ∀ r, p.eval r = f r theta)
    (timePolynomial : ∀ r, ∃ p : Polynomial ℝ, p.natDegree ≤ 2 ∧ ∀ theta, p.eval theta = f r theta)
    (nodes : ∀ i j, (g i j : ℝ) = f (depthNode i : ℝ) (timeNode j : ℝ))
    (r theta : ℝ) : interpolate g r theta = f r theta := by
  obtain ⟨p, hp, value⟩ := depthPolynomial theta
  rw [← value r, eval_eq_sum depthNode_injective p (by omega), interpolate, Fintype.sum_prod_type]
  simp only [value]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨q, hq, value⟩ := timePolynomial (depthNode i : ℝ)
  rw [← value theta, eval_eq_sum timeNode_injective q (by omega), Finset.sum_mul]
  simp only [value, ← nodes]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Finite monomial formula for one Gram entry. -/
def gram {n : ℕ} (node : Fin n → ℚ) (i k : Fin n) : ℚ :=
  ∑ p : Fin n, ∑ q : Fin n,
    (basis node i).coeff p.val * (basis node k).coeff q.val / (p.val + q.val + 1 : ℚ)

def depthGram (i k : Fin 10) : ℚ := gram depthNode i k

def timeGram (j l : Fin 3) : ℚ := gram timeNode j l

private theorem basis_natDegree_lt {n : ℕ} {node : Fin n → ℚ} (hn : Function.Injective node)
    (i : Fin n) : (basis node i).natDegree < n := by
  rw [basis, Lagrange.natDegree_basis hn.injOn (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  have := i.isLt
  omega

private theorem eval_realBasis {n : ℕ} {node : Fin n → ℚ} (hn : Function.Injective node)
    (i : Fin n) (x : ℝ) :
    (realBasis node i).eval x = ∑ p : Fin n, ((basis node i).coeff p.val : ℝ) * x ^ p.val := by
  have degree : (realBasis node i).natDegree < n := by
    rw [realBasis, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
    exact basis_natDegree_lt hn i
  rw [Polynomial.eval_eq_sum_range' degree, ← Fin.sum_univ_eq_sum_range]
  simp [realBasis, Polynomial.coeff_map]

private theorem integral_two_sums {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ → ℝ → ℝ)
    (hf : ∀ i j, Continuous (f i j)) :
    (∫ x in (0 : ℝ)..1, ∑ i, ∑ j, f i j x) =
      ∑ i, ∑ j, ∫ x in (0 : ℝ)..1, f i j x := by
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact intervalIntegral.integral_finsetSum (fun j _ => (hf i j).intervalIntegrable _ _)
  · intro i _
    exact (continuous_finsetSum _ (fun j _ => hf i j)).intervalIntegrable _ _

private theorem integral_monomial_product (a b : ℝ) (p q : ℕ) :
    (∫ x in (0 : ℝ)..1, (a * x ^ p) * (b * x ^ q)) = a * b / (p + q + 1 : ℝ) := by
  have product : (fun x : ℝ => (a * x ^ p) * (b * x ^ q)) =
      fun x => (a * b) * x ^ (p + q) := by
    funext x
    rw [pow_add]
    ring
  rw [product, intervalIntegral.integral_const_mul, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add]
  ring

theorem gram_eq_integral {n : ℕ} {node : Fin n → ℚ} (hn : Function.Injective node)
    (i k : Fin n) :
    (gram node i k : ℝ) = ∫ x in (0 : ℝ)..1, (realBasis node i).eval x * (realBasis node k).eval x := by
  simp_rw [eval_realBasis hn, Finset.sum_mul, Finset.mul_sum]
  rw [integral_two_sums]
  · simp only [gram, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_one, integral_monomial_product]
  · intro p q
    exact ((continuous_id.pow p.val).const_mul _).mul ((continuous_id.pow q.val).const_mul _)

/-- Ordered pairs of signed samples contracted with the depth and time Gram matrices. -/
def energy (g : Fin 10 → Fin 3 → ℚ) : ℚ :=
  ∑ u : Fin 10 × Fin 3, ∑ v : Fin 10 × Fin 3,
    g u.1 u.2 * g v.1 v.2 * depthGram u.1 v.1 * timeGram u.2 v.2

theorem energy_eq_interpolate (g : Fin 10 → Fin 3 → ℚ) :
    (energy g : ℝ) = ∫ theta in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, interpolate g r theta ^ 2 := by
  let depth (i : Fin 10) (r : ℝ) := (realBasis depthNode i).eval r
  let time (j : Fin 3) (theta : ℝ) := (realBasis timeNode j).eval theta
  let nodal (u : Fin 10 × Fin 3) := (g u.1 u.2 : ℝ)
  have depth_continuous (i : Fin 10) : Continuous (depth i) := Polynomial.continuous _
  have time_continuous (j : Fin 3) : Continuous (time j) := Polynomial.continuous _
  have inner (theta : ℝ) :
      (∫ r in (0 : ℝ)..1, interpolate g r theta ^ 2) =
        ∑ u : Fin 10 × Fin 3, ∑ v : Fin 10 × Fin 3,
          (nodal u * nodal v * (depthGram u.1 v.1 : ℝ)) * (time u.2 theta * time v.2 theta) := by
    have expand (r : ℝ) : interpolate g r theta ^ 2 =
        ∑ u : Fin 10 × Fin 3, ∑ v : Fin 10 × Fin 3,
          (nodal u * nodal v * (time u.2 theta * time v.2 theta)) * (depth u.1 r * depth v.1 r) := by
      simp only [pow_two, interpolate, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      dsimp only [nodal, depth, time]
      ring
    simp_rw [expand]
    rw [integral_two_sums]
    · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [intervalIntegral.integral_const_mul, depthGram, gram_eq_integral depthNode_injective]
      dsimp only [depth]
      ring
    · intro u v
      exact ((depth_continuous u.1).mul (depth_continuous v.1)).const_mul _
  simp_rw [inner]
  rw [integral_two_sums]
  · simp only [energy, Rat.cast_sum, Rat.cast_mul]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [intervalIntegral.integral_const_mul, timeGram, gram_eq_integral timeNode_injective]
  · intro u v
    exact ((time_continuous u.2).mul (time_continuous v.2)).const_mul _

/-- The contraction is the continuous squared norm on the entire normalized slab. -/
theorem energy_eq_integral (g : Fin 10 → Fin 3 → ℚ) (f : ℝ → ℝ → ℝ)
    (depthPolynomial : ∀ theta, ∃ p : Polynomial ℝ, p.natDegree ≤ 9 ∧ ∀ r, p.eval r = f r theta)
    (timePolynomial : ∀ r, ∃ p : Polynomial ℝ, p.natDegree ≤ 2 ∧ ∀ theta, p.eval theta = f r theta)
    (nodes : ∀ i j, (g i j : ℝ) = f (depthNode i : ℝ) (timeNode j : ℝ)) :
    (energy g : ℝ) = ∫ theta in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, f r theta ^ 2 := by
  rw [energy_eq_interpolate]
  simp_rw [interpolate_eq g f depthPolynomial timePolynomial nodes]

theorem energy_nonnegative (g : Fin 10 → Fin 3 → ℚ) : 0 ≤ energy g := by
  have h : (0 : ℝ) ≤ (energy g : ℝ) := by
    rw [energy_eq_interpolate]
    exact intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  exact_mod_cast h

end

end Navier.FreeSurfaceResponseCurl.VolumeGram
