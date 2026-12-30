import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Real.Basic

/-! # Integer polynomials and the sum of absolute coefficients

Keep the coefficient weight as a natural number. Submultiplicativity
controls all coefficients of a product without counting the possible
decompositions of its exponents.
-/

namespace Max.Hypotheses.PolyMax.Height

open Finset MvPolynomial

set_option autoImplicit false
noncomputable section

abbrev Poly (σ : Type) := MvPolynomial σ ℤ

/-- A common upper bound for the output degree and the size of the
coefficient box in the dependence argument with `m` outputs. -/
def radius (m d : ℕ) := (m*d+2)^(m*(m+1))

variable {σ : Type} {ι : Type*}

def value (p : Poly σ) (x : σ → ℝ) : ℝ := eval₂ (Int.castRingHom ℝ) x p

theorem value_eq_aeval (p : Poly σ) (x : σ → ℝ) : value p x = aeval x p := by
  rw [aeval_def,algebraMap_int_eq]; rfl

@[simp] theorem value_X (i : σ) (x : σ → ℝ) : value (X i) x = x i := by simp [value]

@[simp] theorem value_C (c : ℤ) (x : σ → ℝ) : value (C c) x = c := by
  rw [value,eval₂_C,Int.coe_castRingHom]

@[simp] theorem value_zero (x : σ → ℝ) : value 0 x = 0 := by simp [value_eq_aeval]

@[simp] theorem value_one (x : σ → ℝ) : value 1 x = 1 := by simp [value_eq_aeval]

@[simp] theorem value_neg (p : Poly σ) (x : σ → ℝ) :
    value (-p) x = -value p x := by simp only [value_eq_aeval,map_neg]

@[simp] theorem value_add (p q : Poly σ) (x : σ → ℝ) :
    value (p + q) x = value p x + value q x := by simp only [value_eq_aeval,map_add]

@[simp] theorem value_sub (p q : Poly σ) (x : σ → ℝ) :
    value (p - q) x = value p x - value q x := by simp only [value_eq_aeval,map_sub]

@[simp] theorem value_mul (p q : Poly σ) (x : σ → ℝ) :
    value (p * q) x = value p x * value q x := by simp only [value_eq_aeval,map_mul]

@[simp] theorem value_pow (p : Poly σ) (m : ℕ) (x : σ → ℝ) :
    value (p^m) x = value p x ^ m := by simp only [value_eq_aeval,map_pow]

@[simp] theorem value_sum (s : Finset ι) (p : ι → Poly σ) (x : σ → ℝ) :
    value (∑ i ∈ s, p i) x = ∑ i ∈ s, value (p i) x := by simp only [value_eq_aeval,map_sum]

@[simp] theorem value_prod (s : Finset ι) (p : ι → Poly σ) (x : σ → ℝ) :
    value (∏ i ∈ s, p i) x = ∏ i ∈ s, value (p i) x := by simp only [value_eq_aeval,map_prod]

theorem value_monomial [Fintype σ] (e : σ →₀ ℕ) (c : ℤ) (x : σ → ℝ) :
    value (monomial e c) x = c * ∏ i, x i ^ e i := by
  rw [value,eval₂_monomial,Int.coe_castRingHom,Finsupp.prod_fintype _ _ (by simp)]

def weight (p : Poly σ) : ℕ := ∑ e ∈ p.support, (p.coeff e).natAbs

theorem sum_le_weight (p : Poly σ) (s : Finset (σ →₀ ℕ)) :
    ∑ e ∈ s, (p.coeff e).natAbs ≤ weight p := by
  classical
  refine (sum_le_sum_of_subset (subset_union_left (s₁ := s) (s₂ := p.support))).trans_eq ?_
  symm
  exact sum_subset (subset_union_right) fun e _ he => by rw [notMem_support_iff.mp he]; rfl

theorem coeff_le_weight (p : Poly σ) (e : σ →₀ ℕ) : (p.coeff e).natAbs ≤ weight p := by
  simpa using sum_le_weight p {e}

@[simp] theorem weight_zero : weight (0 : Poly σ) = 0 := by simp [weight]

@[simp] theorem weight_monomial (e : σ →₀ ℕ) (c : ℤ) :
    weight (monomial e c) = c.natAbs := by
  classical
  by_cases h : c = 0
  · simp [h]
  simp [weight,support_monomial,h,coeff_monomial]

@[simp] theorem weight_X (i : σ) : weight (X i) = 1 := weight_monomial _ _

@[simp] theorem weight_C (c : ℤ) : weight (C c : Poly σ) = c.natAbs := weight_monomial _ _

@[simp] theorem weight_one : weight (1 : Poly σ) = 1 := by
  simpa using weight_C (σ := σ) 1

@[simp] theorem weight_neg (p : Poly σ) : weight (-p) = weight p := by
  have eq : (-p).support = p.support := by ext; simp [mem_support_iff]
  simp [weight,eq]

theorem weight_add_le (p q : Poly σ) : weight (p + q) ≤ weight p + weight q := by
  rw [weight]
  simp only [coeff_add]
  refine (sum_le_sum (fun _ _ => Int.natAbs_add_le _ _)).trans ?_
  rw [sum_add_distrib]
  exact Nat.add_le_add (sum_le_weight p _) (sum_le_weight q _)

theorem weight_sub_le (p q : Poly σ) : weight (p - q) ≤ weight p + weight q := by
  rw [sub_eq_add_neg]
  exact (weight_add_le _ _).trans_eq (by rw [weight_neg])

theorem weight_sum_le (s : Finset ι) (p : ι → Poly σ) :
    weight (∑ i ∈ s, p i) ≤ ∑ i ∈ s, weight (p i) := by
  rw [weight]
  simp only [coeff_sum]
  refine (sum_le_sum (fun _ _ => Int.natAbs_sum_le _ _)).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun i _ => sum_le_weight (p i) _

theorem weight_mul_le (p q : Poly σ) : weight (p * q) ≤ weight p * weight q := by
  conv_lhs => rw [p.as_sum,q.as_sum,sum_mul]
  refine (weight_sum_le _ _).trans ?_
  conv_rhs => rw [weight,sum_mul]
  refine sum_le_sum fun e _ => ?_
  rw [mul_sum]
  conv_rhs => rw [weight,mul_sum]
  refine (weight_sum_le _ _).trans ?_
  exact sum_le_sum fun _ _ => by rw [monomial_mul,weight_monomial,Int.natAbs_mul]

theorem weight_pow_le (p : Poly σ) (m : ℕ) : weight (p ^ m) ≤ weight p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,pow_succ]
    exact (weight_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

theorem weight_prod_le (s : Finset ι) (p : ι → Poly σ) :
    weight (∏ i ∈ s, p i) ≤ ∏ i ∈ s, weight (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (weight_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

end
end Max.Hypotheses.PolyMax.Height
