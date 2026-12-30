import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Gaussian moments of multivariate polynomials

The univariate recurrence gives a linear functional over the reals
with the integration-by-parts identity. For the Gaussian pairing the
operator N = Euler − Laplacian is symmetric. These are purely algebraic
identities, independent of the number of variables.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormGaussian

open MvPolynomial Finset

set_option autoImplicit false
noncomputable section

abbrev Poly (σ : Type) := MvPolynomial σ ℝ

def moment : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n + 2 => (n+1 : ℝ) * moment n

theorem step (n : ℕ) : moment (n+1) = (n:ℝ) * moment (n-1) := by
  cases n with
  | zero => simp [moment]
  | succ n => simp [moment]

variable {σ : Type} [Fintype σ]

def weight (s : σ →₀ ℕ) : ℝ := ∏ i, moment (s i)

def avg : Poly σ →ₗ[ℝ] ℝ := Finsupp.lift ℝ ℝ (σ →₀ ℕ) weight

theorem term (s : σ →₀ ℕ) (a : ℝ) : avg (monomial s a) = a * weight s := by
  exact (Finsupp.lift_apply ℝ ℝ _ weight (monomial s a)).trans
    (sum_monomial_eq (b := fun j r => r • weight j) (by simp))

theorem constant (a : ℝ) : avg (C a : Poly σ) = a := by
  rw [C_apply,term]
  simp [weight,moment]

private theorem ratio (i : σ) (s : σ →₀ ℕ) :
    weight (s + Finsupp.single i 1) = (s i:ℝ) * weight (s - Finsupp.single i 1) := by
  classical
  unfold weight
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ _ (mem_univ i)]
  simp only [Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_eq_same,step,mul_assoc]
  congr 1
  congr 1
  apply prod_congr rfl
  intro j hj
  simp [Finsupp.single_eq_of_ne (mem_erase.mp hj).1]

theorem parts (i : σ) (P : Poly σ) : avg (P * X i) = avg (pderiv i P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [← pow_one (X i : Poly σ),← monomial_add_single,pderiv_monomial,term,term,ratio,mul_assoc]
  | add P Q h k => rw [add_mul,map_add,h,k,map_add,map_add]

def lap (P : Poly σ) := ∑ i, pderiv i (pderiv i P)

def Harmonic (P : Poly σ) : Prop := lap P = 0

def number (P : Poly σ) := (∑ i, X i * pderiv i P) - lap P

def shift (d : ℕ) (P : Poly σ) := (d:ℝ) • P - number P

theorem gradient (P Q : Poly σ) :
    avg (P * number Q) = ∑ i, avg (pderiv i P * pderiv i Q) := by
  rw [number,lap,mul_sub,mul_sum,mul_sum,map_sub,map_sum,map_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm (X i),← mul_assoc,parts,pderiv_mul,map_add,add_sub_cancel_right]

theorem pair (d : ℕ) (P Q : Poly σ) :
    avg (P * shift d Q) = d * avg (P * Q) - ∑ i, avg (pderiv i P * pderiv i Q) := by
  rw [shift,mul_sub,mul_smul_comm,map_sub,map_smul,smul_eq_mul,gradient]

theorem symmetric (d : ℕ) (P Q : Poly σ) :
    avg (P * shift d Q) = avg (Q * shift d P) := by
  rw [pair,pair,mul_comm P Q]
  simp_rw [mul_comm (pderiv _ P)]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormGaussian
