import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormSlice
import Mathlib.Combinatorics.Nullstellensatz

/-! # A finite menu of real planes for squarefree ternary forms

Each of two slope coordinates is chosen from any set with more than d
elements. Each of two offset coordinates is chosen from any set with
more than 2d²+1 elements. The bound comes from the degree of the
Sylvester determinant in the offset coordinates.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormGrid

open MvPolynomial Finset BranchFormGaussian BranchFormShift BranchFormShear BranchFormSlice

set_option autoImplicit false
noncomputable section

abbrev Bi := Poly (Fin 2)

variable {P : Form} {d : ℕ} {a : Two}

theorem coeff_le (h : P.IsHomogeneous d) (i : ℕ) :
    (((finSuccEquiv ℝ 2) P).coeff i).totalDegree ≤ d := by
  by_cases e : ((finSuccEquiv ℝ 2) P).coeff i = 0
  · simp [e]
  exact (Nat.le_add_right _ i).trans
    ((totalDegree_coeff_finSuccEquiv_add_le P i e).trans h.totalDegree_le)

def initial (P : Form) := (finSuccEquiv ℝ 2 P).eval 1

theorem initial_degree (h : P.IsHomogeneous d) : (initial P).totalDegree ≤ d := by
  rw [initial,Polynomial.eval_eq_sum,Polynomial.sum_def]
  simp only [one_pow,mul_one]
  exact deg_sum _ _ fun i _ => coeff_le h i

theorem initial_value (P : Form) (a : Two) :
    eval a (initial P) = eval (Fin.cons 1 a) P := by
  rw [initial,eval_eq_eval_mv_eval',Polynomial.eval_map]
  simpa only [map_one] using
    (Polynomial.eval₂_at_apply (p := finSuccEquiv ℝ 2 P) (eval a) 1).symm

theorem det_degree {n : ℕ} (M : Matrix (Fin n) (Fin n) Bi)
    (h : ∀ i j, (M i j).totalDegree ≤ d) : M.det.totalDegree ≤ n*d := by
  rw [Matrix.det_apply]
  apply deg_sum
  intro s _
  rw [Units.smul_def]
  apply (totalDegree_smul_le ..).trans
  apply (totalDegree_finsetProd ..).trans
  simpa using (sum_le_sum (s := univ) (fun i _ => h (s i) i))

private theorem derivative_le (f : Polynomial Bi) (h : ∀ i, (f.coeff i).totalDegree ≤ d)
    (i : ℕ) : ((Polynomial.derivative f).coeff i).totalDegree ≤ d := by
  rw [Polynomial.coeff_derivative,show (↑i+1 : Bi) = C ((i:ℝ)+1) by simp]
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,add_zero]
  exact h _

theorem test_degree (h : P.IsHomogeneous d) (good : eval (Fin.cons 1 a) P ≠ 0) :
    (test P a).totalDegree ≤ 2*d^2+1 := by
  have deg := BranchFormSlice.degree h good
  have cf (i : ℕ) : ((vertical P a).coeff i).totalDegree ≤ d :=
    coeff_le (homogeneous a h) i
  have der := derivative_le _ cf
  unfold test BranchFormFraction.disc Polynomial.resultant
  refine (totalDegree_mul ..).trans ((Nat.add_le_add
    ((totalDegree_mul ..).trans (Nat.add_le_add (totalDegree_X _).le (cf _)))
    (det_degree (d := d) _ ?_)).trans ?_)
  · intro i j
    induction j using Fin.addCases <;> simp only [Polynomial.sylvester,Matrix.of_apply,
      Fin.addCases_left,Fin.addCases_right] <;> split
    · exact der _
    · simp
    · exact cf _
    · simp
  rw [Polynomial.natDegree_derivative,deg]
  by_cases z : d = 0
  · simp [z]
  have e : d - 1 + 1 = d := by omega
  nlinarith

theorem hit {F : Bi} (nz : F ≠ 0) {S : Finset ℝ} (cost : F.totalDegree < S.card) :
    ∃ b : Two, (∀ i, b i ∈ S) ∧ eval b F ≠ 0 := by
  by_contra! all
  exact nz (eq_zero_of_eval_zero_at_prod_finset _ (fun _ => S)
    (fun i => (degreeOf_le_totalDegree F i).trans_lt cost) all)

theorem choose (h : P.IsHomogeneous d) (sf : Squarefree P) {S U : Finset ℝ}
    (hs : d < S.card) (hu : 2*d^2+1 < U.card) :
    ∃ a b : Two, (∀ i, a i ∈ S) ∧ (∀ i, b i ∈ U) ∧ eval (Fin.cons 1 a) P ≠ 0 ∧
      b 0 ≠ 0 ∧ (sectionPoly P a b).natDegree = d ∧ (sectionPoly P a b).Separable := by
  have nz : initial P ≠ 0 := by
    obtain ⟨a,good⟩ := pick h sf.ne_zero
    rw [← initial_value] at good
    exact fun e => good (by rw [e,map_zero])
  obtain ⟨a,sa,good⟩ := hit nz ((initial_degree h).trans_lt hs)
  rw [initial_value] at good
  obtain ⟨b,ub,ok⟩ := hit (valid a sf) ((test_degree h good).trans_lt hu)
  exact ⟨a,b,sa,ub,good,qualify h good ok⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormGrid
