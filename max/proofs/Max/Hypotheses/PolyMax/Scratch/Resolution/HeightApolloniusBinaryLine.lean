import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryStrong
import Max.Hypotheses.PolyMax.Cauchy.Positive

/-! # Restriction of a radial word to a line

The squared distance product of s labels on a line becomes a
univariate polynomial of degree exactly 2s. No separation or
nonvanishing at the evaluation point is needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryLine

open HeightApolloniusJet HeightApolloniusRestriction Axial Polynomial Finset

set_option autoImplicit false
noncomputable section

def e : Space := !₂[1,0,0]

theorem unit : ‖e‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg e),EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  norm_num [e,Matrix.cons_val_two]

theorem nz : e ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)

def line := point 0 e

theorem inj : Function.Injective line := point_injective 0 nz

theorem distance (t s : ℝ) : dist (line t) (line s) = |t-s| := by
  simp only [line,point,zero_add,dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,unit,mul_one]

def along : Poly →ₐ[ℝ] ℝ[X] := MvPolynomial.aeval fun i => C (e i) * X

theorem value (P : Poly) (t : ℝ) : eval t (along P) = read (line t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [along,HeightApolloniusRestriction.read]
  | add f g hf hg => simp only [map_add,eval_add,hf,hg]
  | mul_X f j hf =>
    rw [map_mul,eval_mul,hf,map_mul]
    congr 1
    simp [along,HeightApolloniusRestriction.read,line,point]
    ring

theorem degree (P : Poly) : (along P).natDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum,map_sum]
  apply natDegree_sum_le_of_forall_le
  intro s hs
  rw [along,MvPolynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one]
  simp only [Algebra.smul_def,mul_one,algebraMap_eq]
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add,Finsupp.prod]
  refine (natDegree_prod_le ..).trans (le_trans ?_ (MvPolynomial.le_totalDegree hs))
  apply Finset.sum_le_sum
  intro i _
  exact natDegree_pow_le.trans ((Nat.mul_le_mul_left _ (natDegree_mul_le.trans
    (by rw [natDegree_C,natDegree_X,zero_add]))).trans_eq (Nat.mul_one _))

variable {n : ℕ}

def radial (a : Fin n → ℝ) (s : Finset (Fin n)) := ∏ i ∈ s, (X - C (a i))^2

theorem radial_eval (a : Fin n → ℝ) (s : Finset (Fin n)) (t : ℝ) :
    eval t (radial a s) = product (line ∘ a) s (line t) := by
  simp [radial,product,distance,eval_prod,sq_abs]

theorem radial_degree (a : Fin n → ℝ) (s : Finset (Fin n)) :
    (radial a s).natDegree = 2*s.card := by
  rw [radial,natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C (a i)).pow 2)]
  simp [natDegree_pow,mul_comm]

theorem radial_ne (a : Fin n → ℝ) (s : Finset (Fin n)) : radial a s ≠ 0 :=
  (monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C (a i)).pow 2).ne_zero

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryLine
