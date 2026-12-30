import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormGaussian
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-! # The sum of the absolute values of the coefficients

This size is submultiplicative. Retaining only a largest coefficient
loses at most (d+1)^n on forms of degree at most d in n variables.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormMass

open MvPolynomial Finset BranchFormGaussian

set_option autoImplicit false
noncomputable section

variable {σ ι : Type}

def size (P : Poly σ) : ℝ := ∑ s ∈ P.support, |coeff s P|

theorem nonneg (P : Poly σ) : 0 ≤ size P := sum_nonneg fun _ _ => abs_nonneg _

theorem positive {P : Poly σ} (nz : P ≠ 0) : 0 < size P := by
  obtain ⟨s,ne⟩ := exists_coeff_ne_zero nz
  exact (abs_pos.mpr ne).trans_le (single_le_sum (f := fun t => |coeff t P|)
    (fun _ _ => abs_nonneg _) (mem_support_iff.mpr ne))

theorem expand (P : Poly σ) (S : Finset (σ →₀ ℕ)) (h : P.support ⊆ S) :
    size P = ∑ t ∈ S, |coeff t P| := by
  refine sum_subset h fun t _ ht => ?_
  rw [notMem_support_iff.mp ht,abs_zero]

theorem sub (P Q : Poly σ) : size (P-Q) ≤ size P + size Q := by
  classical
  let S := P.support ∪ Q.support
  have both : (P-Q).support ⊆ S := by
    intro t ht
    rw [mem_support_iff,coeff_sub] at ht
    by_contra miss
    obtain ⟨a,b⟩ := not_or.mp (mt mem_union.mpr miss)
    exact ht (by rw [notMem_support_iff.mp a,notMem_support_iff.mp b,sub_zero])
  rw [expand _ S both,expand P S subset_union_left,expand Q S subset_union_right,
    ← sum_add_distrib]
  exact sum_le_sum fun t _ => by rw [coeff_sub]; exact abs_sub ..

theorem single (s : σ →₀ ℕ) (a : ℝ) : size (monomial s a) = |a| := by
  classical
  by_cases h : a = 0
  · simp [size,h]
  simp [size,support_monomial,h]

theorem add (P Q : Poly σ) : size (P+Q) ≤ size P + size Q := by
  have e : size (-Q) = size Q := by simp [size]
  simpa only [sub_neg_eq_add,e] using sub P (-Q)

theorem total (S : Finset ι) (f : ι → Poly σ) :
    size (∑ i ∈ S, f i) ≤ ∑ i ∈ S, size (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [size]
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (add _ _).trans (add_le_add le_rfl ih)

theorem mul (P Q : Poly σ) : size (P*Q) ≤ size P * size Q := by
  conv_lhs => rw [P.as_sum,Q.as_sum,sum_mul_sum]
  apply (total _ _).trans
  unfold size
  rw [sum_mul_sum]
  refine sum_le_sum fun s _ => (total _ _).trans (sum_le_sum fun t _ => ?_)
  rw [monomial_mul,single,abs_mul]

variable [Fintype σ] {d : ℕ} {P : Poly σ}

theorem count (le : P.totalDegree ≤ d) : P.support.card ≤ (d+1)^(Fintype.card σ) := by
  classical
  let f (s : P.support) : σ → Fin (d+1) := fun i =>
    ⟨s.val i,Nat.lt_succ_of_le (((le_degreeOf_of_mem_support i s.property).trans
      (degreeOf_le_totalDegree P i)).trans le)⟩
  have one : Function.Injective f := by
    intro s t h
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f one

theorem large (le : P.totalDegree ≤ d) :
    ∃ s, size P ≤ ((2:ℝ)^d)^(Fintype.card σ) * |coeff s P| := by
  classical
  rcases P.support.eq_empty_or_nonempty with empty|some
  · exact ⟨0,by simp [size,empty]; positivity⟩
  obtain ⟨s,_,big⟩ := exists_max_image P.support (fun t => |coeff t P|) some
  refine ⟨s,(sum_le_sum big).trans ?_⟩
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact_mod_cast (count le).trans (Nat.pow_le_pow_left (show d+1 ≤ 2^d from
    (Nat.lt_two_pow_self (n := d))) _)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormMass
