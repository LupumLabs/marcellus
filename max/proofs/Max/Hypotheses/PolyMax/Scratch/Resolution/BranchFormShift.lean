import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormGaussian

/-! # Inverting the Gaussian shift below the target degree

On degree at most k, the operator k − N drops the top degree.
Hence d − N is onto there for d > k. Symmetry then makes a homogeneous
harmonic form of degree d orthogonal to every polynomial of degree < d.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormShift

open MvPolynomial BranchFormGaussian Finset

set_option autoImplicit false
noncomputable section

variable {σ ι : Type} [Fintype σ] {d k : ℕ} {P Q : Poly σ}

omit [Fintype σ] in
theorem deg_sum (S : Finset ι) (f : ι → Poly σ)
    (h : ∀ i ∈ S, (f i).totalDegree ≤ k) : (∑ i ∈ S, f i).totalDegree ≤ k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact (totalDegree_add ..).trans (max_le (h _ (mem_insert_self ..))
      (ih fun j hj => h _ (mem_insert_of_mem hj)))

omit [Fintype σ] in
theorem derivative (i : σ) (le : P.totalDegree ≤ k+1) :
    (pderiv i P).totalDegree ≤ k := by
  rw [← sum_homogeneousComponent P,map_sum]
  refine deg_sum _ _ fun j hj => ?_
  exact (homogeneousComponent_isHomogeneous j P).pderiv.totalDegree_le.trans (by
    have := mem_range.mp hj
    omega)

theorem shift_sum (S : Finset ι) (f : ι → Poly σ) (d : ℕ) :
    shift d (∑ i ∈ S, f i) = ∑ i ∈ S, shift d (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [shift,number,lap]
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi,← ih]
    simp only [shift,number,lap,smul_add,map_add,mul_add,sum_add_distrib]
    abel

theorem shift_top (h : P.IsHomogeneous d) : shift d P = lap P := by
  rw [shift,number,h.sum_X_mul_pderiv,Nat.cast_smul_eq_nsmul,sub_sub_cancel]

theorem lower (le : P.totalDegree ≤ k+1) : (shift (k+1) P).totalDegree ≤ k := by
  rw [← sum_homogeneousComponent P,shift_sum]
  refine deg_sum _ _ fun j hj => ?_
  have jle := mem_range.mp hj
  have h := homogeneousComponent_isHomogeneous j P
  by_cases eq : j = k+1
  · subst j
    rw [shift_top h]
    exact deg_sum _ _ fun i _ =>
      (((h.pderiv (i := i)).pderiv (i := i)).totalDegree_le.trans (by omega))
  have small : j ≤ k := by omega
  rw [shift,number,h.sum_X_mul_pderiv,← Nat.cast_smul_eq_nsmul ℝ]
  apply (totalDegree_sub ..).trans
  refine max_le ((totalDegree_smul_le ..).trans (h.totalDegree_le.trans small))
    ((totalDegree_sub ..).trans (max_le ((totalDegree_smul_le ..).trans
      (h.totalDegree_le.trans small)) ?_))
  exact deg_sum _ _ fun i _ => ((h.pderiv (i := i)).pderiv (i := i)).totalDegree_le.trans (by omega)

private theorem step (P Q : Poly σ) (d k : ℕ) (lt : k < d)
    (eq : shift d Q = shift k P) :
    shift d (((d:ℝ)-k)⁻¹ • (P-Q)) = P := by
  have lin (a : ℝ) : shift d (a • (P-Q)) = a • (shift d P - shift d Q) := by
    simp only [shift,number,lap,(pderiv _).map_smul,map_sub,mul_smul_comm,mul_sub,
      sum_sub_distrib,← smul_sum,smul_sub,smul_comm (d:ℝ) a]
    abel
  have nz : (d:ℝ) - k ≠ 0 := sub_ne_zero.mpr
    (ne_of_gt (by exact_mod_cast lt))
  rw [lin,eq,shift,shift,sub_sub_sub_cancel_right,← sub_smul,inv_smul_smul₀ nz]

theorem solve (le : P.totalDegree ≤ k) (lt : k < d) :
    ∃ Q : Poly σ, Q.totalDegree ≤ k ∧ shift d Q = P := by
  induction k generalizing P with
  | zero =>
    have c := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero le)
    refine ⟨_,(totalDegree_smul_le _ _).trans ((totalDegree_sub ..).trans
      (max_le le ?_)),step P 0 d 0 lt ?_⟩
    · simp
    rw [c]
    simp [shift,number,lap]
  | succ k ih =>
    obtain ⟨Q,small,eq⟩ := ih (lower le) (by omega)
    exact ⟨_,(totalDegree_smul_le _ _).trans ((totalDegree_sub ..).trans
      (max_le le (Nat.le_succ_of_le small))),step P Q d (k+1) lt eq⟩

theorem orthogonal (hom : P.IsHomogeneous d) (harm : Harmonic P) (low : Q.totalDegree < d) :
    avg (P*Q) = 0 := by
  obtain ⟨R,_,eq⟩ := solve le_rfl low
  rw [← eq,symmetric,shift_top hom,show lap P = 0 from harm,mul_zero,map_zero]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormShift
