import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeQuartic

/-! # The scalar equations of a putative higher cusp on three labels

Use signed inverse cubes in r and reciprocal distances in b.
Z is the contraction of the transverse inverse applied to the
second derivative. It must enter the fourth derivative too.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeLaw

open JointThreeBasis JointThreeProducts JointThreeQuartic
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {r W X Y b Z : Fin 3 → K} {ρ c : K}

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem expand (r b X Y : Fin 3 → K) (unit : ∀ i, X i ^ 2+Y i ^ 2 = 1) :
    cubic r b X Y = (∑ i, r i * (b i * (15*X i^3-9*X i))) ∧
    mixed r b X Y = (∑ i, r i * (b i * (15*X i^2-3)*Y i)) ∧
    fourthLine r b X Y = ∑ i, r i * (b i^2*(-105*X i^4+90*X i^2-9)) := by
  simp only [cubic,mixed,fourthLine,pair,prod,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine ⟨Finset.sum_congr rfl fun i _ => ?_,Finset.sum_congr rfl fun i _ => ?_,
    Finset.sum_congr rfl fun i _ => ?_⟩
  · linear_combination -9*r i*b i*X i * unit i
  · linear_combination -3*r i*b i*Y i * unit i
  linear_combination 9*r i*(b i)^2*(9*X i^2-Y i^2-1) * unit i

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem cross (unit : ∀ i, X i^2 + Y i^2 = 1)
    (weak : ∑ i, r i * (1-3*X i^2) = 0) :
    (∑ i, r i * (1-3*Y i^2)) = -(∑ i, r i) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← Finset.sum_add_distrib]
  apply Eq.trans _ (neg_eq_zero.mpr weak)
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by linear_combination -3*r i * unit i

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem rescale (d : K) (r v : Fin 3 → K) :
    (∑ i, (d*r i)*v i) = d * ∑ i, r i*v i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc ..

theorem axes (nz : ∑ i, r i ≠ 0) (nw : ∃ i, W i ≠ 0)
    (unit : ∀ i, X i^2 + Y i^2 = 1)
    (fx : ∑ i, r i * (X i * W i) = 0) (fy : ∑ i, r i * (Y i * W i) = 0)
    (weak : ∑ i, r i * (1-3*X i^2) = 0) (side : ∑ i, r i * (X i * Y i) = 0) :
    Axes (fun i => 3/(∑ i,r i)*r i) W X Y := by
  have hr := cross unit weak
  rw [show (∑ i, r i * (1-3*X i^2)) = (∑ i, r i) - 3*∑ i, r i*(X i*X i) by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring] at weak
  rw [show (∑ i, r i * (1-3*Y i^2)) = (∑ i, r i) - 3*∑ i, r i*(Y i*Y i) by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring] at hr
  have h (u v : Fin 3 → K) : pair (fun i => 3/(∑ i,r i)*r i) u v =
      3/(∑ i,r i) * ∑ i, r i * (u i*v i) := by
    simp only [pair,mul_assoc,Finset.mul_sum]
  refine ⟨nw,by rw [h,fx,mul_zero],by rw [h,fy,mul_zero],?_,by rw [h,side,mul_zero],?_⟩
  · rw [h,div_mul_eq_mul_div,div_eq_iff nz,one_mul]
    exact (sub_eq_zero.mp weak).symm
  rw [h,div_mul_eq_mul_div,div_eq_iff nz]
  linarith only [hr]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeLaw
