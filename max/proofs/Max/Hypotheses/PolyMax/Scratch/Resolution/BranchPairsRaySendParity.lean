import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendLinear

/-! # The exact signs of the strip senders

At the integer interpolation nodes the sign of the last Lagrange
coefficient is (−1)^(m−i). The inverse-cube derivative supplies the
additional (−1)^m. The two charges of pair i therefore have sign
(−1)^i, including after the generic perturbation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendParity

open BranchPairsMoments BranchPairsData BranchPairsGeneric BranchPairsRaySendShift
open BranchCircleInverse Finset BranchJetShellMoment

set_option autoImplicit false
noncomputable section


variable {m : ℕ} {a : Data (N m)}

theorem denominator (i : Idx m) :
    0 < (-1:ℝ)^(m-i.val) * ∏ j ∈ univ.erase i, (node i - node j) := by
  have split : univ.erase i = Iio i ∪ Ioi i := by
    ext j
    simp
  have sep : Disjoint (Iio i) (Ioi i) := by
    exact disjoint_left.mpr fun _ lt gt => (mem_Iio.mp lt).not_ge (mem_Ioi.mp gt).le
  have lower : 0 < ∏ j ∈ Iio i, (node i - node j) := by
    refine prod_pos fun j hj => sub_pos.mpr ?_
    unfold node
    exact_mod_cast (Fin.lt_def.mp (mem_Iio.mp hj))
  have upper : 0 < ∏ j ∈ Ioi i, -(node i - node j) := by
    refine prod_pos fun j hj => neg_pos.mpr (sub_neg.mpr ?_)
    unfold node
    exact_mod_cast (Fin.lt_def.mp (mem_Ioi.mp hj))
  rw [prod_neg,Fin.card_Ioi,Nat.add_sub_cancel] at upper
  rw [split,prod_union sep,mul_left_comm]
  exact mul_pos lower upper

theorem numerator (i : Idx m) : 0 < (-1:ℝ)^(m-i.val) * weight m i := by
  have d : (Lagrange.basis univ node i).natDegree = m := by
    simpa [Idx] using Lagrange.natDegree_basis (inj m).injOn (mem_univ i)
  have eq : weight m i = (Lagrange.basis univ node i).leadingCoeff := by
    rw [Polynomial.leadingCoeff,d,weight]
  rw [eq,Lagrange.leadingCoeff_basis (inj m).injOn (mem_univ i)]
  simpa only [mul_inv,← inv_pow,inv_neg,inv_one] using inv_pos.mpr (denominator i)

theorem normalization (k : ℕ) : 0 < (-1:ℝ)^k * factor k := by
  induction k with
  | zero => norm_num [factor,HeightAdaptiveOrder.poly]
  | succ k h =>
    rw [step,pow_succ]
    rw [neg_div,show ∀ a b c : ℝ, a * -1 * (-(b / c) * factor k) =
      b/c * (a * factor k) by intros; ring]
    exact mul_pos (by positivity) h

theorem polarity (i : Idx m) (k : Fin 2) :
    0 < (-1:ℝ)^i.val * q 0 0 (label i k) := by
  rw [charge,initial,one_pow,one_mul,zero_mul,BranchPairsSource.initial,BranchPairsPacket.row]
  have t := div_pos (numerator i) (normalization m)
  have eq : (-1:ℝ)^i.val * (-1:ℝ)^(m-i.val) = (-1:ℝ)^m := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
  have sq : ((-1:ℝ)^i.val)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  rw [← eq] at t
  have same : (-1:ℝ)^i.val * (weight m i / factor m) =
      (-1:ℝ)^(m-i.val) * weight m i / ((-1:ℝ)^i.val * (-1)^(m-i.val) * factor m) := by
    have nz := BranchPairsTaylor.live m
    field_simp
    linear_combination weight m i * sq
  exact same.symm ▸ t

theorem sign (reg : Generic a) (j : Fin (N m)) :
    0 < (-1:ℝ)^(slot j).val * a.2 j := by
  obtain ⟨i,k,rfl⟩ := labels j
  have pos := mul_pos (polarity i k) (reg.2.2.2 (label i k))
  rw [show slot (label i k) = i by simp [slot,label]]
  apply pos_of_mul_pos_right _ (sq_nonneg (q 0 0 (label i k)))
  convert pos using 1
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendParity
