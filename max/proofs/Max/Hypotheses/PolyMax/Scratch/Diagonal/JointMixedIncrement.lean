import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedStar

/-! # A linear total repeated charge suffices to control the increment

Use all n minus one legal merges to the same receiver. A terminal
position is allowed to contribute to as many of those tests as it
actually satisfies. Dividing only by the common depth bounds n times
the increment of the exact maximum.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedIncrement

open Electrostatics Challenge Level SignSpread JointWeakDeleteTips
open JointWeakDeleteGeneric JointWeakDeleteMultiplicity JointWeakDeleteInventory
open JointWeakDeletePolynomialStep JointTailCensus JointTailNamed JointPolynomialCrowd
open JointMixedReached JointTailRoster JointPolynomialPrice JointWeakFloor RayReached
open JointMixedStar
open Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n A B a K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {j : Fin n} {z : Fin (maxCount n) → Space} {τ : ℝ}

omit [NeZero n] in
theorem divide {D m c b l : ℕ} (hd : n ≤ 2*D) (pos : 0 < D) (hn : 0 < n) (le : l ≤ m)
    (cost : (n-1)*(D*l) ≤ (n-1)*(32*m + D*c) + 2*D*(A*m + b)) :
    n*l ≤ (65+2*A)*m + (n*c + 2*b) := by
  have h : (n-1)*l ≤ (64+2*A)*m + (n*c + 2*b) := by
    apply le_of_mul_le_mul_left _ pos
    rw [mul_left_comm]
    apply cost.trans
    rw [mul_add (n-1)]
    refine (Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_right _ (show n-1 ≤ 2*D by omega))
      (Nat.mul_le_mul_right _ (show n-1 ≤ n by omega))) _).trans_eq ?_
    ring
  calc
    _ = (n-1)*l+l := by rw [← Nat.succ_mul,show (n-1).succ = n by omega]
    _ ≤ _ := Nat.add_le_add h le
    _ = _ := by ring

theorem bound (hn : 128 ≤ n) (r : Ready p q) (full : DeleteStart.Full p q)
    (big : Hub q j) (s : Sample p q 0 z) (h : Floor p q τ) (small : fee s ≤ K*n^55)
    (cap : bill s τ j ≤ ↑(A*maxCount n + B*n^a : ℕ)) :
    n * (maxCount n - maxCount (n-1)) ≤
      (65+2*A)*maxCount n + (K+2*B)*n^(max 56 a) := by
  have angle := total hn r full big s h
  have out := angle.trans (add_le_add le_rfl (mul_le_mul_right cap _))
  have nat : (n-1)*(linear n * change n) ≤ (n-1)*(32*maxCount n + linear n * fee s) +
      2*linear n*(A*maxCount n + B*n^a) := by exact_mod_cast out
  have pay := divide (JointPolynomialPrice.range n).2.le (by have := (room hn).2.1; omega)
    (by omega) (Nat.sub_le _ _) nat
  apply pay.trans
  apply Nat.add_le_add_left
  rw [add_mul]
  apply Nat.add_le_add
  · apply (Nat.mul_le_mul_left _ small).trans
    rw [mul_left_comm n,← pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left ..))
  rw [← mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right ..))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedIncrement
