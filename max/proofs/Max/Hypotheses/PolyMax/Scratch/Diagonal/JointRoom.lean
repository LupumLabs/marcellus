import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointParallel
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointExponent

/-! # Budget for retaining a quarter of the original exponent

The first debit removes rows across all selected directions.
The second thins a companion sample to avoid within-column exact
conflicts. The two charges have different quantifiers and are added
only after the thinning target has been specified.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRoom

open SignSpread Rates JointExponent Filter

set_option autoImplicit false
noncomputable section

variable {n m L d : ℕ}

theorem cost (pos : 0 < n) (cheap : 30*n^11 ≤ 2^L) (small : m ≤ 2^L) :
    JointParallel.cost n m ≤ 2^(2*L) := by
  have line : RayLines.cost n ≤ 15*n^9 := by
    have h3 := Nat.pow_le_pow_right pos (by decide : 3 ≤ 9)
    have h4 := Nat.pow_le_pow_right pos (by decide : 4 ≤ 9)
    have h6 := Nat.pow_le_pow_right pos (by decide : 6 ≤ 9)
    rw [RayLines.cost]
    omega
  have le : n^2 * (2 * RayLines.cost n) ≤ 2^L := by
    apply le_trans _ cheap
    exact (Nat.mul_le_mul_left (n^2) (Nat.mul_le_mul_left 2 line)).trans_eq (by ring)
  rw [JointParallel.cost,mul_assoc,two_mul L,pow_add]
  exact Nat.mul_le_mul small le

def Fits (n d m : ℕ) :=
  let e := depth n d
  m * JointPicking.loss n (bits n d) + 2^(e/4)*JointParallel.cost n m ≤ 2^(e/2)

theorem room (pos : 2 ≤ bits n d) (small : n ≤ 2^(bits n d)) (hn : 0 < n)
    (cheap : 30*n^11 ≤ 2^(bits n d)) (size : m ≤ 2^(bits n d)) : Fits n d m := by
  let e := depth n d
  have a := (Nat.mul_le_mul_right _ size).trans (removed pos small)
  have b := Nat.mul_le_mul_left (2^(e/4)) (cost hn cheap size)
  rw [← pow_add] at b
  have le : 2^(e/4) ≤ 2^(e/4+2*bits n d) := Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.add_le_add (a.trans le) b).trans
  rw [← mul_two,← pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  unfold JointExponent.bits at *
  unfold e
  omega

theorem available (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ 2^(bits n d), Fits n d m := by
  filter_upwards [eventually_small hd 0,Rate.poly 30 (64*d*32) 11 (by omega),
    eventually_gt_atTop 0] with n sizes cheap hn m lim
  rw [← Nat.div_div_eq_div_mul] at cheap
  exact room sizes.1 sizes.2.1 hn cheap lim

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRoom
