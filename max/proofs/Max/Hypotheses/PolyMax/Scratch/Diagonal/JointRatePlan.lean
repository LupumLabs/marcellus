import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointAlong
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointExponent

/-! # The same exponential allowance pays for full trajectories

Relative comparisons use 2^floor(L/2) bits. The extra fee grows
as a polynomial in the number of sites times 2^(3L), below the
2^(4L) term already present. The number of columns, the transport
menu size and the loss of original starts are unchanged.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRatePlan

open SignSpread JointScreen JointExponent Filter

set_option autoImplicit false
noncomputable section

variable {n L b d c : ℕ}

def base (b : ℕ) := 2 * (leading b + 2^186 + 2^174)

theorem polynomial (pos : 0 < n) (hl : L ≤ n) (small : c ≤ 2^L) (b : ℕ) :
    JointAlong.price n L b c ≤ base b * n^37 * 2^(4*L) := by
  have a : JointScreen.cost n L b c ≤ leading b * n^37 * 2^(4*L) :=
    (JointExponent.polynomial pos hl small b).trans (by gcongr; norm_num)
  have power : 2^(3*L) ≤ 2^(4*L) := Nat.pow_le_pow_right (by decide) (by omega)
  have s : JointSeriesPrice.budget n (JointBitBudget.cut L) ≤ 2^186*n^37*2^(4*L) :=
    (JointSeriesPrice.half n L).trans (Nat.mul_le_mul_left _ power)
  have f : JointRoute.price n (JointBitBudget.cut L) ≤ 2^174*n^37*2^(4*L) := by
    apply (Nat.mul_le_mul_left _ (JointBitBudget.half n L)).trans
    rw [show n * (2^174*n^30*2^(3*L)) = 2^174*n^31*2^(3*L) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide))) power
  exact (Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.add_le_add a s) f)).trans_eq
    (by unfold base; ring)

theorem afford (hd : 0 < d) (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ bits n d ∧ n ≤ 2^(bits n d) ∧
      ∀ c ≤ 2^(bits n d), JointAlong.price n (bits n d) b c ≤ 2^(5*bits n d) := by
  have h : 0 < 64*d*32 := by omega
  filter_upwards [Rate.poly (base b) (64*d*32) 37 h,eventually_small hd b,
    eventually_gt_atTop 0] with n pay old pos
  have eq : bits n d = n/(64*d*32) := Nat.div_div_eq_div_mul ..
  rw [← eq] at pay
  refine ⟨old.1,old.2.1,?_⟩
  intro c size
  apply (polynomial pos (eq.le.trans (Nat.div_le_self ..)) size b).trans
  exact (Nat.mul_le_mul_right _ pay).trans_eq (by
    rw [← pow_add,show bits n d + 4 * bits n d = 5*bits n d by omega])

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRatePlan
