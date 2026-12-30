import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldDirections
import Max.Hypotheses.PolyMax.Scratch.Diagonal.LevelRate

/-! # Absorbing the grid and both cancellation comparisons

For a fixed localization shift and L ≤ n, the full angular fee is
O(n¹¹ 2^(3L)). If L grows linearly, the fee is at most 2^(4L)
eventually, independently of every spatial scale of the configuration.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldPrice

open RayFoldBuy Filter

set_option autoImplicit false

variable {n L b d : ℕ}

def grid (b : ℕ) := 4*(2*b+57)*2^(3*(b+29))

def constant (b : ℕ) := grid (b+1)*24576 + grid 0*2 +
  2^52 * ((384+672)*4*15)

theorem cells (hn : 0 < n) (hl : L ≤ n) (b : ℕ) :
    RayClusterGrid.cost n (L+b) ≤ grid b * n^11 * 2^(3*L) := by
  have c : 2*(L+b)+55 ≤ (2*b+57)*n := by
    have h := Nat.mul_le_mul_left (2*b+55) (show 1 ≤ n from hn)
    rw [show 2*b+57=2*b+55+2 by omega,add_mul]
    omega
  have e : 3*(L+b+29) = 3*(b+29)+3*L := by omega
  rw [RayClusterGrid.cost,e,pow_add]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ c))
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (grid b)
    (Nat.pow_le_pow_right hn (show 3 ≤ 11 by decide))))
  rw [grid]
  exact le_of_eq (by ring)

theorem comparison (hn : 0 < n) (L : ℕ) :
    (2^L)^2 * base n ≤ (2^52 * ((384+672)*4*15)) * n^11 * 2^(3*L) := by
  have mono (a : ℕ) (ha : a ≤ 9) := Nat.pow_le_pow_right hn ha
  have line : RayLines.cost n ≤ 15*n^9 := by
    have h3 := mono 3 (by decide)
    have h4 := mono 4 (by decide)
    have h6 := mono 6 (by decide)
    rw [RayLines.cost]
    omega
  have le : base n ≤ (2^52 * ((384+672)*4*15)) * n^11 := by
    rw [base,RaySlopeArea.price,RayDipoleMenu.price]
    have up (a : ℕ) := Nat.mul_le_mul_left (2^52)
      (Nat.mul_le_mul_left (a*n^2) (Nat.mul_le_mul_left 4 line))
    exact (Nat.add_le_add (up 384) (up 672)).trans_eq (by ring)
  rw [mul_comm,← pow_mul]
  exact Nat.mul_le_mul le (Nat.pow_le_pow_right (by decide) (by omega))

theorem polynomial (hn : 0 < n) (hl : L ≤ n) (b : ℕ) :
    price n L b ≤ constant b * n^11 * 2^(3*L) := by
  rw [price,RayFoldZone.price,RayClusterLine.price,add_assoc L b]
  have a := Nat.mul_le_mul_right 24576 (cells hn hl (b+1))
  have t := Nat.mul_le_mul_right 2 (cells hn hl 0)
  rw [add_zero] at t
  exact (Nat.add_le_add (Nat.add_le_add a t) (comparison hn L)).trans_eq
    (by rw [constant]; ring)

theorem absorb (hd : 0 < d) (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, price n (n/d) b ≤ 2^(4*(n/d)) ∧ n ≤ 2^(n/d) := by
  filter_upwards [LevelRate.absorb (show 0 < 12*d by omega),eventually_ge_atTop (constant b),
    eventually_gt_atTop 0] with n small big hn
  have cheap : n ≤ 2^(n/(12*d)) := by omega
  have fit : n/(12*d) * 12 ≤ n/d := (Nat.le_div_iff_mul_le hd).mpr (by
    rw [mul_assoc]; exact Nat.div_mul_le_self _ _)
  have room := Nat.pow_le_pow_right (by decide : 0 < 2) fit
  have win : n^12 ≤ 2^(n/d) := (Nat.pow_le_pow_left cheap 12).trans (by
    rw [← pow_mul]; exact room)
  refine ⟨(polynomial hn (Nat.div_le_self n d) b).trans ?_,
    (Nat.le_self_pow (by decide) n).trans win⟩
  have a := Nat.mul_le_mul_right (n^11) big
  rw [← pow_succ'] at a
  apply (Nat.mul_le_mul_right _ (a.trans win)).trans_eq
  rw [← pow_add,show n/d+3*(n/d)=4*(n/d) by omega]

end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayFoldPrice
