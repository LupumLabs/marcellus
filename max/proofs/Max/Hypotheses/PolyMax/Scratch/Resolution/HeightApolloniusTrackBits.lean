import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackUnion

/-! # Explicit binary cost of all moving-strength columns together

At n, b and d bounded by 2^h the live term requires b+32+13h bits.
Missing denominators cost at most 48+25h bits on the whole sample.
A single live fold column costs one bit and h fewer than the union.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackBits

open HeightApolloniusOrientation HeightApolloniusTrackPattern
open HeightApolloniusTrackUnion HeightApolloniusExponent

set_option autoImplicit false
noncomputable section

variable {n b d h u N : ℕ}

theorem leading (one : 1 ≤ N) (hn : n ≤ N) (hb : b ≤ N) (hd : d ≤ N) :
    livePrice n b d ≤ 2^b * (2^31*N^12) := by
  have up : N ≤ N^2 := by simpa using Nat.pow_le_pow_right one (show 1 ≤ 2 by decide)
  have nd : n*d ≤ N^2 := (Nat.mul_le_mul hn hd).trans_eq (sq _).symm
  have nb : n*b ≤ N^2 := (Nat.mul_le_mul hn hb).trans_eq (sq _).symm
  have low : 4*n*d+6 ≤ 10*N^2 := by rw [mul_assoc]; omega
  have high : 3*HeightApolloniusTrackDet.cost n+n*(d+b)+1 ≤ 111*N^2 := by
    unfold HeightApolloniusTrackDet.cost
    rw [mul_add n]
    omega
  unfold livePrice HeightApolloniusPattern.chambers size
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left low 3)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high 3))).trans ?_
  calc
    _ = 2^b*(1367631000*N^12) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by norm_num))

theorem union (one : 1 ≤ N) (hn : n ≤ N) (hb : b ≤ N) (hd : d ≤ N) :
    (n+1)*livePrice n b d ≤ 2^b * (2^32*N^13) := by
  refine (Nat.mul_le_mul (show n+1 ≤ 2*N by omega) (leading one hn hb hd)).trans_eq ?_
  ring

theorem residue (one : 1 ≤ N) (hn : n ≤ N) (hb : b ≤ N) (hd : d ≤ N) :
    b + n*HeightApolloniusCoprime.price d n n ≤ 2^48*N^25 := by
  have small : b ≤ 2^47*N^25 := hb.trans
    ((show N ≤ N^25 by simpa using Nat.pow_le_pow_right one (show 1 ≤ 25 by decide)).trans
      (Nat.le_mul_of_pos_left _ (by norm_num)))
  refine (Nat.add_le_add small (Nat.mul_le_mul hn (price_le one hn hn hd))).trans_eq ?_
  ring

theorem bits (hn : n ≤ 2^h) (hb : b ≤ 2^h) (hd : d ≤ 2^h) :
    bound n b d ≤ 2^(b+32+13*h) + 2^(48+25*h) := by
  unfold bound
  refine (Nat.add_le_add (union Nat.one_le_two_pow hn hb hd)
    (residue Nat.one_le_two_pow hn hb hd)).trans_eq ?_
  rw [← pow_mul,← pow_mul,mul_comm h 13,mul_comm h 25]
  simp only [pow_add,mul_assoc]

theorem needed {F : Frame n b d} {p : Fin n → Space} {q : Fin n → ℝ} {S : Finset Space}
    (ok : HeightApolloniusDemandBits.Valid F p S) (rows : Rows p q S)
    (big : 2^u < S.card) (room : 49+25*h ≤ u)
    (hn : n ≤ 2^h) (hd : d ≤ 2^h) (un : u ≤ n) : u < b+33+13*h := by
  by_contra! small
  have hb : b ≤ 2^h := (show b ≤ u by omega).trans (un.trans hn)
  apply big.not_ge
  refine ((HeightApolloniusTrackUnion.finite ok rows).trans (bits hn hb hd)).trans ?_
  have step : 2^(u-1)+2^(u-1) = (2:ℕ)^u := by
    rw [← mul_two,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ u)]
  exact (Nat.add_le_add (Nat.pow_le_pow_right (by decide) (by omega : b+32+13*h ≤ u-1))
    (Nat.pow_le_pow_right (by decide) (by omega : 48+25*h ≤ u-1))).trans_eq step

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusTrackBits
