import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCompression
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusExponent

/-! # The exponential cost is one bit per reference radius

For n sources and b reference radii with n,b,d at most 2^h, the
live contribution costs b + 22 + 12h bits and missing denominators
cost at most 48 + 25h bits. Thus primitive identities covering over
2^u regular roots force b > u − 23 − 12h whenever u ≥ 49 + 25h.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBits

open Electrostatics HeightApolloniusOrientation HeightApolloniusMissing
open HeightApolloniusCompression HeightApolloniusPattern HeightApolloniusExponent

set_option autoImplicit false
noncomputable section

variable {n b d N h u : ℕ}

theorem leading (one : 1 ≤ N) (hn : n ≤ N) (hb : b ≤ N) (hd : d ≤ N) :
    budget n b d ≤ 2^b * (2^22*N^12) := by
  have up : N ≤ N^2 := by simpa using Nat.pow_le_pow_right one (show 1 ≤ 2 by decide)
  have nd : n*d ≤ N^2 := (Nat.mul_le_mul hn hd).trans_eq (sq _).symm
  have nb : n*b ≤ N^2 := (Nat.mul_le_mul hn hb).trans_eq (sq _).symm
  have low : 4*n*d+6 ≤ 10*N^2 := by rw [mul_assoc]; omega
  have high : 12*n+n*(d+b)+1 ≤ 15*N^2 := by rw [mul_add]; omega
  unfold budget chambers HeightApolloniusSheetCount.price
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left low 3)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high 3))).trans ?_
  calc
    _ = 2^b*(3375000*N^12) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by norm_num))

theorem residue (one : 1 ≤ N) (hn : n ≤ N) (hb : b ≤ N) (hd : d ≤ N) :
    b + n*HeightApolloniusCoprime.price d n 0 ≤ 2^48*N^25 := by
  have small : b ≤ 2^47*N^25 := hb.trans
    ((show N ≤ N^25 by simpa using Nat.pow_le_pow_right one (show 1 ≤ 25 by decide)).trans
      (Nat.le_mul_of_pos_left _ (by norm_num)))
  refine (Nat.add_le_add small (Nat.mul_le_mul hn (price_le one hn (Nat.zero_le _) hd))).trans_eq ?_
  ring

theorem bits (hn : n ≤ 2^h) (hb : b ≤ 2^h) (hd : d ≤ 2^h) :
    bound n b d ≤ 2^(b+22+12*h) + 2^(48+25*h) := by
  unfold bound
  refine (Nat.add_le_add (leading Nat.one_le_two_pow hn hb hd)
    (residue Nat.one_le_two_pow hn hb hd)).trans_eq ?_
  rw [← pow_mul,← pow_mul,mul_comm h 12,mul_comm h 25]
  simp only [pow_add,mul_assoc]

theorem lower {p : Fin n → Space} {q : Fin n → ℝ} {F : Frame n b d}
    {S : Finset Space} (red : Primitive F) (law : ∀ y ∈ S, Law F p y)
    (root : ∀ y ∈ S, Nondegenerate p q y) (big : 2^u < S.card) (room : 49+25*h ≤ u)
    (hn : n ≤ 2^h) (hb : b ≤ 2^h) (hd : d ≤ 2^h) : u < b+23+12*h := by
  by_contra! small
  apply big.not_ge
  refine ((HeightApolloniusCompression.finite red law root).trans (bits hn hb hd)).trans ?_
  have step : 2^(u-1)+2^(u-1) = (2:ℕ)^u := by
    rw [← mul_two,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ u)]
  exact (Nat.add_le_add (Nat.pow_le_pow_right (by decide) (by omega : b+22+12*h ≤ u-1))
    (Nat.pow_le_pow_right (by decide) (by omega : 48+25*h ≤ u-1))).trans_eq step

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBits
