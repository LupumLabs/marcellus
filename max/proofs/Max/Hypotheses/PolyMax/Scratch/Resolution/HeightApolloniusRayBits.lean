import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayMissing

/-! # Price of one adaptive bias direction, in bits

For n,b,d ≤ 2^h the positive-sheet cost is b + 37 + 12h.
Allowing simultaneous failures of primitive denominators adds
a separate term of at most 48 + 25h bits. Neither simplicity
of the determinant zeros nor an upper multiplicity enters.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayBits

open HeightApolloniusOrientation HeightApolloniusRayGraph HeightApolloniusRayMissing
open HeightApolloniusFormulaSystem HeightApolloniusPattern HeightApolloniusExponent

set_option autoImplicit false
noncomputable section

variable {n b d N h u : ℕ}

theorem leading (one : 1 ≤ N) (hn : n ≤ N) (hb : b ≤ N) (hd : d ≤ N) :
    HeightApolloniusRayAmount.price n b d ≤ 2^b * (2^37*N^12) := by
  have up : N ≤ N^2 := by simpa using Nat.pow_le_pow_right one (show 1 ≤ 2 by decide)
  have nd : n*d ≤ N^2 := (Nat.mul_le_mul hn hd).trans_eq (sq _).symm
  have nb : n*b ≤ N^2 := (Nat.mul_le_mul hn hb).trans_eq (sq _).symm
  have low : 4*n*d+6 ≤ 10*N^2 := by rw [mul_assoc]; omega
  have high : 7*b+6*limit n b d (15*n+6)+1 ≤ 422*N^2 := by
    unfold limit
    rw [mul_add n]
    omega
  have ref : b ≤ 2^b*N^12 := hb.trans
    ((show N ≤ N^12 by simpa using Nat.pow_le_pow_right one (show 1 ≤ 12 by decide)).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))
  unfold HeightApolloniusRayAmount.price HeightApolloniusFormulaPrice.bound chambers cap
    HeightApolloniusFormulaCount.price
  refine (Nat.add_le_add ref (Nat.mul_le_mul (Nat.pow_le_pow_left low 3)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high 3)))).trans ?_
  calc
    _ = 2^b*((1+10^3*422^3)*N^12) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by norm_num))

theorem residue (one : 1 ≤ N) (hn : n ≤ N) (hb : b ≤ N) (hd : d ≤ N) :
    b + n*fee n d ≤ 2^48*N^25 := by
  have small : b ≤ 2^47*N^25 := hb.trans
    ((show N ≤ N^25 by simpa using Nat.pow_le_pow_right one (show 1 ≤ 25 by decide)).trans
      (Nat.le_mul_of_pos_left _ (by norm_num)))
  have price : fee n d ≤ HeightApolloniusCoprime.price d n 1 := by
    unfold fee HeightApolloniusCoprime.price HeightApolloniusThin.budget
    rw [one_mul]
    exact Nat.le_add_left _ _
  have pay := price.trans (price_le one hn one hd)
  refine (Nat.add_le_add small (Nat.mul_le_mul hn pay)).trans_eq ?_
  ring

theorem bits (hn : n ≤ 2^h) (hb : b ≤ 2^h) (hd : d ≤ 2^h) :
    bound n b d ≤ 2^(b+37+12*h) + 2^(48+25*h) := by
  unfold bound
  refine (Nat.add_le_add (leading Nat.one_le_two_pow hn hb hd)
    (residue Nat.one_le_two_pow hn hb hd)).trans_eq ?_
  rw [← pow_mul,← pow_mul,mul_comm h 12,mul_comm h 25]
  simp only [pow_add,mul_assoc]

theorem needed {F : Frame n b d} {p : Fin n → Space} {q : Fin n → ℝ}
    {c : Space} {T : Finset Space} (ne : c ≠ 0) (ev : ∀ y ∈ T, Cut p q c y)
    (ok : HeightApolloniusDemandBits.Valid F p T) (big : 2^u < T.card)
    (room : 49+25*h ≤ u) (hn : n ≤ 2^h) (hd : d ≤ 2^h) (un : u ≤ n) :
    u < b+38+12*h := by
  by_contra! small
  have hb : b ≤ 2^h := (show b ≤ u by omega).trans (un.trans hn)
  apply big.not_ge
  refine ((finite ne ev ok).trans (bits hn hb hd)).trans ?_
  have step : 2^(u-1)+2^(u-1) = (2:ℕ)^u := by
    rw [← mul_two,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ u)]
  exact (Nat.add_le_add (Nat.pow_le_pow_right (by decide) (by omega : b+37+12*h ≤ u-1))
    (Nat.pow_le_pow_right (by decide) (by omega : 48+25*h ≤ u-1))).trans_eq step

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayBits
