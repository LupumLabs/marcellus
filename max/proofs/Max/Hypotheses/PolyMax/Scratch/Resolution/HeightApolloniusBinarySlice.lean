import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinarySparse

/-! # Keeping an exponential number of the original positions

At depth e, one eligible lane of more than 2^(e−2) observations
contains over 2^(⌊3e/4⌋+2) of the same positions on which a polynomial
test either vanishes everywhere or hits strictly less than the fraction
2^(−⌊e/8⌋−1). The allowed spatial degree includes clearing the whole
distance product. Positions removed at this step are independent of
all later choices of words and polynomial coefficients.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinarySlice

open HeightApolloniusBinarySparse HeightApolloniusBinaryFailure
open HeightApolloniusQuotient HeightApolloniusRayMix HeightApolloniusRate
open SignSpread SignSpread.Rates Set Filter

set_option autoImplicit false
noncomputable section

variable {n d e r : ℕ} {S T : Set Space} {p : Fin n → Space} {q : Fin n → ℝ}
  {a : Option Space} {D : ℕ → ℕ}

def width (e : ℕ) := e/8

def gain (e : ℕ) := 3*e/4

def size (n r : ℕ) := HeightApolloniusRatio.cost r n

def Pick (n r e : ℕ) (S T : Set Space) (b : ℕ) :=
  Keep S T (size n r) (gain e) (width e) b

theorem inputs (sub : Slow D) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 2048 ≤ depth n d ∧ n ≤ 2^(depth n d/128) ∧
      D n ≤ 2^(depth n d/128) := by
  have pos : 0 < 64*d*128 := by positivity
  filter_upwards [sub _ pos,Rate.poly 1 _ 1 pos,HeightApolloniusBinaryRich.room sub hd]
    with n low lim enough
  rw [one_mul,pow_one,← Nat.div_div_eq_div_mul] at lim
  rw [← Nat.div_div_eq_div_mul] at low
  exact ⟨enough.1,lim,low⟩

theorem low (hn : n ≤ 2^(e/128)) (hr : r ≤ 2^(e/128)) : size n r ≤ 2^(e/128+2) := by
  rw [pow_add]
  unfold size HeightApolloniusRatio.cost
  omega

theorem price (he : 2048 ≤ e) (hn : n ≤ 2^(e/128)) (hr : r ≤ 2^(e/128)) :
    2^(width e+1)*fee n (size n r) ≤ 2^(gain e+2) := by
  have step := hn.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right (e/128) 2))
  have price := HeightApolloniusExponent.price_le Nat.one_le_two_pow step
    (max_le Nat.one_le_two_pow step) (low hn hr)
  refine (Nat.mul_le_mul_left _ price).trans ?_
  rw [← pow_mul,← pow_add,← pow_add]
  unfold gain width
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem take (he : 2048 ≤ e) (hn : n ≤ 2^(e/128)) (hr : r ≤ 2^(e/128))
    (hit : ∀ x ∈ S, lane p q a x) (big : (↑(2^(e-2) : ℕ) : ℕ∞) < S.encard) :
    ∃ T b, Pick n r e S T b := by
  have ev : Seen p q {a} S := fun x hx => ⟨_,Finset.mem_singleton_self _,hit x hx⟩
  rcases select ev (size n r) (2^(gain e+2)) with few|⟨T,sub,many,sparse⟩
  · refine ⟨S,_,Subset.rfl,lt_of_le_of_lt (Nat.cast_le.mpr ?_) big,
      lt_of_le_of_lt (Nat.cast_le.mpr ?_) big,few⟩
    · unfold gain
      exact Nat.pow_le_pow_right (by decide) (by omega)
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (low hn hr))).trans ?_
    rw [← pow_add,← pow_add]
    unfold gain width
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [Finset.card_singleton,one_mul] at sparse
  exact ⟨T,_,sub,many,lt_of_le_of_lt (Nat.cast_le.mpr (price he hn hr)) many,sparse⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinarySlice
