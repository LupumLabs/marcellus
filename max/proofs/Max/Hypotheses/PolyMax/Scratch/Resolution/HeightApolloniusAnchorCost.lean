import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRich

/-! # Endpoint losses at the anchor scale

Discard at most a 2^(−floor(e/8)) fraction of starts. The first
charge pays for individual exceptional rows. The second pays for
small joint classes over all selected tests. The angular separation
cost is paid from the remaining class size after this deletion.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusAnchorCost

open SignSpread Filter

set_option autoImplicit false

variable {d e N : ℕ}

def fee (e N : ℕ) :=
  2^(e/4) + 2^(e/2) * (N/2^e * 2^(e/8) * 2^(e/8))

theorem fraction (he : 8 ≤ e) (big : 2^e ≤ N) :
    2^(e/8)*fee e N ≤ N := by
  have base : 2*(2^(e/8)*2^(e/4)) ≤ N := by
    refine le_trans ?_ big
    rw [← pow_add,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have joint : 2*(2^(e/8)*(2^(e/2)*(N/2^e*2^(e/8)*2^(e/8)))) ≤ N := by
    calc
      _ = N/2^e * 2^(e/8 + e/2 + e/8 + e/8 + 1) := by
        simp only [pow_add,pow_one]
        ring
      _ ≤ N/2^e * 2^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ ≤ _ := Nat.div_mul_le_self _ _
  rw [fee,mul_add]
  omega

theorem angles (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop,
      2^(Rates.depth n d/4)*ArcConflict.loss n ≤ 2^(Rates.depth n d/2) := by
  filter_upwards [Rate.poly 116 (64*d*4) 7 (by omega),eventually_ge_atTop 1] with n h ge
  rw [← Nat.div_div_eq_div_mul] at h
  refine (Nat.mul_le_mul_left _ ((ArcRate.polynomial ge).trans h)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold Rates.depth; omega)

end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusAnchorCost
