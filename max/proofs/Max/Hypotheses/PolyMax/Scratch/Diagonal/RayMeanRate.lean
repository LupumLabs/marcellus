import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMean

/-! # A multiscale target restricted to large maximizing samples

For a sublinear integer K, an angular residual sum at most K times
the population on one maximizing sample suffices. This need only be
shown for populations at least 2^(n/d), for each fixed d. The window
uses every level from 0 through 4K. Its finite cost is given by
RayMean.count. Establishing the average in this regime remains open.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMeanRate

open Challenge Level LevelRecord RayAtlas RayReached RayMean Filter

set_option autoImplicit false
noncomputable section

variable {n m d b : ℕ} {C D : ℝ} {K : ℕ → ℕ}

/-- The integer version of K(n) = o(n). -/
def Sublinear (K : ℕ → ℕ) :=
  ∀ h : ℕ, 0 < h → ∀ᶠ n : ℕ in atTop, K n ≤ n/h

/-- One array, one exact sample, one atlas and one simultaneous bill. -/
def Paid (n m k b : ℕ) [NeZero n] (D : ℝ) :=
  ∃ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin m → Space),
    Function.Injective p ∧ (∀ i, q i ≠ 0) ∧ (∑ i, q i) ≠ 0 ∧
      ∃ (s : Sample p q 0 z) (A : Atlas (ends s)), Pass s A k b D

/-- Open average estimate only where the maximal population is exponential. -/
def Criterion (K : ℕ → ℕ) (b : ℕ) (D : ℝ) :=
  ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
    2^(n/d) ≤ maxCount n → Paid n (maxCount n) (K n) b D

theorem rooms (hk : Sublinear K) (hd : 0 < d) (b : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      4*K n ≤ n/(8*d) ∧ 2*n + 4*RayFoldBuy.price n (n/(8*d)) b < 2^(n/d) := by
  have dp : 0 < 8*d := by omega
  filter_upwards [hk (32*d) (by omega),RayFoldPrice.absorb dp b,eventually_ge_atTop (8*d)]
    with N k h big
  let L := N/(8*d)
  have room : 4*K N ≤ L := (Nat.le_div_iff_mul_le dp).mpr (by
    rw [mul_comm 4,mul_assoc,show 4*(8*d)=32*d by ring]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 32*d)).mp k)
  have pos : 0 < L := Nat.div_pos big dp
  have le : 8*L ≤ N/d := (Nat.le_div_iff_mul_le hd).mpr (by
    rw [mul_assoc,mul_left_comm]; exact Nat.div_mul_le_self _ _)
  have small : N ≤ 2^(4*L) := h.2.trans (Nat.pow_le_pow_right (by decide)
    (show L ≤ 4*L by omega))
  have c : 16*2^(4*L) ≤ 2^(N/d) := by
    rw [show 16 = 2^4 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have p : 0 < 2^(4*L) := by positivity
  have a := h.1
  change RayFoldBuy.price N L b ≤ 2^(4*L) at a
  refine ⟨room,?_⟩
  change 2*N + 4*RayFoldBuy.price N L b < _
  omega

theorem necessary (hc : RayFoldPhysical.Constants C b) (hD : RayClusterModel.Constants D)
    (hk : Sublinear K) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (m : ℕ),
      2^(n/d) ≤ m → ¬ Paid n m (K n) b D := by
  filter_upwards [rooms hk hd b] with N h
  rintro _ M large ⟨p,q,z,hp,hq,live,s,A,ok⟩
  exact h.2.not_ge (large.trans (count hc hD hp hq live s A ok h.1))

theorem sufficient (hc : RayFoldPhysical.Constants C b) (hD : RayClusterModel.Constants D)
    (hk : Sublinear K) (bound : Criterion K b D) : Subexp maxCount := by
  intro d hd
  filter_upwards [bound d hd,necessary hc hD hk hd,eventually_gt_atTop 0] with N paid cost hn
  letI : NeZero N := ⟨hn.ne'⟩
  exact (lt_of_not_ge fun large => cost (maxCount N) large (paid large)).le

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMeanRate
