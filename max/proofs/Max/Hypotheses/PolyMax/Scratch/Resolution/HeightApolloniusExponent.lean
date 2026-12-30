import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBlocks
import Max.Hypotheses.PolyMax.SignSpread.Rates

/-! # Paying the full marker deletion over all columns

The cost including n+1 columns is bounded by 2^49 N^26 when
N dominates the label counts and the total degree. At depth e each
column may have degree as large as 2^(e/128), with at most 2^(e/4)
rows lost in total for all sufficiently large n.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusExponent

open HeightApolloniusCoprime HeightApolloniusBlocks SignSpread Filter

set_option autoImplicit false

variable {N d n m e : ℕ}

private theorem up (one : 1 ≤ N) {a b : ℕ} (h : a ≤ b) : N^a ≤ N^b :=
  Nat.pow_le_pow_right one h

theorem count (one : 1 ≤ N) (hn : n ≤ N) (hd : d ≤ 12*N^2) :
    HeightApolloniusCount.price d n ≤ 2^22*N^13 := by
  have two : n^2 ≤ N^3 :=
    (Nat.pow_le_pow_left hn _).trans (up one (by decide))
  have three : n^3 ≤ N^3 := Nat.pow_le_pow_left hn _
  have small : n ≤ N^13 := hn.trans (by simpa using up one (show 1 ≤ 13 by decide))
  unfold HeightApolloniusCount.price Curve.budget
  rw [zero_add,mul_one]
  calc
    _ ≤ N^13 + (10*(12*N^2))^3*N^4*(N^3+N^3) :=
      Nat.add_le_add small (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left 10 hd) _)
          (Nat.pow_le_pow_left hn _)) (Nat.add_le_add three two))
    _ = 3456001*N^13 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)

theorem price_le (one : 1 ≤ N) (hn : n ≤ N) (hm : m ≤ N) (hd : d ≤ N) :
    price d n m ≤ 2^47*N^24 := by
  have wide : N ≤ N^2 := by simpa using up one (show 1 ≤ 2 by decide)
  have small : 1 ≤ N^2 := one.trans wide
  have deg : degree d ≤ 3*N^2 := by
    unfold degree
    have h := Nat.pow_le_pow_left hd 2
    omega
  have atlas : HeightApolloniusAtlas.cost (degree d) ≤ 2^5*N^4 := by
    unfold HeightApolloniusAtlas.cost
    refine (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left deg 2)).trans ?_
    rw [mul_pow,← pow_mul]
    exact (le_of_eq (by ring : 2*(3^2*N^(2*2)) = 18*N^4)).trans
      (Nat.mul_le_mul_right _ (by norm_num))
  have graph : HeightApolloniusComponents.graphs (degree d) n ≤ 2^19*N^6 := by
    unfold HeightApolloniusComponents.graphs HeightApolloniusBarrier.charge
    have cap : 2*(6*degree d + 2*(2*n) + 2) ≤ 48*N^2 := by omega
    refine (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left cap 3)).trans ?_
    rw [mul_pow,← pow_mul]
    exact (le_of_eq (by ring : 3*(48^3*N^(2*3)) = 331776*N^6)).trans
      (Nat.mul_le_mul_right _ (by norm_num))
  have max₁ := count one hn (by omega : degree d + 2 ≤ 12*N^2)
  have max₂ := count one hn (by omega : 2*degree d + 6 ≤ 12*N^2)
  refine (Nat.add_le_add (Nat.mul_le_mul atlas (Nat.mul_le_mul graph max₁))
    (Nat.mul_le_mul hm (Nat.mul_le_mul atlas (Nat.mul_le_mul graph max₂)))).trans ?_
  have free := Nat.mul_le_mul_left (2^46) (up one (by decide : 23 ≤ 24))
  convert Nat.add_le_add free (le_refl (2^46*N^24)) using 1 <;> first | rfl | ring

theorem polynomial (one : 1 ≤ N) (hn : n ≤ N) (hm : m ≤ N) (hd : d ≤ N) :
    (n+1)*loss d n m ≤ 2^49*N^26 := by
  have h : n+1 ≤ 2*N := by omega
  refine (Nat.mul_le_mul h (Nat.mul_le_mul hd
    (Nat.mul_le_mul_left 2 (price_le one hn hm hd)))).trans_eq ?_
  ring

theorem pay (he : 2048 ≤ e) (hn : n ≤ 2^(e/128)) (hm : m ≤ n) (hd : d ≤ 2^(e/128)) :
    (n+1)*loss d n m ≤ 2^(e/4) := by
  refine (polynomial (Nat.one_le_pow _ _ (by decide)) hn (hm.trans hn) hd).trans ?_
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem eventually_pay (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 2048 ≤ Rates.depth n d ∧ n ≤ 2^(Rates.depth n d/128) := by
  filter_upwards [Rate.poly 1 (64*d*128) 1 (by omega),
    eventually_ge_atTop (2048 * (64*d))] with n h hn
  rw [one_mul,pow_one,← Nat.div_div_eq_div_mul] at h
  exact ⟨(Nat.le_div_iff_mul_le (by omega : 0 < 64*d)).mpr hn,h⟩

end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusExponent
