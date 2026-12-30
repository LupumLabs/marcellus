import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBits
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRate

/-! # Large companion subsets require many independent reference radii

For every subexponential degree budget and every positive m,
eventually every subset of the starting rows of size greater than
2^u, for u between floor(e/4) and e, requires strictly more than
(1−1/m)u reference radii. The frame may depend on the subset,
including its reference positions. The denominator alternative
is explicit. No claim of formal function-field independence on
a finite set is made.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusDemandBits

open SignSpread SignSpread.DeleteWitness SignSpread.Rates HeightApolloniusRate
open HeightApolloniusOrientation HeightApolloniusMissing HeightApolloniusCompression
open HeightApolloniusBits Electrostatics Filter

set_option autoImplicit false
noncomputable section

variable {n b d h u m e : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {F : Frame n b d} {S : Finset Space}

def Valid (F : Frame n b d) (p : Fin n → Space) (S : Finset Space) :=
  (∀ y ∈ S, Law F p y) ∧ (Primitive F ∨ ∀ y ∈ S, Live F y)

theorem cost (ok : Valid F p S) (root : ∀ y ∈ S, Nondegenerate p q y) :
    S.card ≤ bound n b d := by
  rcases ok.2 with red | guards
  · exact HeightApolloniusCompression.finite red ok.1 root
  exact (HeightApolloniusPattern.all guards ok.1 root).trans (Nat.le_add_right ..)

theorem needed (ok : Valid F p S) (root : ∀ y ∈ S, Nondegenerate p q y) (big : 2^u < S.card)
    (room : 49+25*h ≤ u) (hn : n ≤ 2^h) (hd : d ≤ 2^h) (un : u ≤ n) :
    u < b+23+12*h := by
  by_contra! small
  have hb : b ≤ 2^h := (show b ≤ u by omega).trans (un.trans hn)
  apply big.not_ge
  refine ((cost ok root).trans (bits hn hb hd)).trans ?_
  have step : 2^(u-1)+2^(u-1) = (2:ℕ)^u := by
    rw [← mul_two,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ u)]
  exact (Nat.add_le_add (Nat.pow_le_pow_right (by decide) (by omega : b+22+12*h ≤ u-1))
    (Nat.pow_le_pow_right (by decide) (by omega : 48+25*h ≤ u-1))).trans_eq step

theorem ratio (hm : 0 < m) (he : 2048*m ≤ e) (hu : e/4 ≤ u)
    (cap : u < b+23+12*(e/(128*m))) : (m-1)*u < m*b := by
  have pay := Nat.mul_div_le e (128*m)
  rw [mul_assoc] at pay
  have le := Nat.mul_lt_mul_of_pos_left cap hm
  rw [mul_add,mul_add,mul_left_comm m 12,mul_comm m 23] at le
  rw [Nat.sub_mul,one_mul]
  have base := Nat.le_mul_of_pos_left u hm
  omega

theorem all {D : ℕ → ℕ} (slow : Slow D) (hd : 0 < d) (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ A : Table n, Hard A d →
      ∀ S ⊆ A.T, ∀ u, depth n d/4 ≤ u → u ≤ depth n d → 2^u < S.card →
      ∀ r ≤ D n, ∀ b : ℕ, ∀ F : Frame n b r, Valid F A.p S → (m-1)*u < m*b := by
  have pos : 0 < 64*d*(128*m) := by positivity
  filter_upwards [slow _ pos,Rate.poly 1 _ 1 pos,
    eventually_ge_atTop (2048*m*(64*d))] with n low enough scale
  rw [one_mul,pow_one,← Nat.div_div_eq_div_mul] at enough
  rw [← Nat.div_div_eq_div_mul] at low
  intro inst A hard U sub k uk ku pop r hr a G ok
  have he : 2048*m ≤ depth n d := (Nat.le_div_iff_mul_le (by omega : 0 < 64*d)).mpr scale
  have room : 49+25*(depth n d/(128*m)) ≤ k := by
    have div : depth n d/(128*m) ≤ depth n d/128 :=
      Nat.div_le_div_left (by omega) (by decide)
    omega
  exact ratio hm he uk (needed ok (fun x hx => (hard.2.2.2.2.2.2.2 x (sub hx)).1)
    pop room enough (hr.trans low) (ku.trans (Nat.div_le_self ..)))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusDemandBits
