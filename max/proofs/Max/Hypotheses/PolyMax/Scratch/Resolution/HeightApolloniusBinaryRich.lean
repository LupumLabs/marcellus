import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryFailure

/-! # A quantitative large independent set in every rich lane

Put e = ⌊n/(64d)⌋. On any one eligible lane with more than 2^(u+2)
positions, e/4 ≤ u ≤ e, one label set of size greater than
(1 − 1/m)u survives *all* allowed tests of subexponential degree.
Each test fails on more than 2^u/n actual positions. On finite
samples the larger quota |S|/(2n) is also available.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRich

open HeightApolloniusBinaryFailure HeightApolloniusQuotient HeightApolloniusRate
open HeightApolloniusBasis HeightApolloniusRayMix SignSpread SignSpread.Rates
open Set Filter

set_option autoImplicit false
noncomputable section

variable {d m n e u : ℕ} {D : ℕ → ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {S : Set Space} {j : Option Space}

def Rich (p : Fin n → Space) (S : Set Space) (r m u k : ℕ) :=
  ∃ U : Finset (Fin n), (m-1)*u < m*U.card ∧ Failure p S r k U

theorem room (sub : Slow D) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 2048 ≤ depth n d ∧
      n * fee n (D n) ≤ 2^(depth n d/4) ∧ n ≤ 2^(depth n d/4) := by
  have pos : 0 < 64*d*128 := by positivity
  filter_upwards [sub _ pos,Rate.poly 1 _ 1 pos,eventually_ge_atTop (2048*(64*d))]
    with n small lim many
  rw [one_mul,pow_one,← Nat.div_div_eq_div_mul] at lim
  rw [← Nat.div_div_eq_div_mul] at small
  have high : 2048 ≤ depth n d := (Nat.le_div_iff_mul_le (by omega : 0 < 64*d)).mpr many
  change n ≤ 2^(depth n d/128) at lim
  have bound := HeightApolloniusExponent.price_le Nat.one_le_two_pow lim
    (max_le Nat.one_le_two_pow lim) small
  refine ⟨high,(Nat.mul_le_mul lim bound).trans ?_,lim.trans ?_⟩
  · rw [← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem joint (sub : Slow D) (hd : 0 < d) (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : Fin n → Space) (q : Fin n → ℝ) J S, Seen p q J S →
      ∀ u, depth n d/4 ≤ u → u ≤ depth n d → ∀ k : ℕ,
      (↑(J.card*2^(u+1)+n*k) : ℕ∞) < S.encard → Rich p S (D n) m u k := by
  filter_upwards [room sub hd,demand sub hd hm] with n enough pay
  intro p q J S hit u low high k many
  let K := k+J.card*fee n (D n)
  obtain ⟨U,eq,ind⟩ := independent p S (D n) K
  refine ⟨U,?_,robust hit ind⟩
  rw [eq]
  apply pay p q J S hit u low high _ le_rfl
  refine lt_of_le_of_lt (Nat.cast_le.mpr ?_) many
  have lim := Nat.mul_le_mul_left J.card (enough.2.1.trans
    (Nat.pow_le_pow_right (by decide) low))
  unfold K
  rw [mul_add n,mul_left_comm n J.card,pow_succ,← mul_assoc J.card (2^u)]
  omega

theorem lane (sub : Slow D) (hd : 0 < d) (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : Fin n → Space) (q : Fin n → ℝ) j S,
      (∀ x ∈ S, HeightApolloniusRayMix.lane p q j x) →
      ∀ u, depth n d/4 ≤ u → u ≤ depth n d →
      (↑(2^(u+2) : ℕ) : ℕ∞) < S.encard → Rich p S (D n) m u (2^u/n) := by
  filter_upwards [joint sub hd hm] with n pay
  intro p q j S hit u lo hi many
  apply pay p q {j} S (fun x hx => ⟨j,Finset.mem_singleton_self _,hit x hx⟩) u lo hi
  refine lt_of_le_of_lt (Nat.cast_le.mpr ?_) many
  rw [Finset.card_singleton,one_mul,pow_succ,pow_succ]
  have := Nat.mul_div_le (2^u) n
  omega

theorem finite (sub : Slow D) (hd : 0 < d) (hm : 0 < m) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : Fin n → Space) (q : Fin n → ℝ) j (S : Finset Space),
      (∀ x ∈ S, HeightApolloniusRayMix.lane p q j x) →
      ∀ u, depth n d/4 ≤ u → u ≤ depth n d →
      2^(u+2) < S.card → Rich p S (D n) m u (S.card/(2*n)) := by
  filter_upwards [joint sub hd hm] with n pay
  intro p q j S hit u lo hi many
  apply pay p q {j} S (fun x hx => ⟨j,Finset.mem_singleton_self _,hit x hx⟩) u lo hi
  rw [encard_coe_eq_coe_finsetCard,Nat.cast_lt,Finset.card_singleton,one_mul]
  have few := Nat.mul_div_le S.card (2*n)
  rw [mul_assoc] at few
  rw [pow_succ] at many
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRich
