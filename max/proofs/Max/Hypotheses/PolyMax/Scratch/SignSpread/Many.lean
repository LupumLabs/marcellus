import Max.Hypotheses.PolyMax.Scratch.SignSpread.Rates

/-! # Linear common reversals and exponentially many initial roots

A failure of the proposed bound at denominator d forces a regular
integer maximizer with one signing exhibiting a rectangular set of
transport failures. The common set of labels has size
floor(n / (16 d (⌈log₂(32 d)⌉ + 1))). The population leaves enough
slack to localize at exponentially high precision.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Many

open Filter Electrostatics Challenge Chamber Height Cube Physical

set_option autoImplicit false
noncomputable section

open Obstruction Rate Rates Transport

variable {n d k : ℕ} {a : Fin n → ℤ} {b : Fin n → Fin 3 → ℤ}

theorem heavy (hn : 0 < n) (hk : 0 < k) (h : Instance a b)
    (high : 2^k * (2*n^3+n*2^k) < maxCount n) :
    ∃ s, s.card < n-k ∧ 2^k < population a b s ∧
      k * population a b s < loss (population a b) s := by
  by_contra! bad
  have upper := Loss.threshold (Obstruction.total hn h) hk bad
  exact high.not_ge (h.initial.symm.le.trans upper)

def Block (p : Fin n → Space) (q : Fin n → ℝ) (L : Vertex n) (T : Finset Space) : Prop :=
  ∀ x ∈ T, Nondegenerate p q x ∧ ∀ i ∈ L, ¬ Carries p q i x

theorem necessary (hd : 0 < d) : ∀ᶠ n : ℕ in atTop, 2^(n/d) < maxCount n →
    ∀ {a : Fin n → ℤ} {b : Fin n → Fin 3 → ℤ}, Instance a b →
    ∃ (s L : Vertex n) (T : Finset Space), s.card < n-allowance n d ∧
      L.card = labels n d ∧ L ⊆ sᶜ ∧ 2^(8*depth n d) < T.card ∧
      Block (latticeSite ∘ b) (change (fun i => (a i : ℝ)) s) L T := by
  filter_upwards [Rate.cost hd,Rates.eventual 0 hd] with n price rate
  intro high a b inst
  obtain ⟨hn,big,_,_⟩ := rate
  have small := price.2.trans_lt high
  obtain ⟨s,fresh,large,fail⟩ := heavy (by omega : 0 < n) price.1 inst small
  obtain ⟨L,T,len,sub,fee,ok⟩ := Failure.common inst.regular (by omega) (Rates.scale hd hn)
    (Rates.small n d) fail
  refine ⟨s,L,T,fresh,len,sub,?_,ok⟩
  exact Nat.lt_of_mul_lt_mul_left ((paid big).trans_lt (large.trans fee))

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Many
