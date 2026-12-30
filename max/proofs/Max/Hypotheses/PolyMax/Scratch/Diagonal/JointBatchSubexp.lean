import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchGrowth

/-! # Sublinear vetoes and subexponential reciprocal coverage suffice

The row set and admissible witness may depend on the rate being
tested. A fixed choice of sequences with the two stated small-loss
conditions is a sufficient special case.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSubexp

open Electrostatics Challenge JointWeakDeleteGeneric JointMixedStar
open JointBatchGate JointBatchOdds Filter
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {n m M k R a J K H D B A P U C L d : ℕ}

def Target (M k R a J K B : ℕ) :=
  ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, ∃ H D : ℕ, H ≤ n/d ∧ 0 < D ∧ D ≤ 2^(n/d) ∧
    Witness n M k R a J K H D B

theorem room (hd : 0 < d) (large : 64*d ≤ n) (low : H ≤ n/(16*d))
    (price : D ≤ 2^(n/(16*d))) : 9*H+24 ≤ n ∧ 2*D*factor H ≤ 2^(n/d) := by
  have h : 16*(n/(16*d)) ≤ n/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [mul_assoc,mul_left_comm]
    exact Nat.div_mul_le_self _ _
  have cap := Nat.div_le_self n d
  have b : 3 ≤ n/(16*d) := (Nat.le_div_iff_mul_le (by omega : 0 < 16*d)).mpr
    (by omega)
  have long : 64 ≤ n := by omega
  refine ⟨by omega,?_⟩
  rw [factor]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 price)).trans
  rw [show 2*2^(n/(16*d))*(16*2^H) = 2^(n/(16*d)+H+5) by rw [pow_add,pow_add]; ring]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem subexp (h : Target M k R a J K B) : SignSpread.Rate.Subexp := by
  obtain ⟨C,pay⟩ := JointBatchGate.step B
  apply JointBatchGrowth.subexp (C := C)
  intro d hd
  filter_upwards [h (16*d) (by omega),eventually_ge_atTop (64*d),
    eventually_ge_atTop 200000000] with n ok large high
  obtain ⟨H,D,low,hd',price,wit⟩ := ok
  obtain ⟨big,le⟩ := room hd large low price
  exact ⟨_,le,pay high big hd' wit⟩

theorem sequences {v f : ℕ → ℕ}
    (sublinear : ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, v n ≤ n/d)
    (rare : ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, f n ≤ 2^(n/d))
    (ok : ∀ᶠ n : ℕ in atTop, 0 < f n ∧ Witness n M k R a J K (v n) (f n) B) :
    SignSpread.Rate.Subexp := by
  apply subexp (M := M) (k := k) (R := R) (a := a) (J := J) (K := K) (B := B)
  intro d hd
  filter_upwards [sublinear d hd,rare d hd,ok] with n hv hf good
  exact ⟨v n,f n,hv,good.1,hf,good.2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBatchSubexp
