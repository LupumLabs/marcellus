import Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneSmall

/-! # Uniform valuation bound for two rational principal bases

No full multiplicative independence assumption is necessary. Both bases must
differ from one and the particular signed product must be nontrivial. The
pair is primitive, with either sign allowed and either component possibly
zero. Primitivity supplies the unit used by the large pair construction.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneBound

open OneGrid OneSchedule OneUnit OneProject
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

variable {p s n B : ℕ} [hp : Fact p.Prime] {b : Pair} {α β : ℚ} {S : RealLogSpec}

structure Data (S : RealLogSpec) (p : ℕ) [Fact p.Prime] (s n B : ℕ) (α β : ℚ) (b : Pair) :
    Prop where
  depth : 0 < s
  large : 20 ≤ n
  pos : 0 < B
  ceil : S.L (2 * B) ≤ n
  first : 0 < α
  second : 0 < β
  one : α ≠ 1
  two : β ≠ 1
  principal₁ : Principal p s α
  principal₂ : Principal p s β
  height_le : ratHeight S α + ratHeight S β ≤ height n
  bound : OneGrid.norm b ≤ B
  primitive : IsCoprime b.1 b.2
  nontrivial : form b α β ≠ 1

theorem chosen (h : Data S p s n B α β b) (unit : ¬(p : ℤ) ∣ b.2) :
    padicValRat p (form b α β - 1) < (cutoff s n : ℤ) := by
  rcases lt_or_ge (OneGrid.norm b) (side n) with small | large
  · exact OneSmall.low S h.depth h.large h.first h.second h.nontrivial h.height_le small
  obtain ⟨e, he⟩ := OneClear.minor h.first h.second h.two h.primitive large (size h.large)
  by_contra! high
  have dv := OneValuation.integer h.depth h.principal₁ h.principal₂ unit h.nontrivial high e
  have lo := OneCompare.lower S hp.out.two_le h.depth he dv
  exact (OneCompare.upper S h.large h.pos h.ceil h.bound h.height_le he).not_ge lo

theorem swap (h : Data S p s n B α β b) : Data S p s n B β α b.swap := by
  refine ⟨h.depth, h.large, h.pos, h.ceil, h.second, h.first, h.two, h.one,
    h.principal₂, h.principal₁, ?_, ?_, h.primitive.symm, ?_⟩
  · rw [add_comm]
    exact h.height_le
  · simpa only [OneGrid.norm, Prod.fst_swap, Prod.snd_swap, max_comm] using h.bound
  simpa only [form, Prod.fst_swap, Prod.snd_swap, mul_comm] using h.nontrivial

theorem valuation (h : Data S p s n B α β b) :
    padicValRat p (form b α β - 1) < (cutoff s n : ℤ) := by
  by_cases bad : (p : ℤ) ∣ b.2
  · have u : ¬(p : ℤ) ∣ b.1 := by
      intro d
      obtain ⟨r, t, e⟩ := h.primitive
      apply (Nat.prime_iff_prime_int.mp hp.out).not_dvd_one
      rw [← e]
      exact dvd_add (dvd_mul_of_dvd_right d r) (dvd_mul_of_dvd_right bad t)
    simpa only [form, Prod.fst_swap, Prod.snd_swap, mul_comm] using chosen (swap h) u
  exact chosen h bad

theorem quartic (h : Data S p s n B α β b) :
    padicValRat p (form b α β - 1) < (s : ℤ) * 160000000000000000 * n ^ 4 := by
  refine (valuation h).trans_le ?_
  have h₁ : cutoff s n ≤ s * 160000000000000000 * n ^ 4 := by
    rw [cutoff, OneSchedule.quartic, mul_assoc s]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  exact_mod_cast h₁

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneBound
