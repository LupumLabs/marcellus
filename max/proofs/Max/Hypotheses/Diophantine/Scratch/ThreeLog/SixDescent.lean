import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixStep

/-! # Four-term valuation bound by dimension descent

The largest height budget pays for the final determinant in whichever
dimension terminates the descent. Each primitive normalization charges
at most n further digits. No rank hypothesis on the bases is needed.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixDescent

open SixSchedule SixMatrix SixPrimitive SixStep

set_option autoImplicit false
noncomputable section

variable {p s n H A B d : ℕ} [Fact p.Prime]

def Target (d p : ℕ) [Fact p.Prime] (s n H B : ℕ) : Prop :=
  ∀ (γ : Roots d) (c : Keys d), Data p s n H γ c →
    padicValRat p (form γ c - 1) < ((s * V n B + (d + 1) * n : ℕ) : ℤ)

theorem grow (h : H ≤ B) : V n H ≤ V n B :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _))

theorem descend (hs : 0 < s) (even : p = 2 → 2 ≤ s) (inc : H ≤ B)
    (step : Step d p s n H A) (ih : Target d p s n A B) : Target (d + 1) p s n H B := by
  intro γ c h
  obtain ⟨β, b, h', prim, pivot, loss⟩ := normalize hs even h
  rcases step β b h' prim pivot with low | ⟨δ, a, hd, le⟩
  · have v : padicValRat p (form β b - 1) < ((s * V n B : ℕ) : ℤ) :=
      lt_of_lt_of_le low (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (grow inc)))
    rw [Nat.add_mul (d + 1) 1 n, one_mul]
    omega
  have v := ih δ a hd
  rw [Nat.add_mul (d + 1) 1 n, one_mul]
  omega

theorem last (hs : 0 < s) (even : p = 2 → 2 ≤ s) (hn : 16 ≤ n) (hh : 0 < H)
    (size : H ≤ 2 ^ n) : Target 0 p s n H H := by
  intro γ c h
  obtain ⟨β, b, h', _, pivot, loss⟩ := normalize hs even h
  have v := one hs hn hh size h' pivot
  unfold Low at v
  omega

/-- The complete explicit estimate with free positive height budgets. -/
theorem bound (hs : 0 < s) (even : p = 2 → 2 ≤ s) (hn : 16 ≤ n) (hh : 0 < H)
    (ha : H ≤ A) (hb : A ≤ B) (size : B ≤ 2 ^ n)
    (first : 2 * H * q n H ^ 3 ≤ A) (next : 2 * A * (A * L n ^ 2) ≤ B)
    {γ : Roots 3} {c : Keys 3} (h : Data p s n H γ c) :
    padicValRat p (form γ c - 1) < ((s * V n B + 4 * n : ℕ) : ℤ) := by
  have pa := hh.trans_le ha
  have pb := pa.trans_le hb
  have t₀ := last (p := p) hs even hn pb size
  have t₁ := descend hs even le_rfl (two hs hn pb size) t₀
  have t₂ := descend hs even hb (three hs hn pa (hb.trans size) hb next) t₁
  have t₃ := descend hs even (ha.trans hb)
    (four hs hn hh (ha.trans (hb.trans size)) ha first) t₂
  exact t₃ γ c h

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixDescent
