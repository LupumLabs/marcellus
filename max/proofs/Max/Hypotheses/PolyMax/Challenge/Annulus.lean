import Max.Hypotheses.PolyMax.Challenge.Annulus.Obstruction
import Max.Hypotheses.PolyMax.Challenge.Maximum

/-! # The height obstruction for extremal Maxwell arrays -/

namespace Max.Hypotheses.PolyMax.Challenge

open Filter Set

set_option autoImplicit false
noncomputable section

namespace Grid

variable {n : ℕ}

/-- The full integer input exceeds the proposed common height. -/
def Tall (b : Fin n → Fin 3 → ℤ) (p : Fin n → ℤ) (H : ℝ) : Prop :=
  (∃ i j, H < |(b i j : ℝ)|) ∨ ∃ i, H < |(p i : ℝ)|

/-- The integer reduction counts the regular subset of a possibly singular system. -/
theorem necessary {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (b : Fin n → Fin 3 → ℤ) (p : Fin n → ℤ),
        Function.Injective b → (∀ j, p j ≠ 0) → GeneralPosition (latticeSite ∘ b) →
        (⌊Real.exp (ε*n)⌋₊ : ℕ∞) <
          (nondegenerateEquilibria (fun i => (p i : ℝ)) (latticeSite ∘ b)).encard →
        Tall b p (Real.exp (δ * (n:ℝ)^((1:ℝ)/3))) := by
  obtain ⟨δ,pos,obs⟩ := obstruction hε
  refine ⟨δ,pos,?_⟩
  filter_upwards [obs] with n h
  intro b p inj active gp many
  have iso := many.trans_le (encard_mono (le_isolated _ (Subset.refl _)))
  rcases h b (fun i => (p i:ℝ)) inj (fun j => Int.cast_ne_zero.mpr (active j)) gp iso with
    big|spread
  · exact Or.inl big
  have nz := (mul_nonneg pos.le (Nat.cast_nonneg n)).trans_lt spread
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (Nat.cast_pos.mp nz)
  obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hj).2
  exact Or.inr ⟨i,(le_mul_of_one_le_right (Real.exp_pos _).le
    (show (1:ℝ) ≤ |(p j : ℝ)| by exact_mod_cast Int.one_le_abs (active j))).trans_lt hi⟩

/-- At any fixed exponential rate it suffices to test tall, globally regular,
nonneutral integer arrays with an arbitrary bounded-relation exclusion. -/
theorem record_iff {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ h : ℕ,
      let H := Real.exp (δ * (n:ℝ)^((1:ℝ)/3))
      let k := ⌊Real.exp (ε*n)⌋₊
      k < maxCount n ↔
        ∃ (m : ℕ) (C : Certificate n m), k < m ∧ C.Valid ∧
          RegularPosition (sites C) (charges C) ∧ DistinctSums h (charges C) ∧
          (∑ j, charges C j) ≠ 0 ∧ Tall C.sites C.charges H := by
  obtain ⟨δ,pos,obs⟩ := necessary hε
  refine ⟨δ,pos,?_⟩
  filter_upwards [obs,eventually_gt_atTop 0] with n test hn
  intro h H k
  constructor
  · intro large
    obtain ⟨C,valid,reg,sums,mass,size⟩ := maxCount_certified h hn
    have many : (k : ℕ∞) < (equilibria (charges C) (sites C)).encard := by
      rw [size]
      exact_mod_cast large
    have nd : equilibria (charges C) (sites C) ⊆ nondegenerateEquilibria (charges C) (sites C) :=
      fun x hx => ⟨hx,reg.regular x hx⟩
    exact ⟨_,C,large,valid,reg,sums,mass,test C.sites C.charges valid.2.1 valid.2.2.1
      reg.position (many.trans_le (encard_mono nd))⟩
  rintro ⟨m,C,large,valid,reg,_,_,_⟩
  have le := (certified valid).trans ((encard_mono (le_isolated _ (Subset.refl _))).trans
    (isolated_le_maxCount reg.injective reg.active))
  exact large.trans_le (ENat.coe_le_coe.mp le)

end Grid

end
end Max.Hypotheses.PolyMax.Challenge
