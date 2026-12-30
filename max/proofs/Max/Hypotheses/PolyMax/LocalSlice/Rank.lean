import Max.Hypotheses.PolyMax.LocalSlice.Reduction

/-! # Sharp rank bound for approximate recurrences of bounded moments

Finite-dimensional normal form data detect a bounded array provided the
errors in the two recurrences are sufficiently small relative to its supremum
norm. The tolerated error depends only on the leading pair.
-/

namespace Max.Hypotheses.PolyMax.LocalSlice

open Polynomial Module

set_option autoImplicit false
noncomputable section

variable {k : ℕ} {A B : ℂ[X]} {ε : ℝ}

/-- The errors are small compared with every uniform bound on the moments. -/
def Controlled (k : ℕ) (A B : ℂ[X]) (ε : ℝ) (m : Moments) : Prop :=
  (∃ M : ℝ, ∀ u v, ‖m u v‖ ≤ M) ∧
    ∀ M : ℝ, 0 ≤ M → (∀ u v, ‖m u v‖ ≤ M) → Error m k A (ε * M) ∧ Error m k B (ε * M)

/-- A tolerance at which the normal form tests still detect all controlled arrays. -/
def Stable (k : ℕ) (A B : ℂ[X]) (ε : ℝ) : Prop :=
  ∃ W : Remainder k, finrank ℂ (Tests W) = k ^ 2 ∧
    ∀ m, Controlled k A B ε m → tests W m = 0 → m = 0

theorem LeadingPair.stable (h : LeadingPair k A B) : ∃ ε > 0, Stable k A B ε := by
  obtain ⟨W, D, dim, pos, reduction⟩ := h.reduction
  let ε := 1 / (2 * D)
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε, he, W, dim, ?_⟩
  rintro m ⟨⟨C, hc⟩, small⟩ hz
  let S := Set.range fun x : ℕ × ℕ => ‖m x.1 x.2‖
  let M := sSup S
  have bdd : BddAbove S := ⟨C, by rintro _ ⟨x, rfl⟩; exact hc _ _⟩
  have upper (u v : ℕ) : ‖m u v‖ ≤ M := le_csSup bdd ⟨(u, v), rfl⟩
  have hm : 0 ≤ M := (norm_nonneg _).trans (upper 0 0)
  obtain ⟨a, b⟩ := small M hm upper
  have half : M ≤ D * (ε * M) := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    exact reduction m _ (mul_nonneg he.le hm) hz a b _ _
  rw [show D * (ε * M) = M / 2 by unfold ε; field_simp] at half
  funext u v
  exact norm_le_zero_iff.mp ((upper _ _).trans (by linarith))

/-- Any linear space of controlled arrays has dimension at most `k²`. -/
theorem Stable.rank {E : Type*} [AddCommGroup E] [Module ℂ E]
    (h : Stable k A B ε) (mom : E →ₗ[ℂ] Moments) (inj : Function.Injective mom)
    (controlled : ∀ e, Controlled k A B ε (mom e)) : finrank ℂ E ≤ k ^ 2 := by
  obtain ⟨W, dim, detect⟩ := h
  have injective : Function.Injective ((tests W).comp mom) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro e zero
    exact inj ((detect _ (controlled e) zero).trans (map_zero mom).symm)
  exact (LinearMap.finrank_le_finrank_of_injective injective).trans_eq dim

end
end Max.Hypotheses.PolyMax.LocalSlice
