import Max.Hypotheses.PolyMax.Scratch.Resolution.BudgetMaximum
import Max.Hypotheses.PolyMax.Scratch.Resolution.PrecisionSigns

/-! # Simultaneous weighted bounds on the sign cube

One regular representative of bounded integer height attains the
physical maximum at the all-true mask. Its other signings, with the
same sites and absolute strengths, obey the same rank estimate.
Ranks depend on the signing, while the depth and coefficient do not.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BudgetSigns

open Electrostatics Challenge Chamber Height PrecisionSigns

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {u : Fin n → ℤ} {a : Fin n → Fin 3 → ℤ}

/-- Recover the all-true reference model without changing the representative. -/
theorem reference (w : Witness u a) : BudgetMaximum.Model u a := by
  have good := w.regular.good
  have inj : Function.Injective (latticeSite ∘ a) := good.injective
  have m : (∑ i, (u i : ℝ)) ≠ 0 := good.mass
  exact ⟨Function.Injective.of_comp inj,fun i => Int.cast_ne_zero.mp (good.active i),
    by exact_mod_cast m,good.regular,w.small,w.box,w.initial⟩

theorem live (w : Witness u a) (s : Sheet.Signs n) :
    ∃ i, Sheet.charges (fun i => (u i : ℝ)) s i ≠ 0 :=
  ⟨0,(w.regular s).active _⟩

/-- A different occupied component tree for each signing of the same array. -/
def rank (w : Witness u a) (s : Sheet.Signs n) :=
  Budget.occupied (latticeSite ∘ a) (live w s) (Precision.depth n)

omit [NeZero n] in
theorem count (u : Fin n → ℤ) (a : Fin n → Fin 3 → ℤ) (s : Sheet.Signs n) :
    spectrum (parameters (latticeSite ∘ a) (fun i => (u i : ℝ))) s =
      {x | Equilibrium (latticeSite ∘ a) (Sheet.charges (fun i => (u i : ℝ)) s) x}.encard := by
  apply congrArg Set.encard
  exact Set.ext fun _ => Challenge.mem_iff

theorem simultaneous :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] {u : Fin n → ℤ} {a : Fin n → Fin 3 → ℤ}
      (w : Witness u a) (s : Sheet.Signs n),
      spectrum (parameters (latticeSite ∘ a) (fun i => (u i : ℝ))) s ≤
        ↑(C*n * (1024*n^2+1)^(2 * rank w s) : ℕ) := by
  obtain ⟨C,bd⟩ := Budget.weighted
  refine ⟨C,?_⟩
  intro n _ u a w s
  rw [count,pow_mul]
  exact bd _ (live w s) _ _ (Set.Subset.refl _) (w.separated s)

theorem maximum :
    ∃ C : ℕ, ∀ (n : ℕ) (hn : 0 < n),
      letI : NeZero n := ⟨hn.ne'⟩
      ∃ (u : Fin n → ℤ) (a : Fin n → Fin 3 → ℤ) (w : Witness u a),
        spectrum (parameters (latticeSite ∘ a) (fun i => (u i : ℝ))) (fun _ => true) =
          maxCount n ∧
        ∀ s, spectrum (parameters (latticeSite ∘ a) (fun i => (u i : ℝ))) s ≤
          ↑(C*n * (1024*n^2+1)^(2 * rank w s) : ℕ) := by
  obtain ⟨C,bd⟩ := simultaneous
  refine ⟨C,?_⟩
  intro n hn
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨u,a,w⟩ := PrecisionSigns.maximum n hn
  refine ⟨u,a,w,?_,bd w⟩
  have id : Sheet.charges (fun i => (u i : ℝ)) (fun _ => true) = fun i => (u i : ℝ) := by
    ext i
    simp [Sheet.charges,Sheet.polarity]
  rw [count,id]
  exact w.initial

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BudgetSigns
