import Max.Hypotheses.PolyMax.Challenge.Sheets.Budget

/-! # Cancellation at nonreal positions and the real record -/

namespace Max.Hypotheses.PolyMax.Challenge.Sheets.Cancellation

open Filter Topology Set
open Electrostatics Realization ComplexDegree

set_option autoImplicit false
noncomputable section

open Gluing ComplexDegree.Angular

variable {n B h : ℕ}

/-- The same uniform lower bound for every order, omitted edge and
off-site center on full fibers with real strengths. -/
def Uniform (n B : ℕ) : Prop :=
  ∀ (p : Fin n → Space) (q : Fin n → ℝ), General p → (∀ i, q i ≠ 0) →
    Full p (fun i => (q i : ℂ)) → ∀ (e : Equiv.Perm (Fin n)) (i : Fin n) (y : Space),
    (∀ j, y ≠ p j) → -(B:ℝ) ≤ nonrealMass p q e (Finset.univ.erase i) y

/-- Only integer fibers with no bounded relation. One spanning path per
array suffices, and only centers which are actual physical roots matter. -/
def Integer (n h B : ℕ) : Prop :=
  ∀ (u : Fin n → ℤ) (b : Fin n → Fin 3 → ℤ),
    General (latticeSite ∘ b) → (∀ i, u i ≠ 0) →
    DistinctSums h (fun i => (u i : ℝ)) → Full (latticeSite ∘ b) (fun i => (u i : ℂ)) →
    ∃ (e : Equiv.Perm (Fin n)) (i : Fin n), ∀ y,
      Equilibrium (latticeSite ∘ b) (fun j => (u j : ℝ)) y →
        -(B:ℝ) ≤ nonrealMass (latticeSite ∘ b) (fun j => (u j : ℝ)) e (Finset.univ.erase i) y

theorem Uniform.integer (bound : Uniform n B) (hn : 0 < n) (h : ℕ) : Integer n h B := by
  intro u b gp live _ full
  have act (i) : (u i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (live i)
  exact ⟨Equiv.refl _,⟨0,hn⟩,fun y hy => bound _ _ gp act
    (by simpa only [Complex.ofReal_intCast] using full) _ _ y hy.1⟩

theorem uniform_of_max (hn : 4 ≤ n) (le : patterns n * 2 * maxCount n ≤ B) : Uniform n B := by
  intro p q gp live full e i y away
  exact Budget.lower le (real_upper e i away (Budget.signed_le gp live full))
    (path_split gp hn live full e i y)

theorem Integer.max_le (bound : Integer n h B) (hn : 4 ≤ n) :
    4 * maxCount n ≤ regions n * ((n-1) * (9 * (n-1) * (n-2) + 16) + 4*B) := by
  by_cases zero : maxCount n = 0
  · simp [zero]
  obtain ⟨C,ok,gen,full,num⟩ := record (show 0 < n by omega) h
  obtain ⟨e,i,lower⟩ := bound C.charges C.sites gen ok.valid.2.2.1 ok.sums
    (by simpa only [charges,Complex.ofReal_intCast] using full)
  obtain ⟨y,hy,le⟩ := witness (by omega) gen.injective full e (Finset.univ.erase i)
    (by rw [num]; omega)
  have low : -(B:ℝ) ≤ nonrealMass (sites C) (charges C) e (Finset.univ.erase i) y :=
    lower y hy
  have live (j) : charges C j ≠ 0 := Int.cast_ne_zero.mpr (ok.valid.2.2.1 j)
  have eq := path_split gen hn live full e i y
  rw [num] at le
  exact Budget.count le low eq

end
end Max.Hypotheses.PolyMax.Challenge.Sheets.Cancellation
