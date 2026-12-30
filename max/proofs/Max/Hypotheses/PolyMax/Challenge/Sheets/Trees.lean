import Max.Hypotheses.PolyMax.Challenge.Sheets.Budget
import Max.Hypotheses.PolyMax.ComplexDegree.Forest.Complete

/-! # Spanning trees chosen at a physical equilibrium -/

namespace Max.Hypotheses.PolyMax.Challenge.Sheets.Trees

open Filter Topology Set
open Electrostatics Realization ComplexDegree

set_option autoImplicit false
noncomputable section

open Gluing ComplexDegree.Forest

variable {n h B : ℕ}

/-- The root reports no parity. Every other site tests its parent edge.
In the uniform condition each edge can have its own off-site center. -/
def Uniform (n B : ℕ) : Prop :=
  ∀ (p : Fin n → Space) (q : Fin n → ℝ), General p → (∀ i, q i ≠ 0) →
    Full p (fun i => (q i : ℂ)) → ∀ (o : Fin n) (b : Fin n → Fin n),
    Acyclic id b (Finset.univ.erase o) → ∀ y, (∀ i j, y i ≠ p j) →
    -(B:ℝ) ≤ nonrealMass p q b (Finset.univ.erase o) y

/-- One tree per center suffices on the full integer family. The tree
may depend on all the lifts. The common center must be a physical root. -/
def Adaptive (n h B : ℕ) : Prop :=
  ∀ (u : Fin n → ℤ) (a : Fin n → Fin 3 → ℤ),
    General (latticeSite ∘ a) → (∀ i, u i ≠ 0) →
    DistinctSums h (fun i => (u i : ℝ)) → Full (latticeSite ∘ a) (fun i => (u i : ℂ)) →
    ∀ y, Equilibrium (latticeSite ∘ a) (fun j => (u j : ℝ)) y →
      ∃ (o : Fin n) (b : Fin n → Fin n), Acyclic id b (Finset.univ.erase o) ∧
        -(B:ℝ) ≤ nonrealMass (latticeSite ∘ a) (fun j => (u j : ℝ)) b
          (Finset.univ.erase o) (fun _ => y)

theorem star (o : Fin n) : Acyclic id (fun _ => o) (Finset.univ.erase o) := by
  refine of_parent (fun i => if i = o then 0 else 1) Function.injective_id.injOn ?_
  exact fun i hi => by simp [(Finset.mem_erase.mp hi).1]

theorem Uniform.adaptive (bound : Uniform n B) (hn : 0 < n) (h : ℕ) :
    Adaptive n h B := by
  intro u a gp live _ full y eq
  have act (i) : (u i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (live i)
  let o : Fin n := ⟨0,hn⟩
  exact ⟨o,_,star o,bound _ _ gp act (by simpa only [Complex.ofReal_intCast] using full)
    _ _ (star o) (fun _ => y) (fun _ => eq.1)⟩

private theorem tree_split {p : Fin n → Space} {q : Fin n → ℝ}
    (gp : General p) (hn : 4 ≤ n) (live : ∀ i, q i ≠ 0)
    (full : Full p (fun i => (q i : ℂ))) {o : Fin n} {b : Fin n → Fin n}
    (tree : Acyclic id b (Finset.univ.erase o)) (y : Fin n → Space) :
    4 * (realMass p q b (Finset.univ.erase o) y + nonrealMass p q b (Finset.univ.erase o) y) =
      ((n-1:ℕ) : ℝ) * (9 * (n-1:ℕ) * (n-2:ℕ) + 16) := by
  have eq := Forest.split gp hn live full tree y
  rw [Finset.card_erase_of_mem (Finset.mem_univ o),Finset.card_univ,Fintype.card_fin,
    show n-(n-1) = 1 by omega,pow_one] at eq
  linear_combination eq / 2

theorem uniform_of_max (hn : 4 ≤ n) (le : Angular.patterns n * 2 * maxCount n ≤ B) :
    Uniform n B := by
  intro p q gp live full o b tree y away
  have mass := real_upper tree away (Budget.signed_le gp live full)
  rw [Finset.card_erase_of_mem (Finset.mem_univ o),Finset.card_univ,Fintype.card_fin,
    show n-(n-1) = 1 by omega,pow_one] at mass
  exact Budget.lower le (by exact_mod_cast mass) (tree_split gp hn live full tree y)

theorem Adaptive.max_le (bound : Adaptive n h B) (hn : 4 ≤ n) :
    4 * maxCount n ≤ Angular.regions (n*n) * ((n-1) * (9 * (n-1) * (n-2) + 16) + 4*B) := by
  by_cases zero : maxCount n = 0
  · simp [zero]
  obtain ⟨C,ok,gen,full,num⟩ := record (show 0 < n by omega) h
  have live (j) : charges C j ≠ 0 := Int.cast_ne_zero.mpr (ok.valid.2.2.1 j)
  obtain ⟨y,hy,le⟩ := simultaneous (by omega) gen.injective full (by rw [num]; omega)
  obtain ⟨o,b,tree,low⟩ := bound C.charges C.sites gen ok.valid.2.2.1 ok.sums
    (by simpa only [charges,Complex.ofReal_intCast] using full) y hy
  rw [num] at le
  exact Budget.count (le _ _ tree) low (tree_split gen hn live full tree (fun _ => y))

end
end Max.Hypotheses.PolyMax.Challenge.Sheets.Trees
