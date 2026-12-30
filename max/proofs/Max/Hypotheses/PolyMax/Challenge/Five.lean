import Max.Hypotheses.PolyMax.Balance.Eight.Regular
import Max.Hypotheses.PolyMax.Challenge.Minimal
import Max.Hypotheses.PolyMax.Challenge.Model

/-! # The sharp five-site count for R1.H2

The upper bound is attained by a globally regular array of integer
charges at integer sites. The boxes certify eight distinct regular
roots. The continuation argument separately proves that eight lie off
the plane and that every equilibrium is regular.
-/

namespace Max.Hypotheses.PolyMax.Challenge

open Electrostatics Set

set_option autoImplicit false
noncomputable section

theorem outside_eight :
    ∃ C : Certificate 5 8, C.Valid ∧
      (∀ i, 0 < charges C i * Balance.Eight.strengths i) ∧ (∑ i, charges C i) ≠ 0 ∧
      (∀ x ∈ equilibria (charges C) (sites C),
        HasNondegenerateHessianAt (potential (charges C) (sites C)) x) ∧
      ¬ Collinear ℝ (range (sites C)) ∧ affineSpan ℝ (range (sites C)) ≠ ⊤ ∧
      (outside (charges C) (sites C)).encard = 8 := by
  obtain ⟨C,pass,sign,mass,reg,y,inj,hy⟩ := Balance.Eight.certified
  have hp : Function.Injective (sites C) := latticeSite_injective.comp pass.2.1
  have nz (i) : charges C i ≠ 0 := Int.cast_ne_zero.mpr (pass.2.2.1 i)
  have hess : ∀ x ∈ equilibria (charges C) (sites C),
      HasNondegenerateHessianAt (potential (charges C) (sites C)) x :=
    fun x hx => (mem_nondegenerate_iff.mpr (reg x (mem_iff.mp hx))).2
  have first : y 0 ∈ isolatedLocus (sites C) (charges C) :=
    ⟨(hy 0).1.1,(hy 0).1.isolated.mono fun _ h eq => h eq.2⟩
  have miss := (hy 0).2
  refine ⟨C,pass,sign,mass,hess,Balance.noncollinear_of_isolated hp first miss,
    fun eq => miss (eq.symm ▸ AffineSubspace.mem_top ℝ Space _),
    le_antisymm (outside_five le_rfl nz hess) ?_⟩
  rw [outside_eq]
  have sub : range y ⊆ {x | Equilibrium (sites C) (charges C) x ∧
      x ∉ affineSpan ℝ (range (sites C))} :=
    range_subset_iff.mpr fun j => ⟨(hy j).1.1,(hy j).2⟩
  simpa using inj.encard_range.trans (encard_mono sub)

/-- The maximum over the original five-site inputs, with global
regularity and the two span hypotheses exactly as in R1.H2. -/
theorem outside_maximum_five :
    IsGreatest {k : ℕ∞ | ∃ (q : Fin 5 → ℝ) (p : Fin 5 → Space),
      Function.Injective p ∧ (∀ i, q i ≠ 0) ∧
      (∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) ∧
      ¬ Collinear ℝ (range p) ∧ affineSpan ℝ (range p) ≠ ⊤ ∧
      (outside q p).encard = k} 8 := by
  obtain ⟨C,pass,_,_,reg,nc,off,size⟩ := outside_eight
  refine ⟨⟨charges C,sites C,latticeSite_injective.comp pass.2.1,
    fun i => Int.cast_ne_zero.mpr (pass.2.2.1 i),reg,nc,off,size⟩,?_⟩
  rintro _ ⟨q,p,_,nz,good,_,_,rfl⟩
  exact outside_five le_rfl nz good

end
end Max.Hypotheses.PolyMax.Challenge
