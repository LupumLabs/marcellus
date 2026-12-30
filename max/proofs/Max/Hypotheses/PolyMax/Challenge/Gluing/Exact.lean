import Max.Hypotheses.PolyMax.Challenge.Gluing.Exhaust
import Max.Hypotheses.PolyMax.Challenge.Gluing.Exterior
import Max.Hypotheses.PolyMax.Lift

/-! # Exact additivity of equilibrium counts for regular arrays -/

namespace Max.Hypotheses.PolyMax.Challenge.Gluing

open Electrostatics Filter Topology

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin (n+1) → Space} {q : Fin (n+1) → ℝ}
  {b : Fin m → Space} {r : Fin m → ℝ} {t : ℝ} {x y : Space}

open Set

private theorem finite_of_regular {ι : Type*} [Fintype ι] {a : ι → Space} {w : ι → ℝ}
    (reg : ∀ x, Equilibrium a w x → Nondegenerate a w x) :
    {x | Equilibrium a w x}.Finite := by
  refine (isolated_equilibria_finite a w).1.subset ?_
  intro x hx
  exact ⟨hx,(reg x hx).isolated.mono fun _ h eq => h eq.2⟩

/-- For every sufficiently small positive scale, the equilibrium set is
in bijection with the disjoint sum of the two original equilibrium sets.
The substituted array remains globally regular. -/
theorem exact_branches (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (hb : Function.Injective b) (hr : ∀ j, r j ≠ 0) (mass : ∑ i, r i = q 0)
    (far : (∑ i, q i) ≠ 0 ∨ (∑ i, q i • p i) ≠ 0)
    (old : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (new : ∀ y, Equilibrium b r y → Nondegenerate b r y) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (place p b t) ∧
      ∃ f : {x | Equilibrium p q x} ⊕ {y | Equilibrium b r y} → Space,
        Function.Injective f ∧ (∀ i, Nondegenerate (place p b t) (charge q r) (f i)) ∧
        ∀ x, Equilibrium (place p b t) (charge q r) x → ∃ i, f i = x := by
  letI : NeZero m := ⟨by
    rintro rfl
    exact hq 0 (by simpa using mass.symm)⟩
  letI := (finite_of_regular old).fintype
  letI := (finite_of_regular new).fintype
  obtain ⟨g,h,go,hi,good⟩ := branches (a := fun x : {x | Equilibrium p q x} => x.val)
    (c := fun y : {y | Equilibrium b r y} => y.val) hp mass
    Subtype.val_injective Subtype.val_injective (fun x => old _ x.property)
    (fun y => new _ y.property)
  obtain ⟨R,bound⟩ := outer_radius b mass far
  have cover := exhaust hp hq hb hr mass (fun x hx => ⟨⟨x,hx⟩,rfl⟩)
    (fun y hy => ⟨⟨y,hy⟩,rfl⟩) go hi (bound.filter_mono nhdsWithin_le_nhds)
  filter_upwards [place_injective hp hb,good,cover] with t inj roots all
  exact ⟨inj,combine p g h t,roots.1,roots.2,all⟩

/-- Exact count with either nonzero outer total or nonzero outer dipole.
The cluster has nonzero total automatically because it replaces an active
site. No hypothesis on the roots of the substituted array is imposed. -/
theorem exact_count (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (hb : Function.Injective b) (hr : ∀ j, r j ≠ 0) (mass : ∑ i, r i = q 0)
    (far : (∑ i, q i) ≠ 0 ∨ (∑ i, q i • p i) ≠ 0)
    (old : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (new : ∀ y, Equilibrium b r y → Nondegenerate b r y) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (place p b t) ∧
      (∀ x, Equilibrium (place p b t) (charge q r) x →
        Nondegenerate (place p b t) (charge q r) x) ∧
      {x | Equilibrium (place p b t) (charge q r) x}.Finite ∧
      {x | Equilibrium (place p b t) (charge q r) x}.ncard =
        {x | Equilibrium p q x}.ncard + {y | Equilibrium b r y}.ncard := by
  letI := (finite_of_regular old).fintype
  letI := (finite_of_regular new).fintype
  filter_upwards [exact_branches hp hq hb hr mass far old new] with t ht
  obtain ⟨inj,f,hf,reg,all⟩ := ht
  have eq : {x | Equilibrium (place p b t) (charge q r) x} = range f := by
    ext x
    exact ⟨all x, by rintro ⟨i,rfl⟩; exact (reg i).1⟩
  refine ⟨inj,?_,eq.symm ▸ finite_range f,?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := all x hx
    exact reg i
  rw [eq,ncard_range_of_injective hf,Nat.card_eq_fintype_card,Fintype.card_sum,
    fintypeCard_eq_ncard,fintypeCard_eq_ncard]

end
end Max.Hypotheses.PolyMax.Challenge.Gluing
