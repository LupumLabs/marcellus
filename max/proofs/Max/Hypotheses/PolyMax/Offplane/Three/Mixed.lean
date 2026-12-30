import Max.Hypotheses.PolyMax.Offplane.Three.Bound
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Beyond
import Max.Hypotheses.PolyMax.Offplane.Three.Triangle.Whole

/-! # Three charges: at most four equilibria from injectivity beyond an edge

For three sites s of space, `Triangle.Wide s` says that the map `Triangle.beyond s`, which
takes a parameter to its charges 0 and 1 divided by its charge 2, is injective on the lobe of
the copy of s (`Disc.lobe`).

* `Offplane.three_mixed_wide`: three charges at sites not on one line, in the plane where the
  inner product with the unit vector v is b, one positive at site k and two negative, with
  every equilibrium nondegenerate, have at most four equilibria if `Triangle.Wide` holds for
  the sites relabelled by the transposition of k and 2.
* `Offplane.three_bound_wide`: if `Triangle.Wide` holds for every three sites not on one line,
  then three nonzero charges at sites not on one line, with every equilibrium nondegenerate,
  have at most four equilibria.
* `Offplane.three_maxwell_wide`: if `Triangle.Wide` holds for every three sites not on one
  line, then three nonzero charges at distinct sites, with every equilibrium nondegenerate,
  have at most four equilibria.

Proofs. `three_mixed_wide`: with σ the transposition of k and 2, the sites p ∘ σ and the
charges q ∘ σ have the potential, the sums of the weights and the equilibria of p and q
(`Dual.potential_comp`, `Dual.mass_comp`, `Dual.equilibrium_comp`), the same set of sites and
so the same plane, a positive charge at site 2 and negative charges at sites 0 and 1. So
`Triangle.crest_wide` for p ∘ σ gives at most one equilibrium of q with weights of nonpositive
sum and second derivative of the potential negative on the nonzero vectors orthogonal to v,
and `Offplane.three_mixed_of` concludes. `three_bound_wide`: charges of one sign at distinct
sites have at most four equilibria with no further hypothesis (`Offplane.three_same_any`); one
positive and two negative charges is `three_mixed_wide`, and one negative and two positive is
`three_mixed_wide` for the opposite charges, which have the same equilibria, all nondegenerate
(`Offplane.reg_neg`). `three_maxwell_wide`: nonzero charges at three distinct sites on one line,
with every equilibrium nondegenerate, have at most two equilibria (`Offplane.three_collinear`);
sites not on one line are `three_bound_wide`.

`Triangle.Wide` is a hypothesis of all three results. It holds for every three sites of space
not on one line (`Triangle.wide`), so three nonzero charges at distinct sites, with every
equilibrium nondegenerate, have at most four equilibria (`Offplane.three_nondegenerate`).
Both are proved in `Lobe/Wide.lean`. With no hypothesis of nondegeneracy, three nonzero charges
at sites of space not on one line have at most four equilibria (`Offplane.three_any`, in
`Lobe/Whole.lean`).
-/

namespace Max.Hypotheses.PolyMax.Offplane

open Electrostatics Electrostatics.Kelvin EuclideanGeometry Challenge Lone Index
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {p : Fin 3 → Space} {q : Fin 3 → ℝ} {k : Fin 3} {v : Space} {b : ℝ}

/-- Relabelling the sites and the charges keeps the equilibria. -/
private theorem equilibria_comp (e : Fin 3 ≃ Fin 3) :
    equilibria (q ∘ e) (p ∘ e) = equilibria q p :=
  Set.ext fun x => by rw [mem_iff,mem_iff,Dual.equilibrium_comp]

/-- Relabelling keeps the sites off a line. -/
private theorem line_comp (e : Fin 3 ≃ Fin 3) (line : ¬Collinear ℝ (Set.range p)) :
    ¬Collinear ℝ (Set.range (p ∘ e)) := by
  rwa [e.surjective.range_comp]

/-- Three charges at sites not on one line, in the plane where the inner product with the
unit vector v is b, one positive at site k and two negative, with every equilibrium
nondegenerate: if `Triangle.Wide` holds for the sites relabelled by the transposition of k and
2, that is, if the map taking a parameter to its charges 0 and 1 for the relabelled sites
divided by its charge 2 for them is injective on the lobe of the copy of the relabelled sites,
there are at most four equilibria. -/
theorem three_mixed_wide (hv : ‖v‖ = 1) (level : ∀ i, ⟪v, p i⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (hk : 0 < q k) (neg : ∀ j, j ≠ k → q j < 0)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x)
    (wide : Triangle.Wide (p ∘ Equiv.swap k 2)) : (equilibria q p).encard ≤ 4 := by
  have pot : potential (q ∘ Equiv.swap k 2) (p ∘ Equiv.swap k 2) = potential q p :=
    Dual.potential_comp _ p q
  have hl : light (p ∘ Equiv.swap k 2) (q ∘ Equiv.swap k 2) = light p q := by
    ext x
    simp only [light,Set.mem_setOf_eq,equilibria_comp,Dual.mass_comp]
  have h2 : 0 < (q ∘ Equiv.swap k 2) 2 := by
    rwa [Function.comp_apply,Equiv.swap_apply_right]
  have hn (j : Fin 3) (hj : j ≠ 2) : (q ∘ Equiv.swap k 2) j < 0 := by
    refine neg _ ?_
    rwa [Ne,Equiv.swap_apply_eq_iff,Equiv.swap_apply_left]
  have crest := Triangle.crest_wide (p := p ∘ Equiv.swap k 2) hv (fun j => level _)
    (line_comp _ line) h2 hn wide
  rw [hl,pot] at crest
  exact three_mixed_of hv level line hk neg reg crest

/-- Three nonzero reals are all positive, or all negative, or one of them is positive and the
other two negative, or one is negative and the other two positive. -/
private theorem signs (nz : ∀ i, q i ≠ 0) :
    (∀ i, 0 < q i) ∨ (∀ i, q i < 0) ∨
      ∃ k, (0 < q k ∧ ∀ j, j ≠ k → q j < 0) ∨ (0 < (-q) k ∧ ∀ j, j ≠ k → (-q) j < 0) := by
  rcases lt_or_gt_of_ne (nz 0) with a | a <;> rcases lt_or_gt_of_ne (nz 1) with b | b <;>
    rcases lt_or_gt_of_ne (nz 2) with c | c
  · exact Or.inr (Or.inl (by simp [Fin.forall_fin_succ,a,b,c]))
  · exact Or.inr (Or.inr ⟨2,Or.inl (by simp [Fin.forall_fin_succ,a,b,c])⟩)
  · exact Or.inr (Or.inr ⟨1,Or.inl (by simp [Fin.forall_fin_succ,a,b,c])⟩)
  · exact Or.inr (Or.inr ⟨0,Or.inr (by simp [Fin.forall_fin_succ,a,b,c])⟩)
  · exact Or.inr (Or.inr ⟨0,Or.inl (by simp [Fin.forall_fin_succ,a,b,c])⟩)
  · exact Or.inr (Or.inr ⟨1,Or.inr (by simp [Fin.forall_fin_succ,a,b,c])⟩)
  · exact Or.inr (Or.inr ⟨2,Or.inr (by simp [Fin.forall_fin_succ,a,b,c])⟩)
  · exact Or.inl (by simp [Fin.forall_fin_succ,a,b,c])

/-- If `Triangle.Wide` holds for every three sites s not on one line, that is, if the map taking
a parameter to its charges 0 and 1 for s divided by its charge 2 for s is injective on the lobe
of the copy of s, then three nonzero charges at sites not on one line, with every equilibrium
nondegenerate, have at most four equilibria. -/
theorem three_bound_wide (line : ¬Collinear ℝ (Set.range p)) (nz : ∀ i, q i ≠ 0)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x)
    (wide : ∀ s : Fin 3 → Space, ¬Collinear ℝ (Set.range s) → Triangle.Wide s) :
    (equilibria q p).encard ≤ 4 := by
  obtain ⟨v,hv,b,level⟩ := three_level p
  have inj := three_injective line
  rcases signs nz with h | h | ⟨k,⟨hk,hn⟩ | ⟨hk,hn⟩⟩
  · exact three_same_any inj (Or.inl h)
  · exact three_same_any inj (Or.inr h)
  · exact three_mixed_wide hv level line hk hn reg (wide _ (line_comp _ line))
  · rw [← equilibria_neg]
    exact three_mixed_wide hv level line hk hn (reg_neg reg) (wide _ (line_comp _ line))

/-- If `Triangle.Wide` holds for every three sites s not on one line, that is, if the map taking
a parameter to its charges 0 and 1 for s divided by its charge 2 for s is injective on the lobe
of the copy of s, then three nonzero charges at distinct sites, with every equilibrium
nondegenerate, have at most four equilibria. -/
theorem three_maxwell_wide
    (wide : ∀ s : Fin 3 → Space, ¬Collinear ℝ (Set.range s) → Triangle.Wide s)
    (inj : Function.Injective p) (nz : ∀ i, q i ≠ 0)
    (reg : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) :
    (equilibria q p).encard ≤ 4 := by
  by_cases line : Collinear ℝ (Set.range p)
  · exact (three_collinear inj nz reg line).trans (by norm_num)
  · exact three_bound_wide line nz reg wide

end

end Max.Hypotheses.PolyMax.Offplane
