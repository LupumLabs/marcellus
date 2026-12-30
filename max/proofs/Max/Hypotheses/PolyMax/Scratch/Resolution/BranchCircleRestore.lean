import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleMerge

/-! # Retaining isolated roots at a fixed array of repeated sites

For a noncollinear array and a nonempty set of isolated roots,
arbitrarily small strength changes preserve the count in any common
open neighborhood. The final array has nonzero total charge and all
its equilibria are regular. Individual final charges can still be zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleRestore

open Electrostatics Set Filter Topology BranchCircleMerge

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {S D : Set Space} {x : Space}

theorem active (h : x ∈ isolatedLocus p q) : ∃ i, q i ≠ 0 := by
  by_contra! all
  have off : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ p i :=
    eventually_all.mpr fun i => continuousAt_id.eventually_ne (h.1.1 i)
  have diff : ∀ᶠ y in 𝓝[≠] x, y ≠ x := self_mem_nhdsWithin
  obtain ⟨y,ne,away,only⟩ := (diff.and
    ((off.and h.2).filter_mono (nhdsWithin_le_nhds (s := {x}ᶜ)))).exists
  exact ne (only ⟨away,by simp [field,weight,all]⟩)

theorem perturb [NeZero n] (nc : ¬Collinear ℝ (range p)) (ne : S.Nonempty)
    (sub : S ⊆ isolatedLocus p q) (near : ∀ x ∈ S, D ∈ 𝓝 x) :
    ∃ᶠ r in 𝓝 q, r ≠ q ∧ (∑ i, r i) ≠ 0 ∧
      (∀ z, Equilibrium p r z → Nondegenerate p r z) ∧
      ∃ y : S → Space, Function.Injective y ∧ ∀ a, y a ∈ D ∧ Nondegenerate p r (y a) := by
  obtain ⟨k,z,f,inj,s,rfl⟩ := factor p
  letI : NeZero k := ⟨(Nat.zero_lt_of_lt (f 0).isLt).ne'⟩
  rw [s.range_comp] at nc
  rw [isolated s] at sub
  obtain ⟨x,hx⟩ := ne
  obtain ⟨g,ct,eq,inv⟩ := restore s q
  have tend : Tendsto g (𝓝 (merge f q)) (𝓝 q) := by
    convert ct.tendsto (merge f q) using 2
    exact eq.symm
  apply tend.frequently
  apply (Strength.regularize_in nc inj (active (sub hx)) sub near
    (P := fun _ => True) (Eventually.of_forall fun _ => trivial)).mono
  rintro r ⟨ne,_,_,total,reg,y,iy,hit⟩
  refine ⟨fun h => ne ((inv r).symm.trans (congrArg (merge f) h)),?_,?_,y,iy,?_⟩
  · rwa [← BranchCircleMerge.sum f,inv]
  · intro u
    rw [roots s,regular s,inv]
    exact reg u
  intro a
  rw [regular s,inv]
  exact hit a

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleRestore
