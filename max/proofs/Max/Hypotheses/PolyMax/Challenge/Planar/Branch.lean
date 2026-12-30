import Max.Hypotheses.PolyMax.Balance.Reflection
import Max.Hypotheses.PolyMax.Challenge.Stability
import Max.Hypotheses.PolyMax.Lift
import Max.Hypotheses.PolyMax.Persistence

/-! # Regular branches preserve membership in a fixed site plane

Off-plane membership is open. In the plane the implicit branch and
its reflection must agree by local uniqueness. The sites may move
arbitrarily within the same affine subspace.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Planar

open Electrostatics EuclideanGeometry AffineSubspace Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
    {A : AffineSubspace ℝ Space} [Nonempty A]

private abbrev Params (n : ℕ) := (Fin n → Space) × (Fin n → ℝ)

private theorem branch (h : Nondegenerate p q x) (A : AffineSubspace ℝ Space) [Nonempty A] :
    ∃ g : Params n → Space, g (p,q) = x ∧ ContinuousAt g (p,q) ∧
      ∀ᶠ t in 𝓝 (p,q), (∀ i, t.1 i ∈ A) →
        Nondegenerate t.1 t.2 (g t) ∧ (g t ∈ A ↔ x ∈ A) := by
  obtain ⟨g,base,cont,reg,uniq⟩ := JetPersistence.persistence_unique_at
    (F := fun z : Params n => field z.1 z.2) (joint_smooth q h.1.1) h.1.2 h.2
  have lim : Tendsto g (𝓝 (p,q)) (𝓝 x) := base ▸ cont.tendsto
  have ok : ∀ᶠ t in 𝓝 (p,q), Nondegenerate t.1 t.2 (g t) := by
    have away : ∀ᶠ t in 𝓝 (p,q), ∀ i, g t ≠ t.1 i :=
      eventually_all.mpr fun i => (cont.ne_iff_eventually_ne
        ((continuous_apply i).comp continuous_fst).continuousAt).mp
          (by rw [base]; exact h.1.1 i)
    filter_upwards [away,reg] with t off r
    exact ⟨⟨off,r.1⟩,r.2⟩
  refine ⟨g,base,cont,?_⟩
  by_cases mem : x ∈ A
  · have fixed := (reflection_eq_self_iff x).mpr mem
    have mirror : Tendsto (fun t => reflection A (g t)) (𝓝 (p,q)) (𝓝 x) :=
      fixed ▸ (reflection A).continuous.continuousAt.tendsto.comp lim
    filter_upwards [ok,(tendsto_id.prodMk_nhds mirror).eventually uniq] with t ht hu hp
    have eq := hu.mp (Balance.reflect_equilibrium hp ht.1).2
    exact ⟨ht,iff_of_true ((reflection_eq_self_iff _).mp eq.symm) mem⟩
  filter_upwards [ok,lim.eventually (A.closed_of_finiteDimensional.isOpen_compl.mem_nhds mem)]
    with t ht off _
  exact ⟨ht,iff_of_false off mem⟩

theorem retain_in {ι : Type*} [Finite ι] {z : ι → Space} {D : Set Space}
    (hz : Function.Injective z) (reg : ∀ i, Nondegenerate p q (z i))
    (near : ∀ i, D ∈ 𝓝 (z i)) (A : AffineSubspace ℝ Space) [Nonempty A] :
    ∀ᶠ t in 𝓝 (p,q), (∀ j, t.1 j ∈ A) → ∃ y : ι → Space,
      Function.Injective y ∧ ∀ i, Nondegenerate t.1 t.2 (y i) ∧ (y i ∈ A ↔ z i ∈ A) ∧ y i ∈ D := by
  choose g base cont good using fun i => branch (reg i) A
  have inj := eventually_injective_family cont (by simpa only [base] using hz)
  have inside : ∀ᶠ t in 𝓝 (p,q), ∀ i, g i t ∈ D := by
    exact eventually_all.mpr fun i => (cont i).tendsto (by rw [base]; exact near i)
  filter_upwards [inj,eventually_all.mpr good,inside] with t ht h hd mem
  exact ⟨_,ht,fun i => ⟨(h i mem).1,(h i mem).2,hd i⟩⟩

theorem retain {S : Set Space} (reg : ∀ x ∈ S, Nondegenerate p q x)
    (A : AffineSubspace ℝ Space) [Nonempty A] :
    ∀ᶠ t in 𝓝 (p,q), (∀ i, t.1 i ∈ A) → ∃ y : S → Space,
      Function.Injective y ∧ ∀ a, Nondegenerate t.1 t.2 (y a) ∧ (y a ∈ A ↔ a.val ∈ A) := by
  haveI : Finite S := (isolated_equilibria_finite p q).1.subset fun x h =>
    ⟨(reg x h).1, (reg x h).isolated.mono fun _ iso eq => iso eq.2⟩
  filter_upwards [retain_in Subtype.val_injective (fun a : S => reg _ a.property)
    (fun _ => univ_mem) A] with t ht mem
  obtain ⟨y,inj,h⟩ := ht mem
  exact ⟨y,inj,fun a => ⟨(h a).1,(h a).2.1⟩⟩

end
end Max.Hypotheses.PolyMax.Challenge.Planar
