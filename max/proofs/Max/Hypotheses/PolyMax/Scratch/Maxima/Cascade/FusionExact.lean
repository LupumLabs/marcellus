import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionArray
import Max.Hypotheses.PolyMax.Challenge.Parity

/-! # Exactly one extra regular root for independent vanishing scales

The cap, persistence and parity count refer to the same array. The
old regular roots all continue, and every possible additional root
is regular. The odd change of parity then forces a gain of one.
Both signs of the large charge and all directions are allowed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionExact

open Electrostatics Challenge.Record FusionData Filter Topology Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Challenge (equilibria mem_iff regular_parity)

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

theorem regular (hp : Function.Injective p) (hq : ∀ j, q j ≠ 0) (mass : (∑ j, q j) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) (i : Fin n) :
    ∀ᶠ a in 𝓝 (base p q), ∀ x, Hit a i x → Nondegenerate (sites a i) (load a i) x := by
  obtain ⟨K,cp,trap⟩ := FusionExterior.compact p mass i
  have all : ∀ᶠ a in 𝓝 (base p q), ∀ x ∈ K, Hit a i x →
      Nondegenerate (sites a i) (load a i) x := by
    apply cp.eventually_forall_of_forall_eventually
    intro x _
    by_cases hx : x = p i
    · subst x
      exact FusionResponse.regular hp (hq i)
    by_cases root : Equilibrium p q x
    · obtain ⟨f,_,_,ok,uniq⟩ := FusionBranches.branch (reg x root) i
      filter_upwards [continuousAt_fst.eventually ok,uniq] with z h u hit
      rw [← u hit]
      exact h hit.1
    filter_upwards [FusionRegular.outside hp hq hx root] with z h hit
    exact (h hit).elim
  filter_upwards [trap,all] with a bound h x hit
  exact h _ (bound x hit) hit

theorem count (hp : Function.Injective p) (hq : ∀ j, q j ≠ 0) (mass : (∑ j, q j) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) (i : Fin n) :
    ∀ᶠ a in 𝓝 (base p q), a.2.2.1 ≠ 0 → a.2.2.2 ≠ 0 →
      Function.Injective (sites a i) ∧ (∀ j, load a i j ≠ 0) ∧ (∑ j, load a i j) ≠ 0 ∧
      (∀ x, Equilibrium (sites a i) (load a i) x → Nondegenerate (sites a i) (load a i) x) ∧
      (equilibria (load a i) (sites a i)).encard = (equilibria q p).encard + 1 := by
  have fin := old_finite hp hq (.inl mass) reg i
  obtain ⟨S,hS,ps⟩ := regular_parity hp hq mass reg
  have eq : {x | Equilibrium p q x} = (S : Set Space) :=
    (Set.ext fun _ => mem_iff.symm).trans hS.symm
  filter_upwards [FusionArray.separate hp q i,FusionArray.active p hq i,FusionArray.net p mass i,
    FusionBranches.lower fin reg i,FusionBound.cap hp hq mass reg i,regular hp hq mass reg i]
      with a inj nz net lo hi good he hm
  have ok (x) (h : Equilibrium (sites a i) (load a i) x) := good x ⟨he,h⟩
  refine ⟨inj he hm,nz he,net,ok,?_⟩
  obtain ⟨T,hT,pt⟩ := regular_parity (inj he hm) (nz he) net ok
  have hit : {x | Hit a i x} = (T : Set Space) := by
    rw [hT]
    ext x
    simp [Hit,he,mem_iff]
  specialize lo he
  rw [hit,eq,encard_coe_eq_coe_finsetCard,encard_coe_eq_coe_finsetCard] at hi
  rw [eq,← hT,encard_coe_eq_coe_finsetCard,encard_coe_eq_coe_finsetCard] at lo
  have l : S.card ≤ T.card := by exact_mod_cast lo
  have u : T.card ≤ S.card + 1 := by exact_mod_cast hi
  rw [← hS,← hT,encard_coe_eq_coe_finsetCard,encard_coe_eq_coe_finsetCard]
  exact_mod_cast (show T.card = S.card+1 by omega)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionExact
