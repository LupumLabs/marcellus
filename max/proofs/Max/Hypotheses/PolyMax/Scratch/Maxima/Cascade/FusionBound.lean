import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionOne
import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionExterior

/-! # A uniform cap in a full neighborhood of a strong canceling pair

No relation between the rates at which the pair's reciprocal strength
and transported moment vanish is required. The limiting array is
active, nonneutral and regular. Only its equilibria and the split
pole are charged for the entire perturbed inventory.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionBound

open Electrostatics Challenge FusionData Filter Topology Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}

theorem cover (hp : Function.Injective p) (hq : ∀ j, q j ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) (i : Fin n)
    {K U : Set Space} (cp : IsCompact K) (hu : U ∈ 𝓝 (p i)) :
    ∃ f : Space → Data n → Space, ∀ᶠ a in 𝓝 (base p q), ∀ x ∈ K,
      Hit a i x → x ∈ (fun y => f y a) '' {y | Equilibrium p q y} ∨ x ∈ U := by
  classical
  have all (x : Space) : ∃ g : Data n → Space, Equilibrium p q x →
      ∀ᶠ z in 𝓝 (base p q,x), Hit z.1 i z.2 → g z.1 = z.2 := by
    by_cases h : Equilibrium p q x
    · obtain ⟨g,hg⟩ := FusionRegular.branch (reg x h) i
      exact ⟨g,fun _ => hg⟩
    exact ⟨0,fun hit => (h hit).elim⟩
  choose f hf using all
  refine ⟨f,cp.eventually_forall_of_forall_eventually ?_⟩
  intro x _
  by_cases hx : x = p i
  · subst x
    filter_upwards [continuousAt_snd.eventually hu] with z hz _
    exact Or.inr hz
  by_cases root : Equilibrium p q x
  · filter_upwards [hf x root] with z he hit
    exact Or.inl ⟨x,root,he hit⟩
  filter_upwards [FusionRegular.outside hp hq hx root] with z h hit
  exact (h hit).elim

theorem cap (hp : Function.Injective p) (hq : ∀ j, q j ≠ 0) (mass : (∑ j, q j) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) (i : Fin n) :
    ∀ᶠ a in 𝓝 (base p q), {x | Hit a i x}.encard ≤ {x | Equilibrium p q x}.encard + 1 := by
  obtain ⟨K,cp,trap⟩ := FusionExterior.compact p mass i
  obtain ⟨U,hu,one⟩ := FusionOne.one hp (hq i)
  obtain ⟨f,hf⟩ := cover hp hq reg i cp hu
  filter_upwards [trap,one,hf] with a bound small cases
  let T := {x | x ∈ U ∧ Hit a i x}
  have sub : {x | Hit a i x} ⊆ (fun y => f y a) '' {y | Equilibrium p q y} ∪ T := by
    intro x hit
    exact (cases x (bound x hit) hit).imp_right fun mem => ⟨mem,hit⟩
  exact (encard_mono sub).trans ((encard_union_le _ _).trans (add_le_add
    (encard_image_le _ _) (encard_le_one_iff_subsingleton.mpr small)))

theorem gap (hn : 3 ≤ n) (hp : Function.Injective p) (hq : ∀ j, q j ≠ 0)
    (mass : (∑ j, q j) ≠ 0) (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (i : Fin n) :
    ∀ᶠ a in 𝓝 (base p q), a.2.2.1 ≠ 0 →
      (equilibria (load a i) (sites a i)).encard + 4 ≤ maxCount (n+1) := by
  have le : {x | Equilibrium p q x}.encard ≤ maxCount n :=
    (encard_mono (le_isolated _ fun x h => mem_nondegenerate_iff.mpr (reg x h))).trans
      (isolated_le_maxCount hp hq)
  filter_upwards [cap hp hq mass reg i] with a h he
  have sub : equilibria (load a i) (sites a i) ⊆ {x | Hit a i x} :=
    fun _ hx => ⟨he,mem_iff.mp hx⟩
  refine (add_le_add_left ((encard_mono sub).trans h) 4).trans ?_
  rw [add_assoc]
  have lim : (maxCount n : ℕ∞) + 5 ≤ maxCount (n+1) := by exact_mod_cast GainMaximum.five hn
  exact (add_le_add_left le 5).trans lim

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionBound
