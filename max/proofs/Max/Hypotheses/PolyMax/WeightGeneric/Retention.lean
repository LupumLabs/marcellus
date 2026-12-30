import Max.Hypotheses.PolyMax.WeightGeneric.Signed
import Max.Hypotheses.PolyMax.Persistence

/-! # Rational strength perturbations at fixed noncollinear sites

The witnesses can be restricted to any open set. In particular, roots
off the site plane stay off it while all equilibria become regular.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics Set Filter Topology

set_option autoImplicit false

variable {n : ℕ} [NeZero n] {J : Type*} [Finite J]
    {p : Fin n → Space} {q : Fin n → ℝ} {x : J → Space}

theorem frequently_regular_signed_in (nc : ¬ Collinear ℝ (range p))
    (hp : Function.Injective p) (nz : ∀ i, q i ≠ 0)
    (inj : Function.Injective x) (reg : ∀ j, Nondegenerate p q (x j))
    {U : Set Space} (near : ∀ j, U ∈ 𝓝 (x j)) :
    ∃ᶠ r in 𝓝 q, (∃ w : Fin n → ℚ, (fun i => (w i : ℝ)) = r) ∧
      (∀ i, 0 < r i * q i) ∧ (∀ i, r i ≠ 0) ∧ (∑ i, r i) ≠ 0 ∧
      {y | Equilibrium p r y}.Finite ∧
      (∀ y, Equilibrium p r y → Nondegenerate p r y) ∧
      ∃ y : J → Space, Function.Injective y ∧
        ∀ j, Nondegenerate p r (y j) ∧ y j ∈ U := by
  choose g base cont root using fun j => regular_branch (reg j)
  have distinct := eventually_injective_family cont (by simpa only [base] using inj)
  have mem : ∀ᶠ z in 𝓝 (p,q), ∀ j, g j z ∈ U :=
    eventually_all.mpr fun j => (cont j).eventually (by rw [base]; exact near j)
  have signs : ∀ᶠ r in 𝓝 q, ∀ i, 0 < r i * q i := by
    refine eventually_all.mpr fun i => ?_
    exact ((continuous_apply i).mul continuous_const).continuousAt.eventually
      (lt_mem_nhds (mul_self_pos.mpr (nz i)))
  have stable := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (distinct.and (mem.and (eventually_all.mpr root)))
  refine ((frequently_regular_signed_of_noncollinear nc hp q).and_eventually
    (signs.and stable)).mono ?_
  rintro r ⟨⟨rat,active,total,fin,regular⟩,sign,hi,hu,hg⟩
  exact ⟨rat,sign,active,total,fin,regular,_,hi,fun j => ⟨hg j,hu j⟩⟩

end Max.Hypotheses.PolyMax
