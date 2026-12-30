import Max.Hypotheses.PolyMax.Splitting.Planar.Implicit
import Max.Hypotheses.PolyMax.WeightGeneric.Retention

/-! # Retaining isolated roots by varying strengths alone

At noncollinear sites the strength variation covers all directions,
except on the site plane. There the planar alternative supplies the
missing local pairs. A common choice of sign keeps the total in an open
set. Individual roots can still disappear.
-/

namespace Max.Hypotheses.PolyMax.Strength

open Electrostatics Set Filter Topology MeasureTheory OneSite

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
    {S D : Set Space}

theorem site_dimension (nc : ¬ Collinear ℝ (range p)) (proper : affineSpan ℝ (range p) ≠ ⊤) :
    Module.finrank ℝ (vectorSpan ℝ (range p)) = 2 := by
  rw [ne_eq,AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial ℝ Space Space]
    at proper
  have lower := mt collinear_iff_finrank_le_one.mpr nc
  have upper := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
  rw [finrank_top, show Module.finrank ℝ Space = 3 by simp [Space]] at upper
  omega

theorem paired (nc : ¬ Collinear ℝ (range p)) (hp : Function.Injective p)
    (live : ∃ i, q i ≠ 0) (hx : x ∈ isolatedLocus p q) {U : Set Space} (hU : U ∈ 𝓝 x) :
    ∀ᵐ e ∂volume, ∀ᶠ t in 𝓝[>] (0 : ℝ), Paired p q U e t := by
  obtain ⟨H,k,_,principal⟩ := exists_coulomb_principal hp live hx.1
  by_cases onto : Function.Surjective (fun e => field p e x)
  · filter_upwards [ae_strength_section principal onto] with e he
    exact paired_of_section hx hU he.1 principal he.2.some
  have mem := not_not.mp (mt (strength_surjective_of_noncollinear hx.1.1 nc) onto)
  have proper := mt (strength_surjective_of_span hx.1.1) onto
  have dim := site_dimension nc proper
  filter_upwards [ae_planar_strength_section principal hx.1.1 dim mem] with e he
  rcases he with ⟨ne,s | h⟩
  · exact paired_of_section hx hU ne principal s.some
  exact paired_of_planar hx hU ne principal mem h

variable [NeZero n]

/-- The prescribed almost-everywhere property concerns the final strengths.
No uniform threshold over the directions is needed. -/
theorem regularize_in (nc : ¬ Collinear ℝ (range p)) (hp : Function.Injective p)
    (live : ∃ i, q i ≠ 0) (sub : S ⊆ isolatedLocus p q)
    (near : ∀ x ∈ S, D ∈ 𝓝 x) {P : (Fin n → ℝ) → Prop} (good : ∀ᵐ r ∂volume, P r) :
    ∃ᶠ r in 𝓝 q, r ≠ q ∧ P r ∧ (∀ i, r i ≠ 0) ∧ (∑ i, r i) ≠ 0 ∧
      (∀ z, Equilibrium p r z → Nondegenerate p r z) ∧
      ∃ y : S → Space, Function.Injective y ∧ ∀ a, y a ∈ D ∧ Nondegenerate p r (y a) := by
  have fin := (isolated_equilibria_finite p q).1.subset sub
  have ae := (quasiMeasurePreserving_add_left volume q).ae
    (good.and (ae_nonzero_weights.and (ae_regular_weights_of_noncollinear nc)))
  intro bad
  have tend : Tendsto (fun h => q + h) (𝓝 0) (𝓝 q) := by
    simpa using (tendsto_const_nhds (x := q)).add (tendsto_id (x := (𝓝 0)))
  obtain ⟨h,ne,fail,⟨ok,⟨active,total⟩,reg⟩,y,inj,hit⟩ :=
    Opposite.select (root := fun h => Equilibrium p (q + h)) fin near ae
      (tend.eventually bad) (fun x hx _ hU => paired nc hp live (sub hx) hU)
  exact fail ⟨by simpa using ne,ok,active,total,reg,y,inj,fun a => ⟨(hit a).1,reg _ (hit a).2⟩⟩


/-- An arbitrary number of isolated roots in an open set can be retained
at the same sites and in the same sign orthant, with rational strengths.
The new equilibria need not lie in the site plane. -/
theorem rational_in (nc : ¬ Collinear ℝ (range p)) (hp : Function.Injective p)
    (nz : ∀ i, q i ≠ 0) (sub : S ⊆ isolatedLocus p q) (u : IsOpen D) (inside : S ⊆ D) :
    ∃ᶠ r in 𝓝 q, (∃ w : Fin n → ℚ, (fun i => (w i : ℝ)) = r) ∧
      (∀ i, 0 < r i * q i) ∧ (∀ i, r i ≠ 0) ∧ (∑ i, r i) ≠ 0 ∧
      {z | Equilibrium p r z}.Finite ∧
      (∀ z, Equilibrium p r z → Nondegenerate p r z) ∧
      ∃ y : S → Space, Function.Injective y ∧ ∀ a, y a ∈ D ∧ Nondegenerate p r (y a) := by
  haveI : Finite S := (isolated_equilibria_finite p q).1.subset sub
  have keep := regularize_in nc hp ⟨0,nz 0⟩ sub (fun _ h => u.mem_nhds (inside h))
    (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  have signs : ∀ᶠ r in 𝓝 q, ∀ i, 0 < r i * q i := by
    refine eventually_all.mpr fun i => ?_
    exact ((continuous_apply i).mul continuous_const).continuousAt.eventually
      (lt_mem_nhds (mul_self_pos.mpr (nz i)))
  rw [← frequently_frequently_nhds]
  refine (keep.and_eventually signs.eventually_nhds).mono ?_
  rintro r ⟨⟨_,_,active,_,_,y,inj,root⟩,same⟩
  have go := frequently_regular_signed_in nc hp active inj (fun i => (root i).2)
    (fun i => u.mem_nhds (root i).1)
  refine (go.and_eventually same).mono ?_
  rintro w ⟨⟨rat,_,active,total,fin,reg,z,inj,hit⟩,sign⟩
  exact ⟨rat,sign,active,total,fin,reg,z,inj,fun i => (hit i).symm⟩

end
end Max.Hypotheses.PolyMax.Strength
