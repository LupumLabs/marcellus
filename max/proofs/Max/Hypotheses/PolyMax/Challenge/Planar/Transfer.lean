import Max.Hypotheses.PolyMax.Challenge.Planar.Branch
import Max.Hypotheses.PolyMax.Challenge.Bound
import Max.Hypotheses.PolyMax.Challenge.Density
import Max.Hypotheses.PolyMax.Challenge.Outside
import Max.Hypotheses.PolyMax.Splitting.Strength

/-! # A common rational replacement for the two planar counts

Preserve every regular root in the plane by reflection. Apply the
two-sign argument to isolated roots outside the plane, an open set.
The replacement can avoid any fixed finite range of integer relations.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Planar

open Electrostatics EuclideanGeometry AffineSubspace Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

/-- The sites are fixed. Coefficient masks through h+1 rule out zero entries
and zero total strength. -/
structure Test (h : ℕ) (p : Fin n → Space) (q : Fin n → ℝ) : Prop where
  rational : ∃ w : Fin n → ℚ, (fun i => (w i : ℝ)) = q
  sums : DistinctSums (h+1) q
  regular : ∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x

abbrev plane (p : Fin n → Space) : Set Space := affineSpan ℝ (range p)

private theorem inside [NeZero n] (p : Fin n → Space) (q : Fin n → ℝ) :
    ∀ᶠ r in 𝓝 q, (nondegenerateEquilibria q p ∩ plane p).encard ≤
      (equilibria r p ∩ plane p).encard := by
  have keep := retain (p := p) (q := q) (S := nondegenerateEquilibria q p ∩ plane p)
    (fun _ h => mem_nondegenerate_iff.mp h.1) (affineSpan ℝ (range p))
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually keep] with r hr
  obtain ⟨y,inj,mem⟩ := hr (fun i => mem_affineSpan ℝ (mem_range_self i))
  exact encard_of_injection inj fun a =>
    ⟨mem_iff.mpr (mem a).1.1,(mem a).2.mpr a.property.2⟩

private theorem refine_test [NeZero n] (h : ℕ) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (mass : (∑ i, q i) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    ∃ᶠ r in 𝓝 q, Test h p r ∧ (outside q p).encard ≤ (outside r p).encard := by
  have keep := retain (p := p) (q := q) (S := outside q p)
    (fun x hx => reg _ (mem_iff.mp hx.1)) (affineSpan ℝ (range p))
  have all := joint_stability hp hq mass reg isOpen_univ (subset_univ _)
  refine ((DistinctSums.frequently_rational q (h+1)).and_eventually
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (keep.and all))).mono ?_
  rintro r ⟨⟨sums,rat⟩,hr,_,_,_,good⟩
  refine ⟨⟨rat,sums,fun x hx => (mem_nondegenerate_iff.mpr (good x (mem_iff.mp hx))).2⟩,?_⟩
  obtain ⟨y,inj,mem⟩ := hr (fun i => mem_affineSpan ℝ (mem_range_self i))
  rw [outside_eq r]
  exact encard_of_injection inj fun a => ⟨(mem a).1.1,(mem a).2.not.mpr a.property.2.1⟩

/-- The same nearby strengths work on both sides. No affine change of
coordinates or bound on the denominators is required. -/
theorem transfer (h : ℕ) (hn : 0 < n) (nc : ¬ Collinear ℝ (range p))
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) :
    ∃ᶠ r in 𝓝 q, Test h p r ∧ (∀ i, 0 < r i * q i) ∧
      (nondegenerateEquilibria q p ∩ plane p).encard ≤ (equilibria r p ∩ plane p).encard ∧
      (isolatedLocus p q \ plane p).encard ≤ (outside r p).encard := by
  letI : NeZero n := ⟨hn.ne'⟩
  have away := Strength.regularize_in nc hp ⟨0,hq 0⟩
    (S := isolatedLocus p q \ plane p) (fun _ hx => hx.1)
    (D := (plane p)ᶜ) (fun _ hx =>
      (affineSpan ℝ (range p)).closed_of_finiteDimensional.isOpen_compl.mem_nhds hx.2)
    (P := fun _ => True) (Filter.Eventually.of_forall fun _ => trivial)
  have signs : ∀ᶠ r in 𝓝 q, ∀ i, 0 < r i * q i := by
    refine eventually_all.mpr fun i => ?_
    exact ((continuous_apply i).mul continuous_const).continuousAt.eventually
      (lt_mem_nhds (mul_self_pos.mpr (hq i)))
  rw [← frequently_frequently_nhds]
  refine (away.and_eventually (signs.and (inside p q)).eventually_nhds).mono ?_
  rintro r ⟨⟨_,_,nz,mass,reg,y,inj,mem⟩,near⟩
  have out : (isolatedLocus p q \ plane p).encard ≤ (outside r p).encard := by
    rw [outside_eq]
    exact encard_of_injection inj fun a => ⟨(mem a).2.1,(mem a).1⟩
  refine ((refine_test h hp nz mass reg).and_eventually near).mono ?_
  rintro s ⟨⟨test,le⟩,sign,same⟩
  exact ⟨test,sign,same,out.trans le⟩

end
end Max.Hypotheses.PolyMax.Challenge.Planar
