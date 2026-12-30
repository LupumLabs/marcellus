import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.LocallyConvex.Separation

/-! # Positive finite balancing with prescribed nodes

If every nonzero linear functional sees a positive value, the origin
lies inside the convex hull. Assign small positive mass to prescribed
nodes and balance the discrepancy by a Carathéodory representation.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.Balance

set_option autoImplicit false

open Module
open scoped Topology

variable {ι X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem merge [Fintype ι] [Nonempty ι] (F : X → E) (p : ι → X)
    (w : ι → ℝ) (positive : ∀ i, 0 < w i) (balanced : ∑ i, w i • F (p i) = 0) :
    ∃ m ≤ Fintype.card ι, ∃ q : Fin m → X, Function.Injective q ∧
      Set.range q = Set.range p ∧ ∃ v : Fin m → ℝ, (∀ i, 0 < v i) ∧
      ∑ i, v i = 1 ∧ ∑ i, v i • F (q i) = 0 := by
  classical
  let g : ι → Set.range p := fun i => ⟨p i, Set.mem_range_self i⟩
  let W : Set.range p → ℝ := fun x => ∑ i with g i = x, w i
  have hW (x : Set.range p) : 0 < W x := by
    obtain ⟨i, hi⟩ := x.property
    exact Finset.sum_pos (fun j _ => positive j)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hi⟩⟩
  have hs : ∑ x : Set.range p, W x • F x.val = 0 := by
    rw [← balanced, ← Finset.sum_fiberwise Finset.univ g]
    apply Finset.sum_congr rfl
    intro x _
    unfold W
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i hi
    have he : p i = x.val := congrArg Subtype.val (Finset.mem_filter.mp hi).2
    rw [he]
  let t := (Fintype.equivFin (Set.range p)).symm
  have hsum : 0 < ∑ x, W x := Finset.sum_pos (fun x _ => hW x) Finset.univ_nonempty
  refine ⟨_, Fintype.card_range_le p, Subtype.val ∘ t, Subtype.val_injective.comp t.injective,
    ?_, fun i => (∑ x, W x)⁻¹ * W (t i), fun i => mul_pos (inv_pos.mpr hsum) (hW _), ?_, ?_⟩
  · rw [Set.range_comp, t.surjective.range_eq, Set.image_univ, Subtype.range_coe]
  · rw [← Finset.mul_sum, Equiv.sum_comp t W, inv_mul_cancel₀ hsum.ne']
  · simp only [Function.comp_apply, mul_smul, ← Finset.smul_sum]
    rw [Equiv.sum_comp t (fun x => W x • F x.val), hs, smul_zero]

variable [FiniteDimensional ℝ E] [Nonempty X]

/-- Strict separation in every dual direction gives room to perturb the target. -/
theorem interior_hull (F : X → E)
    (sign : ∀ l : Dual ℝ E, l ≠ 0 → ∃ x, 0 < l (F x)) :
    (0 : E) ∈ interior (convexHull ℝ (Set.range F)) := by
  have hc := convex_convexHull ℝ (Set.range F)
  have hint : (interior (convexHull ℝ (Set.range F))).Nonempty := by
    rw [hc.interior_nonempty_iff_affineSpan_eq_top, affineSpan_convexHull,
      AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E
        (Set.range_nonempty F)]
    refine top_unique fun v _ =>
      (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp ?_
    intro l hl
    by_cases h : l = 0
    · rw [h, LinearMap.zero_apply]
    obtain ⟨x, hx⟩ := sign l h
    obtain ⟨y, hy⟩ := sign (-l) (neg_ne_zero.mpr h)
    have he := (Submodule.mem_dualAnnihilator l).mp hl _
      (vsub_mem_vectorSpan ℝ (Set.mem_range_self x) (Set.mem_range_self y))
    rw [vsub_eq_sub, map_sub] at he
    rw [LinearMap.neg_apply] at hy
    linarith
  by_contra hn
  obtain ⟨l, hl, hle⟩ := geometric_hahn_banach_of_nonempty_interior_point hc hn hint
  obtain ⟨x, hx⟩ := sign l.toLinearMap (fun h => hl (ContinuousLinearMap.ext
    (fun x => LinearMap.congr_fun h x)))
  have h := hle (F x) (subset_convexHull ℝ _ (Set.mem_range_self x))
  rw [map_zero] at h
  exact hx.not_ge h

/-- Prescribed nodes cost at most one additional atom each. -/
theorem exists_balanced [Fintype ι] [Nonempty ι] (F : X → E)
    (sign : ∀ l : Dual ℝ E, l ≠ 0 → ∃ x, 0 < l (F x)) (p : ι → X) :
    ∃ m ≤ Fintype.card ι + (finrank ℝ E + 1), ∃ q : Fin m → X, Function.Injective q ∧
      Set.range p ⊆ Set.range q ∧ ∃ v : Fin m → ℝ, (∀ i, 0 < v i) ∧
      ∑ i, v i = 1 ∧ ∑ i, v i • F (q i) = 0 := by
  let u := ∑ i, F (p i)
  have hc : Continuous (fun t : ℝ => -(t • u)) :=
    (continuous_id.smul continuous_const).neg
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, -(t • u) ∈ convexHull ℝ (Set.range F) :=
    hc.continuousWithinAt.eventually (mem_interior_iff_mem_nhds.mp
      (by simpa only [zero_smul, neg_zero] using! interior_hull F sign))
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, hpos, ht⟩ := (hp.and ht).exists
  obtain ⟨κ, hκ, z, w, sub, indep, hw, _, he⟩ := eq_pos_convex_span_of_mem_convexHull ht
  choose a ha using Set.range_subset_iff.mp sub
  have hcard : Fintype.card κ ≤ finrank ℝ E + 1 :=
    indep.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) _)
  let r := Sum.elim p a
  let d := Sum.elim (fun _ : ι => t) w
  have hd : ∀ i, 0 < d i := by rintro (i | i); exact hpos; exact hw i
  have hb : ∑ i, d i • F (r i) = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [d, r, Sum.elim_inl, Sum.elim_inr, ha, he, ← Finset.smul_sum, u, add_neg_cancel]
  obtain ⟨m, hm, q, hq, hr, hv⟩ := merge F r d hd hb
  rw [Fintype.card_sum] at hm
  refine ⟨m, hm.trans (Nat.add_le_add_left hcard _), q, hq, ?_, hv⟩
  rw [hr]
  exact Set.range_subset_iff.mpr fun i => ⟨Sum.inl i, rfl⟩

end Max.Hypotheses.Electrostatics.SpherePolynomial.Balance
