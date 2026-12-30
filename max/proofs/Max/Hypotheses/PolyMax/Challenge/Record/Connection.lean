import Max.Hypotheses.PolyMax.Challenge.Record.Connection.Annulus
import Max.Hypotheses.PolyMax.Challenge.Record.Exact

/-! # All equilibria of an exact split lie in one small-field component

The new branch stays much farther from the fixed pole than the
separation. The closed annulus from that branch to the anchor lies
in the small-field region. Its compactness makes the connection stable
under joint perturbations of sites and charges.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Set Metric Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
    {e : Space} {δ τ : ℝ}


private theorem compact_annulus (a : Space) (r R : ℝ) :
    IsCompact {y | r ≤ ‖y-a‖ ∧ ‖y-a‖ ≤ R} := by
  have eq : {y | r ≤ ‖y-a‖ ∧ ‖y-a‖ ≤ R} =
      {y | r ≤ ‖y-a‖} ∩ closedBall a R := by
    ext y
    simp only [mem_setOf_eq,mem_inter_iff,mem_closedBall,dist_eq_norm]
  rw [eq]
  exact (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const (by fun_prop))

theorem exact_connected (hp : Function.Injective p) (hq : ∀ j, q j ≠ 0)
    (mass : (∑ j, q j) ≠ 0 ∨ (∑ j, q j • p j) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (i : Fin n) (he : ‖e‖ = 1) (hδ : 0 < δ) (hτ : 0 < τ) :
    ∀ᶠ t in atTop, ∀ᶠ s in 𝓝[≠] (0 : ℝ), ExactSplit p q i e δ t s ∧
      ∃ U : Set Space, IsOpen U ∧ IsPreconnected U ∧
        {x | Equilibrium (shift p i e s) (split q i t) x} ⊆ U ∧
        ∀ᶠ z in 𝓝 (shift p i e s,split q i t), U ⊆ smallField z.1 z.2 τ := by
  letI : Finite {x | Equilibrium p q x} := finite_coe_iff.mpr (old_finite hp hq mass reg i)
  obtain ⟨R,C,hR,_,off,zone⟩ := annulus hp q i he hτ
  filter_upwards [zone,anchored (q := q) i hτ off,birth_far hp i (hq i) he C,
    exact_split_in hp hq mass reg i he hδ] with t low net far exact'
  obtain ⟨U,op,con,anchor,old,stable⟩ := net
  have near := ((shift_tendsto p i e).prodMk_nhds tendsto_const_nhds).eventually
    stable.eventually_nhds
  filter_upwards [near.filter_mono nhdsWithin_le_nhds,far,exact' U op old R hR]
    with s safe away hs
  obtain ⟨ok,y,root,hy,rest⟩ := hs
  have hr : 0 < ‖y-p i‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (by simpa using root.1 i.succ))
  have inner : {x | ‖y-p i‖ ≤ ‖x-p i‖ ∧ ‖x-p i‖ ≤ R} ⊆
      smallField (shift p i e s) (split q i t) τ :=
    fun x hx => low s x (hr.trans_le hx.1) hx.2 ((away y root).trans hx.1)
  obtain ⟨V,op',con',sub,safe'⟩ := Conditioned.smallField_neighborhood
    (compact_annulus _ _ _) (connected_annulus _ _ _ hr) inner
  have attach : p i + R • e ∈ V := by
    apply sub
    simp only [mem_setOf_eq,add_sub_cancel_left,norm_smul,he,mul_one,Real.norm_of_nonneg hR.le]
    exact ⟨hy.le,le_rfl⟩
  refine ⟨ok,U ∪ V,op.union op',con.union _ anchor attach con',?_,?_⟩
  · intro x hx
    by_cases eq : x = y
    · subst x
      exact Or.inr (sub ⟨le_rfl,hy.le⟩)
    exact Or.inl (rest x hx eq)
  filter_upwards [safe,safe'] with z a b using union_subset a b

end
end Max.Hypotheses.PolyMax.Challenge.Record
