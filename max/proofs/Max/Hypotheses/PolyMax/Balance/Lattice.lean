import Max.Hypotheses.PolyMax.Balance.Lattice.Selection
import Max.Hypotheses.PolyMax.Balance.Lattice.Tangent

/-! # Two opposing charges with a common ratio and linearly many off-plane roots

A row of `m` positive sites is accompanied by a positive pair and a
negative pair. Each site of the row and each gap gives a regular root
on either side of the site plane. At all `4*m-2` selected equilibria
the negative sites have equal distances, hence equal signed weights.
Thus fixing their normalized weight split does not bound the number of
off-plane equilibria independently of the size of the positive group.

The roots exhibited below are regular in three dimensions. The theorem
neither enumerates the entire equilibrium locus nor requires regularity
of possible additional roots.
-/

namespace Max.Hypotheses.PolyMax.Balance.Lattice

open Electrostatics Set Filter Topology

set_option autoImplicit false
noncomputable section

/-- For every sufficiently small positive spacing, choose the two background
amplitudes so that each site and gap gives a pair of regular equilibria. -/
theorem scaled (m : ℕ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ u : ℝ × ℝ, 0 < u.1 ∧ 0 < amplitude s u ∧
      ∃ x : Window m × Bool → Space, Function.Injective x ∧ ∀ k,
        x k ∉ affineSpan ℝ (range (sites m s)) ∧
        Nondegenerate (sites m s) (charges m s u) (x k) ∧
        dist (x k) (sites m s (.inl 0)) = dist (x k) (sites m s (.inl 1)) := by
  filter_upwards [(select m).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s h hs
  change 0 < s at hs
  obtain ⟨u,c⟩ := h
  obtain ⟨z,inj,roots⟩ := c.points
  refine ⟨u,c.fst_pos,c.snd_pos,point s ∘ z,(point_injective hs).comp inj,fun k => ?_⟩
  obtain ⟨nz,hit,pos⟩ := roots k
  refine ⟨off m hs nz,regular hs nz hit pos (c.regular _ nz hit),?_⟩
  exact (dist_near s (z k) (Or.inl rfl)).trans (dist_near s (z k) (Or.inr rfl)).symm

private theorem reindex {ι κ : Type} [Fintype ι] [Fintype κ]
    {p : ι → Space} {q : ι → ℝ} {x : Space} (e : κ ≃ ι) (h : Nondegenerate p q x) :
    Nondegenerate (p ∘ e) (q ∘ e) x := by
  have same : field (p ∘ e) (q ∘ e) = field p q := by
    funext y
    exact e.sum_comp (fun i => weight p q y i • (y - p i))
  unfold Nondegenerate Equilibrium
  rw [same]
  exact ⟨⟨fun i => h.1.1 (e i),h.1.2⟩,h.2⟩

/-- With `m+4` coplanar sites, precisely two negative, there are examples
with at least `4*m-2` distinct regular off-plane equilibria all having
the same negative distance ratio and the same negative weight ratio. -/
theorem lower (m : ℕ) (hm : 0 < m) :
    ∃ (p : Fin (m+4) → Space) (q : Fin (m+4) → ℝ) (i j : Fin (m+4)),
      Function.Injective p ∧ Module.finrank ℝ (vectorSpan ℝ (range p)) = 2 ∧
      i ≠ j ∧ q i = q j ∧ q i < 0 ∧ (∀ k, k ≠ i → k ≠ j → 0 < q k) ∧
      ∃ x : Fin (4*m-2) → Space, Function.Injective x ∧ ∀ k,
        x k ∉ affineSpan ℝ (range p) ∧ Nondegenerate p q (x k) ∧
        Exceptional p q (x k) ∧ dist (x k) (p i) = dist (x k) (p j) ∧
        weight p q (x k) i = weight p q (x k) j := by
  obtain ⟨s,h,hs⟩ := ((scaled m).and self_mem_nhdsWithin).exists
  change 0 < s at hs
  obtain ⟨u,hu,hb,x,inj,roots⟩ := h
  let e : Fin (m+4) ≃ Fin 4 ⊕ Fin m :=
    (Fintype.equivFinOfCardEq (by simp [Nat.add_comm])).symm
  let f : Fin (4*m-2) ≃ Window m × Bool :=
    (Fintype.equivFinOfCardEq (by simp [Window]; omega)).symm
  have same : range (sites m s ∘ e) = range (sites m s) := e.surjective.range_comp _
  let i := e.symm (.inl 0)
  let j := e.symm (.inl 1)
  have hi : e i = .inl 0 := e.apply_symm_apply _
  have hj : e j = .inl 1 := e.apply_symm_apply _
  have ne : i ≠ j := by
    intro eq
    have := hi.symm.trans ((congrArg e eq).trans hj)
    exact zero_ne_one (Sum.inl.inj this)
  have hn := negative m s hu
  have eq : (charges m s u ∘ e) i = (charges m s u ∘ e) j := by
    rw [Function.comp_apply,Function.comp_apply,hi,hj]
    exact hn.1
  refine ⟨sites m s ∘ e, charges m s u ∘ e,i,j,(sites_injective m hs).comp e.injective,
    by rw [same]; exact dimension m s,ne,eq,?_,?_,x ∘ f,inj.comp f.injective,fun k => ?_⟩
  · rw [Function.comp_apply,hi]
    exact hn.2
  · intro k ki kj
    exact positive m hs hb (e k) (by rw [← hi]; exact e.injective.ne ki)
      (by rw [← hj]; exact e.injective.ne kj)
  · obtain ⟨out,reg,dist_eq⟩ := roots (f k)
    have off : (x ∘ f) k ∉ affineSpan ℝ (range (sites m s ∘ e)) := by rw [same]; exact out
    have r := reindex e reg
    have d : dist (x (f k)) ((sites m s ∘ e) i) = dist (x (f k)) ((sites m s ∘ e) j) := by
      rw [Function.comp_apply,Function.comp_apply,hi,hj]
      exact dist_eq
    refine ⟨off,r,exceptional_of_off_span r.1 off,d,?_⟩
    rw [weight,weight,eq]
    exact congrArg (fun r : ℝ => (charges m s u ∘ e) j / r^3) d

end
end Max.Hypotheses.PolyMax.Balance.Lattice
