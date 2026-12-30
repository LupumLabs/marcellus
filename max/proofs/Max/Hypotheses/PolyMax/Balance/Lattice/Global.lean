import Max.Hypotheses.PolyMax.Balance.Lattice.Global.Exceptional
import Max.Hypotheses.PolyMax.Balance.Lattice.Global.Persistence
import Max.Hypotheses.PolyMax.Balance.Control

/-! # Globally regular signed lattices with two negative charges

For a row of at least two sites one may keep every position and all
but two row strengths fixed. A generic small perturbation of those
strengths makes *every* equilibrium regular. The two negative distances
agree at every off-plane equilibrium. There are at least `4*m-2` such
points for `m+4` sites. For the shortest row the separate rational
five-site example gives four off-plane points.
-/

namespace Max.Hypotheses.PolyMax.Balance.Lattice

open Electrostatics Set Filter Topology

set_option autoImplicit false
noncomputable section

private theorem five_dimension :
    Module.finrank ℝ (vectorSpan ℝ (range Control.sites)) = 2 := by
  have proper := Control.proper
  rw [ne_eq,AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial ℝ Space Space]
    at proper
  have lower := mt collinear_iff_finrank_le_one.mpr Control.noncollinear
  have upper := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
  rw [finrank_top,show Module.finrank ℝ Space = 3 by simp [Space]] at upper
  omega

/-- The two adjustable sites may be chosen arbitrarily within the row.
The two normal coefficients are simultaneously nonzero at every axial
equilibrium for generic small increments. -/
theorem fixed_sites {m : ℕ} {i j : Fin m} (ne : i ≠ j) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ (u : ℝ × ℝ) (hs : 0 < s),
      0 < u.1 ∧ 0 < amplitude s u ∧
      ∃ᶠ t in 𝓝 (0 : ℝ × ℝ),
        let D : Family m := ⟨s,u,i,j,hs,ne⟩
        (∀ k, 0 < D.row t k ∧ D.row t k < s^3) ∧
        (∀ x, Equilibrium D.p (D.q t) x → Nondegenerate D.p (D.q t) x) ∧
        (∀ x, Exceptional D.p (D.q t) x → dist x (D.p (.inl 0)) = dist x (D.p (.inl 1))) ∧
        ∃ y : Window m × Bool → Space, Function.Injective y ∧ ∀ k,
          y k ∉ affineSpan ℝ (range D.p) ∧ Equilibrium D.p (D.q t) (y k) := by
  filter_upwards [choose_controlled m,self_mem_nhdsWithin] with s h hs
  obtain ⟨u,c,ctl⟩ := h
  exact ⟨u,hs,c.fst_pos,c.snd_pos,Family.frequently ⟨s,u,i,j,hs,ne⟩ c ctl⟩

private theorem window_card {m : ℕ} (hm : 0 < m) {y : Window m × Bool → Space}
    (inj : Function.Injective y) :
    (range y).encard = ↑(4*m-2 : ℕ) := by
  let e : Fin (4*m-2) ≃ Window m × Bool :=
    (Fintype.equivFinOfCardEq (by simp [Window]; omega)).symm
  rw [← e.surjective.range_comp y,← image_univ,(inj.comp e.injective).encard_image,encard_univ]
  simp

/-- A linear lower bound with global regularity and one common distance
ratio for the entire off-plane locus. In the five-site case the witness
is the unit-magnitude configuration of `Balance.Control`. -/
theorem global_lower (m : ℕ) (hm : 0 < m) :
    ∃ (p : Fin (m+4) → Space) (q : Fin (m+4) → ℝ) (i j : Fin (m+4)),
      Function.Injective p ∧ Module.finrank ℝ (vectorSpan ℝ (range p)) = 2 ∧
      i ≠ j ∧ q i = q j ∧ q i < 0 ∧ (∀ k, k ≠ i → k ≠ j → 0 < q k) ∧
      (∀ x, Equilibrium p q x → Nondegenerate p q x) ∧
      (∀ x, Equilibrium p q x → x ∉ affineSpan ℝ (range p) → dist x (p i) = dist x (p j)) ∧
      ↑(4*m-2 : ℕ) ≤ {x | Equilibrium p q x ∧ x ∉ affineSpan ℝ (range p)}.encard := by
  by_cases one : m = 1
  · subst m
    refine ⟨Control.sites,Control.charges,0,1,Control.injective,five_dimension,
      zero_ne_one,rfl,(Control.negative_iff 0).mpr (Or.inl rfl),?_,Control.regular,?_,?_⟩
    · intro k a b
      exact lt_of_le_of_ne (not_lt.mp (fun h => (Control.negative_iff k).mp h |>.elim a b))
        (Control.nonzero k).symm
    · intro x h out
      exact (div_eq_one_iff_eq (dist_ne_zero.mpr (h.1 1))).mp
        (Control.offPlane_ratio ⟨h,out⟩ ((Control.negative_iff 0).mpr (Or.inl rfl))
          ((Control.negative_iff 1).mpr (Or.inr rfl)))
    · change ↑(4*1-2 : ℕ) ≤ Control.offPlane.encard
      rw [Control.offPlane_encard]
      norm_num
  let k : Fin m := ⟨0,hm⟩
  let l : Fin m := ⟨1,by omega⟩
  have ne : k ≠ l := by simp [k,l]
  obtain ⟨s,u,hs,a,b,h⟩ := (fixed_sites ne).exists
  let D : Family m := ⟨s,u,k,l,hs,ne⟩
  obtain ⟨t,small,reg,ratio,y,inj,roots⟩ := h.exists
  let e : Fin (m+4) ≃ Fin 4 ⊕ Fin m :=
    (Fintype.equivFinOfCardEq (by simp [Nat.add_comm])).symm
  have same : range (D.p ∘ e) = range D.p := e.surjective.range_comp _
  let i := e.symm (.inl 0)
  let j := e.symm (.inl 1)
  have hi : e i = .inl 0 := e.apply_symm_apply _
  have hj : e j = .inl 1 := e.apply_symm_apply _
  have distinct : i ≠ j := fun z => zero_ne_one
    (Sum.inl.inj (hi.symm.trans ((congrArg e z).trans hj)))
  have field_eq : field (D.p ∘ e) (D.q t ∘ e) = field D.p (D.q t) := by
    funext x
    exact e.sum_comp (fun i => weight D.p (D.q t) x i • (x - D.p i))
  have equiv (x : Space) :
      Equilibrium (D.p ∘ e) (D.q t ∘ e) x ↔ Equilibrium D.p (D.q t) x := by
    unfold Equilibrium
    rw [field_eq]
    apply and_congr_left'
    constructor
    · intro a k
      obtain ⟨z,rfl⟩ := e.surjective k
      exact a z
    · exact fun a k => a (e k)
  refine ⟨D.p ∘ e,D.q t ∘ e,i,j,(sites_injective m hs).comp e.injective,
    by rw [same]; exact dimension m s,distinct,?_,?_,?_,?_,?_,?_⟩
  · rw [Function.comp_apply,Function.comp_apply,hi,hj]
    rfl
  · rw [Function.comp_apply,hi]
    exact (negative m s a).2
  · intro f fi fj
    have z : e f ≠ .inl 0 := hi ▸ e.injective.ne fi
    have w : e f ≠ .inl 1 := hj ▸ e.injective.ne fj
    rw [Function.comp_apply]
    generalize e f = g at *
    rcases g with r|r
    · exact positive m hs b (.inl r) z w
    · exact (small r).1
  · intro x hx
    refine ⟨hx,?_⟩
    rw [field_eq]
    exact (reg x ((equiv x).mp hx)).2
  · intro x hx out
    rw [same] at out
    rw [Function.comp_apply,Function.comp_apply,hi,hj]
    exact ratio x (exceptional_of_off_span ((equiv x).mp hx) out)
  · rw [← window_card hm inj]
    apply encard_mono
    rintro _ ⟨f,rfl⟩
    exact ⟨(equiv _).mpr (roots f).2,by rw [same]; exact (roots f).1⟩

end
end Max.Hypotheses.PolyMax.Balance.Lattice
