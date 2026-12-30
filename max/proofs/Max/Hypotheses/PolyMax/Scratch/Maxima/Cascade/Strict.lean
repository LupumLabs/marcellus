import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Tilt

/-! # The strict crest count after a tilt

For each m ≥ 1 there are exactly two negative labels and m positive ones
with at least 2m−1 distinct reciprocal-distance records of negative-mass
crests. All the witnesses persist under sufficiently small positive tilts
of a single source, with the other sites and all strengths fixed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Strict

open Challenge Filter Topology Offplane Scale Types Frame Retain Growth Iteration Tilt
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n r m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {k l j : Fin n}
variable {u w v : Space}

theorem records (pos : ∀ i, i ≠ k → i ≠ l → 0 < q i) (a : Plenty r (Tilt.Strict p q)) :
    (r : ℕ∞) ≤ (Coordinates.pair p k l '' {x | Tilt.Strict p q x}).encard := by
  have inj : Set.InjOn (Coordinates.pair p k l) {x | Tilt.Strict p q x} :=
    fun _ x _ y => Coordinates.strict pos x.1.1 y.1.1 x.2
  rw [inj.encard_image]
  exact Planar.count a

theorem eventually (h : Layout p q u w v k l j) (g : Stock p q v w r) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Function.Injective (shift p j v t) ∧
      (↑(r+1+r) : ℕ∞) ≤ (Coordinates.pair (shift p j v t) k l ''
        {x | Tilt.Strict (shift p j v t) q x}).encard := by
  filter_upwards [many h.inj h.axes.third h.flat (h.pos j h.jk h.jl) (Census.chosen h g)]
    with t good
  exact ⟨good.1,records h.pos good.2⟩

/-- A lower bound for strict crests, counted as records or as spatial points. -/
theorem lower (hm : 0 < m) :
    ∃ (p : Fin (m+2) → Space) (q : Fin (m+2) → ℝ) (k l : Fin (m+2)),
      Function.Injective p ∧ k ≠ l ∧ q k < 0 ∧ q l < 0 ∧
      (∀ i, i ≠ k → i ≠ l → 0 < q i) ∧ {i | 0 < q i}.encard = m ∧
      (↑(2*m-1) : ℕ∞) ≤ (Coordinates.pair p k l '' {x | Tilt.Strict p q x}).encard ∧
      (↑(2*m-1) : ℕ∞) ≤ {x | Crest p q x ∧ mass p q x < 0}.encard := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let v : Space := !₂[0,0,1]
  have unit : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
    simp [v,Fin.sum_univ_three]
  obtain ⟨u,w,un,wn,uw,vu,vw,_⟩ := Offplane.frame unit
  obtain ⟨p,q,k,l,j,h,g⟩ := every (u := u) (w := w) (v := v) ⟨un,wn,unit,uw,vu,vw⟩ r
  obtain ⟨t,inj,num⟩ := (eventually h g).exists
  rw [show 2*r.succ-1 = r+1+r by omega]
  exact ⟨shift p j v t,q,k,l,inj,h.kl,h.fst.trans_lt Start.signs.1,
    h.snd.trans_lt Start.signs.1,h.pos,(Planar.sites h (r := r) rfl).1,num,
    num.trans (Set.encard_image_le _ _)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Strict
