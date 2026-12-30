import Max.Hypotheses.PolyMax.Challenge.Parity
import Max.Hypotheses.PolyMax.Challenge.Path.Endpoints

/-! # Intermediate regular counts along a path

At each time the neighboring regular counts lie in a window of width
two. The windows need no global enumeration. For a proposed count m,
cover the interval by the open sets excluding counts below m−1 and
above m+1. In their overlap parity forces the exact count m.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Path

open Electrostatics Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {n k l m : ℕ} {z : P n} {path : ℝ → P n} {c t : ℝ}

theorem AtCount.unique (h : AtCount z k) (g : AtCount z l) : k = l :=
  Nat.cast_injective (R := ℕ∞) (h.count.symm.trans g.count)

theorem AtCount.parity (h : AtCount z k) (ok : Good z) : (k+1)%2 = n%2 := by
  obtain ⟨S,all,eq⟩ := regular_parity ok.injective ok.active ok.mass h.reg
  have card := h.count
  rw [← all,encard_coe_eq_coe_finsetCard,Nat.cast_inj] at card
  rwa [← card]

def Window (path : ℝ → P n) (t : ℝ) : Prop :=
  ∃ k : ℕ, ∀ᶠ s in 𝓝[≠] t, ∃ l : ℕ, AtCount (path s) l ∧ k ≤ l ∧ l ≤ k+2

theorem Window.centered_of_stable (w : Window path t)
    (stable : ∀ i, AtCount (path t) i → ∀ᶠ s in 𝓝 t, AtCount (path s) i) :
    ∃ k : ℕ, ∀ᶠ s in 𝓝 t, ∀ l, AtCount (path s) l → k ≤ l ∧ l ≤ k+2 := by
  by_cases hit : ∃ k, AtCount (path t) k
  · obtain ⟨k,h⟩ := hit
    refine ⟨k,?_⟩
    filter_upwards [stable k h] with s hs l hl
    exact (hs.unique hl) ▸ ⟨le_rfl,Nat.le_add_right ..⟩
  obtain ⟨k,near⟩ := w
  refine ⟨k,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp near] with s hs l hl
  by_cases same : s = t
  · exact (hit ⟨l,same ▸ hl⟩).elim
  obtain ⟨j,hj,size⟩ := hs same
  exact (hj.unique hl) ▸ size

theorem Window.centered (w : Window path t) (ct : Continuous path) (ok : Good (path t)) :
    ∃ k : ℕ, ∀ᶠ s in 𝓝 t, ∀ l, AtCount (path s) l → k ≤ l ∧ l ≤ k+2 :=
  w.centered_of_stable fun _ h => (ct.tendsto t).eventually (h.near ok)

private theorem approach (pos : 0 < c) (inside : t ∈ Icc 0 c)
    {Q : ℝ → Prop} (near : ∀ᶠ s in 𝓝[≠] t, Q s) : ∃ s ∈ Icc 0 c, Q s := by
  rcases inside.2.eq_or_lt with rfl|lt
  · obtain ⟨x,hx,h⟩ := ((show ∀ᶠ x in 𝓝[<] t, x ∈ Ioo 0 t from Ioo_mem_nhdsLT pos).and
      (near.filter_mono (nhdsLT_le_nhdsNE _))).exists
    exact ⟨x,Ioo_subset_Icc_self hx,h⟩
  obtain ⟨x,hx,h⟩ := ((show ∀ᶠ x in 𝓝[>] t, x ∈ Ioo t c from Ioo_mem_nhdsGT lt).and
    (near.filter_mono (nhdsGT_le_nhdsNE _))).exists
  exact ⟨x,⟨inside.1.trans hx.1.le,hx.2.le⟩,h⟩

theorem intermediate (pos : 0 < c) (ct : Continuous path)
    (ok : ∀ t ∈ Icc 0 c, Good (path t)) (start : AtCount (path 0) k) (finish : AtCount (path c) l)
    (change : ∀ t ∈ Icc 0 c, Window path t) (lo : l ≤ m) (hi : m ≤ k) (parity : (m+1)%2 = n%2) :
    ∃ t ∈ Icc 0 c, AtCount (path t) m := by
  let U := {s | ∀ j, AtCount (path s) j → m ≤ j+1}
  let V := {s | ∀ j, AtCount (path s) j → j ≤ m+1}
  have cover : Icc 0 c ⊆ interior U ∪ interior V := by
    intro t ht
    obtain ⟨i,w⟩ := (change t ht).centered ct (ok t ht)
    rcases le_or_gt m (i+1) with hm|hm
    · refine Or.inl (mem_interior_iff_mem_nhds.mpr ?_)
      filter_upwards [w] with s hs j hj
      exact hm.trans (Nat.succ_le_succ (hs j hj).1)
    refine Or.inr (mem_interior_iff_mem_nhds.mpr ?_)
    filter_upwards [w] with s hs j hj
    exact (hs j hj).2.trans (by omega)
  have zero : 0 ∈ Icc 0 c := left_mem_Icc.mpr pos.le
  have endpt : c ∈ Icc 0 c := right_mem_Icc.mpr pos.le
  have hu : 0 ∈ interior U := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(ct.tendsto 0).eventually (start.near (ok _ zero))] with s h j hj
    rw [← h.unique hj]
    omega
  have hv : c ∈ interior V := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(ct.tendsto c).eventually (finish.near (ok _ endpt))] with s h j hj
    rw [← h.unique hj]
    omega
  obtain ⟨t,ht,hu',hv'⟩ := isPreconnected_Icc (interior U) (interior V)
    isOpen_interior isOpen_interior cover ⟨0,zero,hu⟩ ⟨c,endpt,hv⟩
  obtain ⟨i,w⟩ := change t ht
  have near : ∀ᶠ s in 𝓝[≠] t, Good (path s) → AtCount (path s) m := by
    filter_upwards [w,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hu'),
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hv')] with s hs u v good
    obtain ⟨j,hj,_⟩ := hs
    have par := hj.parity good
    have low := u j hj
    have high := v j hj
    exact (show j = m by omega) ▸ hj
  obtain ⟨s,hs,h⟩ := approach pos ht near
  exact ⟨s,hs,h (ok s hs)⟩

end
end Max.Hypotheses.PolyMax.Challenge.Path
