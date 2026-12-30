import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyOutside

/-! # A compact neighborhood of directions before choosing the split size

The same terminal height and spatial compact work throughout a small
closed neighborhood of every nonzero direction. Both statements are
still true at the coincident split and remain true under perturbation.
The split size can be chosen after the directional neighborhood.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyReady

open Electrostatics Level Challenge.Record Set Filter Topology RayCopyTrap RayCopyCount
open RayCopyRegion RayCopyOpen RayCopyOutside
set_option autoImplicit false
noncomputable section

variable {n m k : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {d : Space} {R : ℝ} {K : Set Space}

structure Ready (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin m → Space)
    (k : ℕ) (K : Set Space) (R : ℝ) (d : Space) : Prop where
  far : Away p K
  safe : Shelter p q z (R • d) K
  last : Finish p q (R • d) K k

theorem stable (cp : IsCompact K) (h : Ready p q z k K R d) :
    ∀ᶠ w in 𝓝 (((p,q),z),d), Ready w.1.1.1 w.1.1.2 w.1.2 k K R w.2 := by
  have a : Continuous (fun w : Frame n m × Space => (w.1,R • w.2)) := by fun_prop
  have b : Continuous (fun w : Frame n m × Space => (w.1.1,R • w.2)) := by fun_prop
  filter_upwards [a.continuousAt.eventually (shelter cp h.far h.safe),
    b.continuousAt.eventually (finish cp h.far h.last),
    continuousAt_fst.fst.fst.eventually (away cp h.far)] with w safe last far
  exact ⟨far,safe,last⟩

theorem copied (h : Ready p q z k K R d) (i : Fin n) (t : ℝ) :
    Ready (duplicate p i) (split q i t) z k K R d := by
  refine ⟨fun x hx => duplicate_off (h.far x hx) i,?_,?_⟩
  · simpa only [Shelter,same] using h.safe
  have id : fiber (duplicate p i) (split q i t) (R • d) K = fiber p q (R • d) K := by
    simp only [fiber,same]
  refine ⟨id.symm ▸ h.last.finite,by rw [id]; exact h.last.bound,?_⟩
  intro x hx
  obtain ⟨inside,r⟩ := h.last.good x (id ▸ hx)
  exact ⟨inside,duplicate_off r.off i,by rw [same]; exact r.value,by rw [same]; exact r.bij⟩

theorem patch (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (live : d ≠ 0) :
    ∃ R > 0, ∃ K V : Set Space, IsCompact K ∧ IsCompact V ∧ d ∈ interior V ∧
      ∀ u ∈ V, Ready p q z n K R u := by
  obtain ⟨R,⟨w,high,_⟩,pos⟩ := ((RayHigh.eventual hp hq live).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨K,cp,off,ok,last⟩ :=
    exists_region hp hq s (smul_ne_zero pos.ne' live) high
  have base : Ready p q z n K R d := ⟨off,ok,last⟩
  have near : ∀ᶠ u in 𝓝 d, Ready p q z n K R u :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually (stable cp base)
  obtain ⟨V,cv,mem,sub⟩ :=
    exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr near)
  exact ⟨R,pos,K,V,cp,cv,mem,fun _ h => interior_subset (sub h)⟩

def cleared (w : Frame (n+1) m) (L : ℕ) (d : Space) :=
  ∃ R > 0, ∃ K : Set Space, IsCompact K ∧ Ready w.1.1 w.1.2 w.2 n K R d ∧
    Miss L w.1.1 w.1.2 K

theorem common (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (live : d ≠ 0) (i : Fin n) (L : ℕ) :
    ∃ U ∈ 𝓝 d, ∀ᶠ t : ℝ in atTop, ∀ᶠ w in 𝓝 ((duplicate p i,split q i t),z),
      ∀ u ∈ U, cleared w L u := by
  obtain ⟨R,pos,K,V,cp,cv,mem,stock⟩ := patch hp hq s live
  refine ⟨V,mem_interior_iff_mem_nhds.mp mem,?_⟩
  filter_upwards [unpaid cp (stock d (interior_subset mem)).far q i L] with t silent
  have all : ∀ᶠ w in 𝓝 ((duplicate p i,split q i t),z),
      ∀ u ∈ V, Ready w.1.1 w.1.2 w.2 n K R u :=
    cv.eventually_forall_of_forall_eventually fun _ h => stable cp (copied (stock _ h) i t)
  filter_upwards [all,continuousAt_fst.eventually silent] with w ok miss u hu
  exact ⟨R,pos,K,cp,ok _ hu,miss⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyReady
