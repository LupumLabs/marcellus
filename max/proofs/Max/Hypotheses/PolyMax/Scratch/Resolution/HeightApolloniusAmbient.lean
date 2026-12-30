import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusSquare

/-! # An ambient product of distinct squared distances is never a square

On any nontrivial generalized sphere through a selected source, its
normalized distance profile is nonconstant and cannot equal another
such profile. Approach the source within the common pole-free set to
test these claims. Taking the zero equation gives the full spatial
case without extra position assumptions.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusAmbient

open HeightApolloniusForm HeightApolloniusProfiles HeightApolloniusSurface
open HeightApolloniusRestriction HeightApolloniusFibers Finset Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {p : ι → Space} {s : Finset ι} {i : ι} {A : Form}

theorem through (two : (surface A).Nontrivial) (hit : value A (p i) = 0)
    (inj : Set.InjOn p s) (hi : i ∈ s) : ¬ Square A p s := by
  classical
  intro sq
  obtain ⟨x,hx,good⟩ := pivot two sq
  let f := fun j y => dist y (p j) / dist x (p j)
  let F (j) := profile (visible A p s) x (p j)
  have see (g : Space → ℝ) (cg : Continuous g)
      (agree : ∀ y ∈ visible A p s, f i y = g y) : g (p i) = 0 := by
    have cf : Continuous (f i) := by unfold f; fun_prop
    by_contra ne
    obtain ⟨y,hy,bad⟩ := ((nearby two hit p s).and_eventually
      ((cg.sub cf).continuousAt.eventually_ne
        (show g (p i)-f i (p i) ≠ 0 by simpa [f] using ne))).exists
    exact bad (sub_eq_zero.mpr (agree y hy).symm)
  have live : F i ≠ 1 := by
    intro eq
    exact one_ne_zero (see (fun _ => 1) continuous_const (fun y hy => congrFun eq ⟨y,hy⟩))
  have only : s.filter (fun j => F j = F i) = {i} := by
    ext j
    rw [mem_filter,mem_singleton]
    refine ⟨fun h => ?_,by rintro rfl; exact ⟨hi,rfl⟩⟩
    have z := see (f j) (by unfold f; fun_prop) fun y hy => congrFun h.2.symm ⟨y,hy⟩
    have same := (div_eq_zero_iff.mp z).resolve_right (dist_ne_zero.mpr (hx.2 j h.1))
    exact inj h.1 hi (dist_eq_zero.mp same).symm
  have even := necessary hx good (F i) live
  change Even (s.filter fun j => F j = F i).card at even
  simp [only] at even

theorem ambient (inj : Set.InjOn p s) (hs : s.Nonempty) : ¬Square 0 p s := by
  obtain ⟨i,hi⟩ := hs
  have all : ∀ y, value 0 y = 0 := (zero_iff 0).mpr rfl
  have two : (surface 0).Nontrivial := by
    obtain ⟨x,y,ne⟩ := exists_pair_ne Space
    exact ⟨x,all x,y,all y,ne⟩
  exact through two (all (p i)) inj hi

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusAmbient
