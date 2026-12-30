import Max.Hypotheses.PolyMax.ComplexRoots.Peak
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # Simple roots near a parameter of maximal simple count -/

namespace Max.Hypotheses.PolyMax.ComplexRoots

open Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {A ι I : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
  [Fintype ι] {F : A → Vec ι → Vec ι} {a : A} {b : I → A} {x y : I → Vec ι}

/-- Two solutions approaching the same simple point coincide eventually. -/
theorem Simple.eventually_eq {l : Filter I} {z : Vec ι}
    (joint : ∀ w, AnalyticAt ℂ (Function.uncurry F) w) (root : Simple (F a) z)
    (near : Tendsto b l (𝓝 a)) (hx : Tendsto x l (𝓝 z)) (hy : Tendsto y l (𝓝 z))
    (sx : ∀ᶠ i in l, F (b i) (x i) = 0) (sy : ∀ᶠ i in l, F (b i) (y i) = 0) :
    ∀ᶠ i in l, x i = y i := by
  obtain ⟨_,_,_,_,uniq⟩ := root.local_branch joint
  filter_upwards [(near.prodMk_nhds hx).eventually uniq,(near.prodMk_nhds hy).eventually uniq,
    sx,sy] with i h k s t
  exact (h s).symm.trans (k t)

/-- At a maximizing parameter the finitely many local branches exhaust the
simple roots nearby. No global properness of the system is needed. -/
theorem Bounded.simple_limit {D : ℕ} {h : Bounded F D} {u : Ultrafilter I}
    (joint : ∀ w, AnalyticAt ℂ (Function.uncurry F) w) (full : a ∈ h.good)
    (near : Tendsto b u (𝓝 a)) (root : ∀ᶠ i in u, Simple (F (b i)) (x i)) :
    ∃ z, Simple (F a) z ∧ Tendsto x u (𝓝 z) := by
  classical
  have sol (j : h.fiber a) : Simple (F a) j.val := h.mem.mp j.property
  obtain ⟨g,base,an,moving⟩ := Simple.branches joint Subtype.val_injective sol
  have branch : ∀ᶠ i in u, ∃ j, g j (b i) = x i := by
    filter_upwards [near.eventually moving,root] with i hi hx
    have eq := (Bounded.complete (b := b i) full hi.1 hi.2).2
    have mem : x i ∈ h.fiber (b i) := h.mem.mpr hx
    rw [← eq] at mem
    obtain ⟨j,_,hit⟩ := Finset.mem_image.mp mem
    exact ⟨j,hit⟩
  obtain ⟨j,hj⟩ := u.eventually_exists_iff.mp branch
  refine ⟨j.val,sol j,?_⟩
  rw [← base j]
  exact ((an j).continuousAt.tendsto.comp near).congr' hj

end
end Max.Hypotheses.PolyMax.ComplexRoots
