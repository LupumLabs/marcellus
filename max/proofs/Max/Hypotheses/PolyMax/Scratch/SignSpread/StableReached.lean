import Max.Hypotheses.PolyMax.Scratch.SignSpread.StableTip

/-! # Moving the first ordinary arrival of a fixed start

One map of arrays to tips works for every incoming start of this one
event. Existence comes from persistence of entry and a compact empty
window. Uniqueness comes separately from the bordered equations.
Thus several incoming lifts cannot quietly be charged to different
perturbed folds.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.StableReached

open Electrostatics Challenge Folds Set Filter Topology Prepared EndMap StableChart StableSystem

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)
open StableTip

variable {n : ℕ} {A : P n} {i : Fin n} {t : unitInterval} {x z v : Space}
  {g : P n → State} {y : Tip}

theorem move (good : StableTip.Good i A (t,z,v)) (h : Branch i A (time A.2 i t) z v g)
    (hit : Ends A.1 A.2 i x t z) :
    ∀ᶠ w : P n × Space in 𝓝 (A,x), Nondegenerate w.1.1 w.1.2 w.2 →
      Reached i w.1 w.2 (tip i g w.1) := by
  obtain ⟨U,ua,V,vt,sub⟩ := mem_nhds_prod_iff.mp (recognize good h)
  have reach := StableArrival.nearby (A := A) good.1 good.2.1 hit good.2.2.1 good.2.2.2 vt
  filter_upwards [continuousAt_fst.eventually ua,reach] with w a r reg
  obtain ⟨u,hu,e⟩ := r reg
  obtain ⟨st,sp,k⟩ := sub (show (w.1,u) ∈ U ×ˢ V from ⟨a,hu⟩) e.1
  exact ⟨by rw [st,sp]; exact e,k⟩

theorem persist (good : StableTip.Good i A y) :
    ∃ f : P n → Tip, f A = y ∧ ContinuousAt f A ∧
      ∀ x, Ends A.1 A.2 i x y.1 y.2.1 →
        ∀ᶠ w : P n × Space in 𝓝 (A,x), Nondegenerate w.1.1 w.1.2 w.2 →
          Reached i w.1 w.2 (f w.1) := by
  obtain ⟨t,z,v⟩ := y
  obtain ⟨g,h⟩ := branch (A := A) good.2.2.1 good.2.2.2
  exact ⟨tip i g,center good.1 h,cont good.1 h.cont,fun _ e => move good h e⟩

theorem along {f : P n → Space} (eq : f A = x) (c : ContinuousAt f A)
    (reg : ∀ᶠ B in 𝓝 A, Nondegenerate B.1 B.2 (f B))
    {u : P n → Tip}
    (h : ∀ᶠ w : P n × Space in 𝓝 (A,x), Nondegenerate w.1.1 w.1.2 w.2 →
      Reached i w.1 w.2 (u w.1)) :
    ∀ᶠ B in 𝓝 A, Reached i B (f B) (u B) := by
  rw [← eq] at h
  filter_upwards [reg,(continuousAt_id.prodMk_nhds c).eventually h] with b r e using e r

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.StableReached
