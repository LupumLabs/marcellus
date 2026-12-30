import Max.Hypotheses.PolyMax.Scratch.SignSpread.Transport
import Mathlib.Topology.IsLocalHomeomorph

/-! # The time map of regular equilibria is a local homeomorphism

The strengths may follow an arbitrary continuous path. A local
implicit branch gives openness. Implicit uniqueness gives local
injectivity. Both properties hold relative to the closed time
interval, including at its endpoints and at zero strengths.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Graph

open Electrostatics Filter Topology Set Transport

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {w : unitInterval → Fin n → ℝ}

def solutions (p : Fin n → Space) (w : unitInterval → Fin n → ℝ) :=
  {z : unitInterval × Space | Nondegenerate p (w z.1) z.2}

def time (z : solutions p w) := z.val.1

theorem cont : Continuous (time (p := p) (w := w)) := continuous_subtype_val.fst

theorem open_time (cw : Continuous w) : IsOpenMap (time (p := p) (w := w)) := by
  intro S op
  obtain ⟨U,u,rfl⟩ := isOpen_induced_iff.mp op
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  have h : Nondegenerate p (w z.val.1) z.val.2 := z.property
  obtain ⟨g,base,cg,reg,_⟩ := JetPersistence.persistence_unique_at
    (F := field p) (smooth _ h.1.1) h.1.2 h.2
  have path : ContinuousAt (fun t => g (w t)) z.val.1 :=
    cg.comp cw.continuousAt
  have near : ∀ᶠ t in 𝓝 z.val.1, (t,g (w t)) ∈ U :=
    (continuousAt_id.prodMk_nhds path).eventually
      (u.eventually_mem (by simpa only [id_eq,base,Prod.mk.eta] using (show z.val ∈ U from hz)))
  have off : ∀ᶠ t in 𝓝 z.val.1, ∀ i, g (w t) ≠ p i := by
    apply eventually_all.mpr
    exact fun i => (path.ne_iff_eventually_ne continuousAt_const).mp
      (by simpa only [base] using h.1.1 i)
  change ∀ᶠ t in 𝓝 z.val.1, _
  filter_upwards [near,off,cw.continuousAt.eventually reg] with t ht away ok
  exact ⟨⟨(t,g (w t)),⟨⟨away,ok.1⟩,ok.2⟩⟩,ht,rfl⟩

theorem chart (cw : Continuous w) : IsLocalHomeomorph (time (p := p) (w := w)) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro z
  have h : Nondegenerate p (w z.val.1) z.val.2 := z.property
  obtain ⟨g,_,_,_,uniq⟩ := JetPersistence.persistence_unique_at
    (F := field p) (smooth _ h.1.1) h.1.2 h.2
  have hit : ∀ᶠ y : solutions p w in 𝓝 z, g (w (time y)) = y.val.2 := by
    have cx : Continuous (fun y : solutions p w => (w (time y),y.val.2)) :=
      (cw.comp cont).prodMk continuous_subtype_val.snd
    filter_upwards [(cx.continuousAt (x := z)).eventually uniq] with y e
    exact e.mp y.property.1.2
  obtain ⟨U,eq,op,mem⟩ := mem_nhds_iff.mp hit
  refine ⟨U,op.mem_nhds mem,Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (cont.comp continuous_subtype_val) (injOn_iff_injective.mp ?_)
    ((open_time cw).comp op.isOpenMap_subtype_val)⟩
  intro x hx y hy same
  apply Subtype.ext
  exact Prod.ext same ((eq hx).symm.trans ((congrArg (g ∘ w) same).trans (eq hy)))

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Graph
