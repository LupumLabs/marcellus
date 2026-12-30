import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Spatial
import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Birth

/-! # One simultaneous insertion at an arbitrary small saddle

The direction and strength coefficient are fixed before choosing a
neighborhood. All four conclusions hold at every sufficiently small
positive scale. No condition is placed on other equilibria.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Step

open Electrostatics Challenge Filter Topology Offplane Scale Limit Types Split
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s a z : Space} {c t : ℝ}
variable {v : Space}

/-- Local conclusions at a fixed configuration. The signs distinguish the
four witnesses. Negative mass forces the saddle into the site plane. -/
structure New (p : Fin n → Space) (q : Fin n → ℝ) (v : Space) (U : Set Space) : Prop where
  planar : ∃ x ∈ U, Peak.Maximum p q v 0 x
  again : ∃ s ∈ U, Saddle p q s
  upper : ∃ y ∈ U, 0 < ⟪v,y⟫ ∧ Crest p q y
  lower : ∃ y ∈ U, ⟪v,y⟫ < 0 ∧ Crest p q y

theorem simultaneous (unit : ‖v‖ = 1) (flat : ∀ i, ⟪v,p i⟫ = 0) (h : Saddle p q s) :
    ∃ a c, ⟪v,a⟫ = 0 ∧ 0 < c ∧ ∀ U ∈ 𝓝 s, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      point s t a ∈ U ∧ New (Scale.insert p s a t) (load q c t) v U := by
  obtain ⟨u,w,μ,τ,g⟩ := Eigen.position unit flat h
  have base := in_plane flat h.1 h.2.1
  have axis := Axial.axis g
  let a := Axial.offset • u
  let c := μ * Axial.charge
  refine ⟨a,c,axis,mul_pos g.major Axial.charge_pos,?_⟩
  intro U hu
  obtain ⟨ne,hit,hm,hd⟩ := Axial.peak g
  have top := Birth.maximum unit flat base axis h.1 ne hit hm hd hu
  obtain ⟨_,ne,hit,sm⟩ := Axial.next g
  have next := Birth.saddle h.1 ne hit sm hu
  obtain ⟨_,ne,hit,pos,hd⟩ := Spatial.above g
  have up := Birth.spatial flat base axis h.1 ne hit pos hd hu
  obtain ⟨_,ne,hit,pos,hd⟩ := Spatial.above g.flip
  have dn := Birth.spatial (v := -v) (fun i => by simp [flat i]) (by simp [base])
    (by simp [axis]) h.1 ne hit pos hd hu
  have loc : Tendsto (fun t => point s t a) (𝓝[>] (0 : ℝ)) (𝓝 s) := by
    have cont : Continuous (fun t => point s t a) := by unfold point; fun_prop
    simpa [point] using (cont.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  filter_upwards [loc.eventually hu,top,next,up,dn] with t mem max sad upper lower
  exact ⟨mem,max,sad,upper,by simpa using lower⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.Step
