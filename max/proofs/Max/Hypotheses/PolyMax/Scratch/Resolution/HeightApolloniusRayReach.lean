import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayFiber

/-! # Excluding the singular arc by approach or local countability

Actual accessibility supplies regular observations on the same
ray arbitrarily close to the event. Local countability of the entire
critical fiber is an independent sufficient condition. Countability
of a chosen sample alone would not imply this isolation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayReach

open Electrostatics Diagonal.Level Diagonal Diagonal.RayDirection Diagonal.RayTransverse
open HeightApolloniusRayChart HeightApolloniusRayFiber
open Filter Topology Set MeasureTheory

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}
  {c x : Space} {s : Sample p q 0 z}

theorem uncountable (sheet : Sheet p q c x) {U : Set Space} (near : U ∈ 𝓝 x) :
    ¬ (U ∩ {y | Critical p q c y}).Countable := by
  obtain ⟨t,f,g,smooth,at0,hit⟩ := sheet.2
  intro small
  have tend : Tendsto f (𝓝 t) (𝓝 x) := by rw [← at0]; exact smooth.continuousAt
  have h : g '' (U ∩ {y | Critical p q c y}) ∈ 𝓝 t := by
    filter_upwards [hit,tend near] with s hs ok
    exact ⟨_,⟨ok,hs.1⟩,hs.2⟩
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp h
  exact (Metric.measure_ball_pos volume t pos).ne'
    (((small.image g).mono sub).measure_zero volume)

theorem countable (h : Critical p q c x) (ne : c ≠ 0) (tr : Transverse p q c x)
    {U : Set Space} (near : U ∈ 𝓝 x) (small : (U ∩ {y | Critical p q c y}).Countable) :
    Isolated p q c x :=
  (dichotomy h ne tr).resolve_right fun sheet => uncountable sheet near small

theorem regular_near (hit : Accessible c s x) :
    ∃ᶠ y in 𝓝 x, Parallel c (field p q y) ∧ RayStrata.det p q y ≠ 0 := by
  obtain ⟨R,_,j,t,_,h⟩ := hit
  intro no
  have bad : ∀ᶠ b : unitInterval × Space in 𝓝 (t,x),
      ¬ (Parallel c (field p q b.2) ∧ RayStrata.det p q b.2 ≠ 0) :=
    (show Tendsto Prod.snd (𝓝 (t,x)) (𝓝 x) from continuousAt_snd).eventually no
  obtain ⟨_,⟨b,_,rfl⟩,wrong⟩ := ((mem_closure_iff_frequently.mp h.2.2).and_eventually bad).exists
  exact wrong ⟨⟨_,(RayChart.reg b).value⟩,RayChart.live b⟩

theorem actual (hit : Accessible c s x) (ne : c ≠ 0) (tr : Transverse p q c x) :
    Isolated p q c x := by
  refine (dichotomy (on_ray hit) ne tr).resolve_right fun sheet => ?_
  obtain ⟨_,⟨par,reg⟩,bad⟩ := ((regular_near hit).and_eventually sheet.1).exists
  exact reg (bad par)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRayReach
