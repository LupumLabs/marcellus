import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionLift

/-! # Local analytic continuation of the same graph

Every graph point, including a point on an annular boundary, has a
full analytic germ of the physical equations. The germ agrees with
the global graph at all nearby axial parameters in its domain. Thus
restricting to the closed annulus introduces no false endpoint events.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionAnalytic

open Electrostatics RayAngle RayPruneSectionGraph RayPruneSectionLift
open Set Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} (f : Frame p q)
  {u : ℝ}

theorem continuous : ContinuousOn (values f) (domain f) := by
  have lip : LipschitzOnWith 2 (location f) (domain f) :=
    LipschitzOnWith.of_dist_le_mul fun _ ht _ hs => by simpa using lipschitz f ht hs
  intro v hv
  have loc := lip.continuousOn v hv
  have cf := (analyticAt_field (off f (point f hv).1.1) q).continuousAt
  have cg := (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).continuous.continuousAt
    (x := field p q (location f v))
  have high : ContinuousWithinAt (height f) (domain f) v :=
    cg.comp_continuousWithinAt (f := field p q ∘ location f) (cf.comp_continuousWithinAt loc)
  exact high.prodMk_nhds loc

structure Germ (u : ℝ) (g : ℝ → Pair) : Prop where
  smooth : AnalyticAt ℝ g u
  through : g u = values f u
  same : g =ᶠ[𝓝[domain f] u] values f
  physical : (system f ∘ g) =ᶠ[𝓝 u] axis

theorem local_graph (hu : u ∈ domain f) : ∃ g : ℝ → Pair, Germ f u g := by
  obtain ⟨E,src,tgt,sys,an⟩ := around f hu
  have al : AnalyticAt ℝ axis u := analyticAt_id.prod analyticAt_const
  have hitE : E (values f u) = axis u := (sys _).trans (hit f hu)
  refine ⟨E.symm ∘ axis,an.comp al,?_,?_,?_⟩
  · exact (congrArg E.symm hitE.symm).trans (E.left_inv src)
  · filter_upwards [continuous f u hu (E.open_source.mem_nhds src),self_mem_nhdsWithin]
      with v hv mem
    have eq : E (values f v) = axis v := (sys _).trans (hit f mem)
    exact (congrArg E.symm eq.symm).trans (E.left_inv hv)
  filter_upwards [al.continuousAt (E.open_target.mem_nhds tgt)] with v hv
  exact (sys _).symm.trans (E.right_inv hv)

theorem field_graph (hu : u ∈ domain f) :
    ∃ g : ℝ → Pair, AnalyticAt ℝ g u ∧ g =ᶠ[𝓝[domain f] u] values f ∧
      ∀ᶠ v in 𝓝 u, axial f (g v).2 = v ∧ field p q (g v).2 = (g v).1 • dir f.a := by
  obtain ⟨g,G⟩ := local_graph f hu
  refine ⟨g,G.smooth,G.same,?_⟩
  filter_upwards [G.physical] with v hv
  exact ⟨congrArg Prod.fst hv,sub_eq_zero.mp (congrArg Prod.snd hv)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionAnalytic
