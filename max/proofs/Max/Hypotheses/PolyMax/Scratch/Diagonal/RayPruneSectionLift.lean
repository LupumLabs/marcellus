import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionGraph

/-! # A nonsingular real-analytic system for an annular graph

Augment the field equation by the axial coordinate and keep the
signed target height as a variable. The resulting four-dimensional
system has a nonsingular derivative throughout the closed region,
even at singularities of the physical field.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionLift

open Electrostatics RayAngle RayPruneSectionGraph Set Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev Pair := ℝ × Space

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} (f : Frame p q)
  {z : Pair} {u : ℝ}

def system (z : Pair) : Pair :=
  (axial f z.2,field p q z.2 - z.1 • dir f.a)

theorem smooth (hz : z.2 ∈ region f) : AnalyticAt ℝ (system f) z := by
  have ha : AnalyticAt ℝ (fun x : Pair => ⟪f.e,x.2⟫) z :=
    ((innerSL ℝ f.e).analyticAt z.2).comp analyticAt_snd
  have hb : AnalyticAt ℝ (fun x : Pair => field p q x.2) z :=
    (analyticAt_field (off f hz) q).comp analyticAt_snd
  exact ha.prod (hb.sub (analyticAt_fst.smul analyticAt_const))

theorem differential (hz : z.2 ∈ region f) (v : Pair) :
    fderiv ℝ (system f) z v =
      (⟪f.e,v.2⟫,fderiv ℝ (field p q) z.2 v.2 - v.1 • dir f.a) := by
  have ha := (innerSL ℝ f.e).hasFDerivAt.comp z hasFDerivAt_snd
  have hb := (analyticAt_field (off f hz) q).differentiableAt.hasFDerivAt.comp z
    hasFDerivAt_snd
  have der := ha.prodMk (hb.sub (hasFDerivAt_fst.smul_const (dir f.a)))
  exact congrArg (fun D : Pair →L[ℝ] Pair => D v) der.fderiv

theorem full (hz : z.2 ∈ region f) :
    Function.Bijective (fderiv ℝ (system f) z) := by
  let D := fderiv ℝ (system f) z
  have inject : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro v hv
    have hit := (differential f hz v).symm.trans hv
    have face : ⟪f.e,v.2⟫ = 0 := congrArg Prod.fst hit
    have line := sub_eq_zero.mp (show
      fderiv ℝ (field p q) z.2 v.2 - v.1 • dir f.a = 0 from congrArg Prod.snd hit)
    have small := RayPruneSectionOrder.derivative f.test f.lay f.here hz line
    rw [face,abs_zero,mul_zero] at small
    have vs := norm_le_zero_iff.mp small
    rw [vs,map_zero] at line
    exact Prod.ext ((smul_eq_zero.mp line.symm).resolve_right (live f.a)) vs
  exact ⟨inject,(LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp inject⟩

def values (u : ℝ) : Pair := (height f u,location f u)

def axis (u : ℝ) : Pair := (u,0)

theorem hit (hu : u ∈ domain f) : system f (values f u) = axis u := by
  simp only [system,values,axis,(point f hu).2,exact_height f hu,sub_self]

theorem around (hu : u ∈ domain f) :
    ∃ E : OpenPartialHomeomorph Pair Pair, values f u ∈ E.source ∧ axis u ∈ E.target ∧
      (∀ y, E y = system f y) ∧ AnalyticAt ℝ E.symm (axis u) := by
  have hz : (values f u).2 ∈ region f := (point f hu).1.1
  let unit := ContinuousLinearMap.isUnit_iff_bijective.mpr (full f hz)
  let D := ContinuousLinearEquiv.ofUnit unit.unit
  have ee : fderiv ℝ (system f) (values f u) = (D : Pair →L[ℝ] Pair) := unit.unit_spec.symm
  have diff := (smooth f hz).hasStrictFDerivAt
  rw [ee] at diff
  let E := diff.toOpenPartialHomeomorph (system f)
  have here : values f u ∈ E.source := diff.mem_toOpenPartialHomeomorph_source
  rw [← hit f hu]
  exact ⟨E,here,E.map_source here,fun _ => rfl,E.analyticAt_symm' here (smooth f hz) ee⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionLift
