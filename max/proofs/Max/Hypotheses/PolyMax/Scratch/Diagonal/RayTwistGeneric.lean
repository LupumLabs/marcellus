import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistTangent

/-! # Generic ordinary folds on positive bias rays

For almost every physical array of a given size with distinct active
sites, almost every direction in the entire open chart has only ordinary
critical points on its positive ray. The statement is simultaneous in
position and positive time. No zero-target or fixed-array genericity
claim is made.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistGeneric

open Electrostatics Challenge RaySurface RayAngle RayTwistFrame RayTwistSystem
open RayMomentAxis MeasureTheory
open scoped RayPanels

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

def Regular (z : Path.P n) :=
  ∀ᵐ a : Plane ∂volume, ∀ x, RayDirection.Critical z.1 z.2 (dir a) x →
    ∃ v, Ordinary z.1 z.2 x v

theorem generic (i : Fin n) :
    ∀ᵐ z : Path.P n ∂volume, Function.Injective z.1 → (∀ j, z.2 j ≠ 0) → Regular z := by
  letI := Folds.volume_haar n
  letI : ((volume : Measure (Path.P n)).prod (volume : Measure Plane)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  let U := {u : Params n × Folds.State | Frame u.1.1 u.1.2 u.2.1 u.2.2.1 u.2.2.2}
  have one := Parametric.ae_regular_joint (F := @system n) (U := U)
    ((volume : Measure (Path.P n)).prod (volume : Measure Plane))
    (fun _ h => smooth h.off _ _ _) (fun _ h _ => rank h)
  filter_upwards [Measure.ae_ae_of_ae_prod one] with z hz inj active
  obtain ⟨A⟩ := RayAtlas.exists_atlas inj active i
  filter_upwards [hz,RayPanels.generic A] with a gen tr x hx
  obtain ⟨v,u⟩ := RayNormal.exists_axis hx.1
  obtain ⟨t,tp,eq⟩ := hx.2
  have frame : Frame z a t x v := ⟨hx.1.1,tp,eq,u.1,u.2,tr x hx⟩
  exact ⟨v,RayTwistTangent.ordinary frame (gen (t,x,v) frame (zero frame)).2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistGeneric
