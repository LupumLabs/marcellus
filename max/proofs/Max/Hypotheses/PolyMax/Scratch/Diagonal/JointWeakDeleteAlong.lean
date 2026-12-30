import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCarry

/-! # The Jacobian sign on a regular component

The time coordinate is held fixed while taking the spatial derivative.
The determinant is a continuous nonzero scalar on the regular arc,
including both endpoints whenever present.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteAlong

open Electrostatics Set Index
open JointWeakDeleteRoute JointWeakDeletePairs

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {x : Space}
  {h : Nondegenerate p q x} {a : unitInterval × Space}

def det (p : Fin n → Space) (q Q : Fin n → ℝ) (a : unitInterval × Space) :=
  jac p (w q Q a.1) a.2

theorem continuous (h : Nondegenerate p q x) (Q : Fin n → ℝ) :
    ContinuousOn (det p q Q) (arc h Q) := by
  have form : ContinuousOn (fun a : unitInterval × Space =>
      ((1-(a.1:ℝ)) • fderiv ℝ (field p q) a.2 + (a.1:ℝ) • fderiv ℝ (field p Q) a.2).det)
      (arc h Q) := by
    intro a ha
    have ct (v : Fin n → ℝ) :
        ContinuousAt (fun z : unitInterval × Space => fderiv ℝ (field p v) z.2) a :=
      ((show ContDiffAt ℝ 1 (field p v) a.2 from
        (analyticAt_field (regular ha).1.1 v).contDiffAt).continuousAt_fderiv
        one_ne_zero).comp (f := Prod.snd) continuousAt_snd
    have t : ContinuousAt (fun z : unitInterval × Space => (z.1:ℝ)) a :=
      (continuous_subtype_val.comp continuous_fst).continuousAt
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp
      (((continuousAt_const.sub t).smul (ct q)).add (t.smul (ct Q)))).continuousWithinAt
  exact form.congr fun _ ha => congrArg ContinuousLinearMap.det
    (JointWeakDeleteScaling.derivative (regular ha).1.1 q Q _)

theorem nonzero (ha : a ∈ arc h Q) : det p q Q a ≠ 0 :=
  (LinearEquiv.ofBijective (fderiv ℝ (field p (w q Q a.1)) a.2).toLinearMap
    (regular ha).2).isUnit_det'.ne_zero

theorem same (ha : a ∈ arc h Q) :
    orientation (jac p q x) = orientation (jac p (w q Q a.1) a.2) := by
  have pre : IsPreconnected (arc h Q) :=
    isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have neg {b c : unitInterval × Space} (hb : b ∈ arc h Q) (hc : c ∈ arc h Q)
      (le : det p q Q b ≤ 0) (ge : 0 ≤ det p q Q c) : False := by
    obtain ⟨_,hz,zero⟩ := pre.intermediate_value hb hc (continuous h Q)
      (show (0:ℝ) ∈ Icc (det p q Q b) (det p q Q c) from ⟨le,ge⟩)
    exact nonzero hz zero
  have first : det p q Q (0,x) = jac p q x := by simp [det,start]
  rw [← first]
  change orientation _ = orientation (det p q Q a)
  have init := initial h Q
  rcases lt_or_gt_of_ne (nonzero init) with lo|hi <;>
    rcases lt_or_gt_of_ne (nonzero ha) with l|g
  · simp [orientation,lo,l,lo.not_gt,l.not_gt]
  · exact (neg init ha lo.le g.le).elim
  · exact (neg ha init l.le hi.le).elim
  · simp [orientation,hi,g,hi.not_gt,g.not_gt]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteAlong
