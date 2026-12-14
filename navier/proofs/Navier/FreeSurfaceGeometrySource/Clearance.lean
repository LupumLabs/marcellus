import Navier.FreeSurfaceGeometrySource.RealAffine
import Mathlib.Topology.Order.IntermediateValue

/-! Conditional first contact and escape for real affine rays through the
exact original-word graph. A finite bracket and an infinite escape have
separate premises. The contact origin in the escape law is exact. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Clearance

open free_surface.geometry Arithmetic RealAffine Set

noncomputable section

def clearance (graph : Graph) (ox oy oz dx dy dz t : ℝ) : ℝ :=
  oz+dz*t-Meaning.height graph (ox+dx*t) (oy+dy*t)

theorem clearance_deriv (graph : Graph) (ox oy oz dx dy dz t : ℝ) :
    HasDerivAt (clearance graph ox oy oz dx dy dz)
      (dz-(Meaning.slope graph 0 (ox+dx*t) (oy+dy*t)*dx+
        Meaning.slope graph 1 (ox+dx*t) (oy+dy*t)*dy)) t := by
  convert (((hasDerivAt_id t).const_mul dz).const_add oz).sub (height_deriv graph ox oy dx dy t) using 1 <;>
    first | rfl | ring

theorem clearance_continuous (graph : Graph) (ox oy oz dx dy dz : ℝ) :
    Continuous (clearance graph ox oy oz dx dy dz) :=
  continuous_iff_continuousAt.mpr (fun t => (clearance_deriv graph ox oy oz dx dy dz t).continuousAt)

theorem clearance_step_le {graph : Graph} (sound : AdmissionGraph.Sound graph)
    (ox oy oz dx dy dz : ℝ) {s t : ℝ} (ordered : s ≤ t) :
    clearance graph ox oy oz dx dy dz t-clearance graph ox oy oz dx dy dz s ≤
      (dz+((graph.slope.val : ℝ)/scale)*horizontalNorm dx dy)*(t-s) := by
  have variation := height_variation_along sound ox oy dx dy s t
  rw [abs_of_nonneg (sub_nonneg.mpr ordered)] at variation
  have lower := (abs_le.mp variation).1
  unfold clearance
  nlinarith only [lower]

theorem transverse_decrease {graph : Graph} (sound : AdmissionGraph.Sound graph)
    (ox oy oz dx dy dz beta : ℝ)
    (transverse : dz+((graph.slope.val : ℝ)/scale)*horizontalNorm dx dy ≤ -beta)
    {s t : ℝ} (ordered : s ≤ t) :
    clearance graph ox oy oz dx dy dz t-clearance graph ox oy oz dx dy dz s ≤ -beta*(t-s) :=
  (clearance_step_le sound ox oy oz dx dy dz ordered).trans
    (mul_le_mul_of_nonneg_right transverse (sub_nonneg.mpr ordered))

theorem transverse_strictAnti {graph : Graph} (sound : AdmissionGraph.Sound graph)
    (ox oy oz dx dy dz beta : ℝ) (positive : 0 < beta)
    (transverse : dz+((graph.slope.val : ℝ)/scale)*horizontalNorm dx dy ≤ -beta) :
    StrictAnti (clearance graph ox oy oz dx dy dz) := by
  intro s t ordered
  have gap := transverse_decrease sound ox oy oz dx dy dz beta transverse ordered.le
  have strictlyPositive := mul_pos positive (sub_pos.mpr ordered)
  nlinarith only [gap, strictlyPositive]

theorem first_of_transverse_bracket {graph : Graph} (sound : AdmissionGraph.Sound graph)
    (ox oy oz dx dy dz beta a b : ℝ) (positive : 0 < beta)
    (transverse : dz+((graph.slope.val : ℝ)/scale)*horizontalNorm dx dy ≤ -beta)
    (nonnegative : 0 ≤ a) (ordered : a ≤ b)
    (first : 0 ≤ clearance graph ox oy oz dx dy dz a)
    (last : clearance graph ox oy oz dx dy dz b ≤ 0) :
    ∃ t ∈ Icc a b, 0 ≤ t ∧ clearance graph ox oy oz dx dy dz t = 0 ∧
      (∀ u, clearance graph ox oy oz dx dy dz u = 0 → u = t) ∧
      ∀ s, s < t → beta*(t-s) ≤ clearance graph ox oy oz dx dy dz s ∧
        0 < clearance graph ox oy oz dx dy dz s := by
  obtain ⟨t, within, root⟩ := intermediate_value_Icc' ordered
    (clearance_continuous graph ox oy oz dx dy dz).continuousOn ⟨last, first⟩
  have decreasing := transverse_strictAnti sound ox oy oz dx dy dz beta positive transverse
  refine ⟨t, within, nonnegative.trans within.1, root, ?_, ?_⟩
  · intro u equal
    exact decreasing.injective (equal.trans root.symm)
  · intro s earlier
    have gap := transverse_decrease sound ox oy oz dx dy dz beta transverse earlier.le
    have bounded : beta*(t-s) ≤ clearance graph ox oy oz dx dy dz s := by
      rw [root] at gap
      linarith
    exact ⟨bounded, (mul_pos positive (sub_pos.mpr earlier)).trans_le bounded⟩

theorem escape_from_contact {graph : Graph} (sound : AdmissionGraph.Sound graph)
    (px py pz rx ry rz gamma : ℝ)
    (contact : pz = Meaning.height graph px py) (positive : 0 < gamma)
    (escape : gamma ≤ rz-((graph.slope.val : ℝ)/scale)*horizontalNorm rx ry) :
    clearance graph px py pz rx ry rz 0 = 0 ∧
      ∀ s, 0 < s → gamma*s ≤ clearance graph px py pz rx ry rz s ∧
        0 < clearance graph px py pz rx ry rz s := by
  constructor
  · simp only [clearance, mul_zero, add_zero, contact, sub_self]
  · intro s afterContact
    have variation := height_variation_along sound px py rx ry 0 s
    simp only [mul_zero, add_zero, sub_zero, abs_of_pos afterContact] at variation
    have upper := (abs_le.mp variation).2
    have cone := mul_le_mul_of_nonneg_right escape afterContact.le
    have bounded : gamma*s ≤ clearance graph px py pz rx ry rz s := by
      unfold clearance
      rw [contact]
      nlinarith only [upper, cone]
    exact ⟨bounded, (mul_pos positive afterContact).trans_le bounded⟩

#print axioms clearance_deriv
#print axioms clearance_continuous
#print axioms clearance_step_le
#print axioms transverse_decrease
#print axioms transverse_strictAnti
#print axioms first_of_transverse_bracket
#print axioms escape_from_contact

end
end Navier.FreeSurfaceGeometrySource.Clearance
