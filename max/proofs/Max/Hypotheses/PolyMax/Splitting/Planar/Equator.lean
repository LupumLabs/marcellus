import Max.Hypotheses.PolyMax.Splitting.Planar.Circle
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! # A zero at the pole forces a zero of each component on the equator

Repeatedly taking two normal derivatives lowers the degree and preserves
vanishing at the pole. The angular equation then constructs a primitive
with equal endpoint values. Rolle's theorem supplies the desired zero.
-/

namespace Max.Hypotheses.PolyMax.PlaneTarget

open Electrostatics Filter Topology MeasureTheory
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {f H : Space → Space} {x n : Space} {k : ℕ} {E : Submodule ℝ Space}

open Energy.RootTest

private def Primitive (e : Frame) (b : Space) (H : Space → Space) : Prop :=
  ∃ g : ℝ → ℝ, g 0 = g (2 * Real.pi) ∧ ∀ t, HasDerivAt g ⟪b,H (circle e t)⟫ t

private theorem primitive_zero (e : Frame) (b : Space) : Primitive e b 0 :=
  ⟨fun _ => 0, rfl, fun t => by simpa using (hasDerivAt_const t (0 : ℝ))⟩

private theorem primitive_step (h : Layer H (k+1)) (e : Frame) (b : Space)
    (lower : Primitive e b (direction (direction H (e 2)) (e 2))) : Primitive e b H := by
  obtain ⟨g,per,d⟩ := lower
  refine ⟨fun t => -(angular e H b t + g t) / ((k:ℝ)+1)^2, ?_, fun t => ?_⟩
  · simp [per,angular,tangent,circle]
  · convert! ((angular_deriv h e b t).add (d t)).neg.div_const (((k:ℝ)+1)^2) using 1
    field_simp
    ring

private theorem primitive (h : Layer H k) (e : Frame) (b : Space)
    (zero : H (e 2) = 0) : Primitive e b H := by
  induction k using Nat.twoStepInduction generalizing H with
  | zero =>
    have hz : H = 0 := by
      rw [h.constant] at zero ⊢
      exact funext (fun _ => zero)
    rw [hz]
    exact primitive_zero _ _
  | one =>
    refine primitive_step h e b ?_
    rw [(h.lower (e 2)).constant_deriv]
    exact primitive_zero _ _
  | more k ih _ =>
    refine primitive_step h e b (ih ((h.lower (e 2)).lower (e 2)) ?_)
    rw [(h.lower (e 2)).euler,h.euler,zero,smul_zero,smul_zero]

/-- Every component vanishes somewhere on the equator of a polar zero. -/
theorem equator (h : Layer H k) (e : Frame) (zero : H (e 2) = 0) (b : Space) :
    ∃ u, u ∈ (ℝ ∙ e 2)ᗮ ∧ u ≠ 0 ∧ ⟪b,H u⟫ = 0 := by
  obtain ⟨g,per,d⟩ := primitive h e b zero
  have c : Continuous g := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  obtain ⟨t,_,eq⟩ := exists_hasDerivAt_eq_zero (by positivity : 0 < 2 * Real.pi)
    c.continuousOn per (fun t _ => d t)
  exact ⟨circle e t,circle_mem e t,circle_ne e t,eq⟩


end
end Max.Hypotheses.PolyMax.PlaneTarget
