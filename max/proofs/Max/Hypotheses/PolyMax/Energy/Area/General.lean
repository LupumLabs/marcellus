import Max.Hypotheses.PolyMax.Energy.Area.Compact
import Max.Hypotheses.PolyMax.Energy.Area.Lift

/-! # The area formula for arbitrary integrable tests

The regular fiber bound enters only in the integrability arguments.
For the signed identity its size disappears completely.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics MeasureTheory Area

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {w : Space → ℝ}

theorem ae_fiber_bound (p : Fin n → Space) (q : Fin n → ℝ) :
    ∀ᵐ a : Space, (fiber p q a).Finite ∧ (fiber p q a).ncard ≤ 22 ^ (3+n) :=
  (ae_regular p q).mono fun _ ha => regular_fiber_bound ha

/-- Absolute integrability of a signed Jacobian pullback. No condition
on the charges, positions or critical levels is required. -/
theorem integrable_pull (p : Fin n → Space) (q : Fin n → ℝ) (hw : Integrable w) :
    IntegrableOn (fun x => w (level p q x) * (fderiv ℝ (level p q) x).det)
      {x | domain p q x} :=
  Charts.integrable_pull_of_bound hw (ae_fiber_bound p q)

/-- Integrability on the target of the weighted unsigned fiber count. -/
theorem integrable_multiplicity (p : Fin n → Space) (q : Fin n → ℝ) (hw : Integrable w) :
    Integrable fun a => ((fiber p q a).ncard : ℝ) * ‖w a‖ := by
  obtain ⟨C⟩ := charts_nonempty p q
  have meas : AEMeasurable (fun a => ((fiber p q a).ncard : ℝ) * ‖w a‖) volume := by
    have hm : AEMeasurable (fun a => ∑' i, ‖C.term w i a‖) volume :=
      AEMeasurable.tsum (fun i => (C.integrable_term hw i).norm.aemeasurable)
    refine hm.congr ?_
    filter_upwards [ae_regular p q] with a ha using C.tsum_norm_term w ha (regular_fiber_bound ha).1
  refine (hw.norm.const_mul ((22 ^ (3+n) : ℕ) : ℝ)).mono meas.aestronglyMeasurable ?_
  filter_upwards [ae_fiber_bound p q] with a ha
  simp only [norm_mul, norm_norm, Real.norm_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha.2) (norm_nonneg _)

/-- The absolute Jacobian counts all branches with positive weight. -/
theorem area_unsigned (p : Fin n → Space) (q : Fin n → ℝ) (hw : Integrable w) :
    ∫ x in {x | domain p q x}, ‖w (level p q x) * (fderiv ℝ (level p q) x).det‖ =
      ∫ a, ((fiber p q a).ncard : ℝ) * ‖w a‖ :=
  unsigned_formula hw (integrable_pull p q hw) ((ae_fiber_bound p q).mono fun _ h => h.1)

/-- Signed change of variables with multiplicity, prior to using the index. -/
theorem area_signed (p : Fin n → Space) (q : Fin n → ℝ) (hw : Integrable w) :
    ∫ x in {x | domain p q x}, w (level p q x) * (fderiv ℝ (level p q) x).det =
      ∫ a, signedFiber p q a * w a :=
  signed_formula hw (integrable_pull p q hw) ((ae_fiber_bound p q).mono fun _ h => h.1)

/-- The signed Jacobian of the negative logarithmic gradient integrates
to the physical count minus the site count, times the test mass. -/
theorem area (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (far : (∑ i, q i) ≠ 0 ∨ (∑ i, q i • p i) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (hw : Integrable w) :
    ∫ x in {x | domain p q x}, w (level p q x) * (fderiv ℝ (level p q) x).det =
      (({x | Equilibrium p q x}.ncard : ℝ) - n) * ∫ a, w a :=
  area_of_integrable hp hq far reg hw (integrable_pull p q hw)

end
end Max.Hypotheses.PolyMax.Energy
