import Max.Hypotheses.PolyMax.Energy.Area.Transfer
import Max.Hypotheses.PolyMax.Energy.Proper

/-! # Signed area from integrability of the pullback

A continuous test supported on a compact set of nonzero levels satisfies
the integrability hypothesis by properness, without a multiplicity estimate.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics Filter Set MeasureTheory Area

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {w : Space → ℝ}

/-- The signed formula from absolute integrability alone. -/
theorem area_of_integrable (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (far : (∑ i, q i) ≠ 0 ∨ (∑ i, q i • p i) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (hw : Integrable w)
    (hi : IntegrableOn (fun x => w (level p q x) * (fderiv ℝ (level p q) x).det)
      {x | domain p q x}) :
    ∫ x in {x | domain p q x}, w (level p q x) * (fderiv ℝ (level p q) x).det =
      (({x | Equilibrium p q x}.ncard : ℝ) - n) * ∫ a, w a := by
  have good := (volume.ae_ne (0 : Space)).and (ae_regular p q)
  have fin := good.mono fun _ ha => (balance hp hq far reg ha.1 ha.2).2.1
  refine (signed_formula hw hi fin).trans ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [good] with a ha
  have h := (balance hp hq far reg ha.1 ha.2).2.2
  rw [h, add_sub_cancel_left]

theorem integrable_pull_compact (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (far : (∑ i, q i) ≠ 0 ∨ (∑ i, q i • p i) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (hw : Continuous w) (hc : HasCompactSupport w) (away : (0 : Space) ∉ tsupport w) :
    IntegrableOn (fun x => w (level p q x) * (fderiv ℝ (level p q) x).det)
      {x | domain p q x} := by
  have compact := level_compact hp hq far reg hc.isCompact away
  have cont : ContinuousOn (pull p q w) ({x | domain p q x} ∩ level p q ⁻¹' tsupport w) := by
    intro x hx
    have hm : domain p q x := hx.1
    exact ((hw.continuousAt.comp (smooth_level hm).continuousAt).mul
      (continuousAt_density hm)).continuousWithinAt
  refine (cont.integrableOn_compact compact).of_forall_sdiff_eq_zero
    (domain_open p q).measurableSet fun x hx => ?_
  have zero : w (level p q x) = 0 :=
    Classical.byContradiction fun h => hx.2 ⟨hx.1, subset_tsupport w h⟩
  rw [pull, zero, zero_mul]

/-- Compact target support away from zero. This proof uses properness
of the level map over the support and does not require a uniform bound
on the sizes of regular fibers. -/
theorem area_compact (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (far : (∑ i, q i) ≠ 0 ∨ (∑ i, q i • p i) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x)
    (hw : Continuous w) (hc : HasCompactSupport w) (away : (0 : Space) ∉ tsupport w) :
    ∫ x in {x | domain p q x}, w (level p q x) * (fderiv ℝ (level p q) x).det =
      (({x | Equilibrium p q x}.ncard : ℝ) - n) * ∫ a, w a :=
  area_of_integrable hp hq far reg (hw.integrable_of_hasCompactSupport hc)
    (integrable_pull_compact hp hq far reg hw hc away)

end
end Max.Hypotheses.PolyMax.Energy
