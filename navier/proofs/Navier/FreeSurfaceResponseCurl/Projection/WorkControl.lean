import Navier.FreeSurfaceResponseCurl.Projection.Work
import Navier.FreeSurfaceResponseCurl.Transport.ControlsFields

/-! The shared source of the opposite-sign example has zero kinetic work. -/

namespace Navier.FreeSurfaceResponseCurl.Projection

open Navier.FreeSurfaceResponse Navier.Semantics Transport
open FreeSurfaceHorizontalRealization Stretching
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private theorem lastCases_zero {α : Type*} (vertical : α) (horizontal : Fin 2 → α) :
    Fin.lastCases vertical horizontal (0 : Fin 3) = horizontal 0 := rfl

private theorem lastCases_one {α : Type*} (vertical : α) (horizontal : Fin 2 → α) :
    Fin.lastCases vertical horizontal (1 : Fin 3) = horizontal 1 := rfl

private theorem lastCases_two {α : Type*} (vertical : α) (horizontal : Fin 2 → α) :
    Fin.lastCases vertical horizontal (2 : Fin 3) = vertical := rfl

/-- Both transverse waves vanish in the vertical component. Each horizontal
component misses one of them, so no kinetic flux term can contain the triad. -/
theorem sign_control_kinetic_flux_zero (p : Parameters) (a b z : ℝ) :
    kineticAreaFlux p (Transport.Controls.velocity p a b) z = 0 := by
  let r := depthCoordinate p z
  let w := Transport.Controls.poloidalModes a b
  let t := Transport.Controls.transverseModes
  let v (m i : Fin 3) := modalVelocity p (responseBand.frequency m) (evaluateDepth w m r)
    (evaluateDepth (differentiateDepth w) m r) (evaluateDepth t m r) i
  have vertical (i : Fin 3) (ph : Fin 2) : v (if i = 1 then 1 else 0) 2 ph = 0 := by
    fin_cases i <;> simp [v, w, Stretching.modalVelocity, lastCases_two, Transport.Controls.poloidalModes, evaluateDepth]
  have absent (i : Fin 3) (ph : Fin 2) : v (if i = 1 then 1 else 0) i ph = 0 := by
    fin_cases i
    all_goals try exact vertical 2 ph
    all_goals fin_cases ph <;>
      norm_num [v, w, modalVelocity_entry, scaledVelocityEntry, quarterTurn,
        lastCases_zero, lastCases_one,
        Transport.Controls.poloidalModes, evaluateDepth, differentiateDepth,
        Navier.FreeSurfaceResponse.wave, catalogue_words, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have zero : fluxFold (fun m ph => v m 2 ph) (fun m i ph => v m i ph) = 0 := by
    unfold fluxFold
    exact Finset.sum_eq_zero fun i _ =>
      triadFold_eq_zero_of_missing (if i = 1 then 1 else 0) _ _ _ (vertical i) (absent i) (absent i)
  change normalizedMean p (fun x => physicalVelocity p w t z x 2 *
    ((∑ i, physicalVelocity p w t z x i ^ 2) / 2)) = _
  simp_rw [physicalVelocity_eq_height]
  change normalizedMean p (fun x => physicalHeight p (fun m => v m 2) x *
    ((∑ i, physicalHeight p (fun m => v m i) x ^ 2) / 2)) = _
  rw [normalizedMean_modal_flux, zero, zero_div, mul_zero]

/-- Every retained representation of the shared starting field has zero
instantaneous projected kinetic work. -/
theorem sign_control_projected_kinetic_work_zero (p : Parameters) (h k₀ : ℚ)
    (hh : (h : ℝ) = p.physical.1.depth) (hk : (k₀ : ℝ) = p.fundamental)
    (order : Order) (source rate : Rate)
    (same : activeVelocity p order (fun s m ph i => (source s m ph i : ℝ)) = Transport.Controls.velocity p 1 2)
    (fit : Fits h k₀ order (activeProfile order source .poloidal) (activeProfile order source .transverse) rate) :
    kineticPair p (Transport.Controls.velocity p 1 2) (projectedAcceleration p order rate) = 0 := by
  have work := kinetic_projection_preserves_work p h k₀ hh hk order source rate fit
  dsimp only at work
  rw [same] at work
  rw [work]
  have raw := physical_convective_work_flux p (Transport.Controls.poloidalModes 1 2) Transport.Controls.transverseModes
  change kineticPair p (Transport.Controls.velocity p 1 2) (convectiveAcceleration (Transport.Controls.velocity p 1 2)) = _ at raw
  rw [raw]
  change -(kineticAreaFlux p (Transport.Controls.velocity p 1 2) 0 -
    kineticAreaFlux p (Transport.Controls.velocity p 1 2) (-p.physical.1.depth)) / p.physical.1.depth = _
  simp only [sign_control_kinetic_flux_zero, sub_self, neg_zero, zero_div]

end
end Navier.FreeSurfaceResponseCurl.Projection
