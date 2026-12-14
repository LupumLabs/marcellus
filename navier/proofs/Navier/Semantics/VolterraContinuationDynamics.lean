import Navier.Semantics.VolterraContinuation
import Navier.Semantics.VolterraDynamics

/-! A history-preserving continuation supplies the actual finite-grid ODE across the join. -/

namespace Navier.Semantics.VolterraDiffusion.Continuation

open Set MeasureTheory DissolutionKinetics VolterraComparison CoupledAmount HybridModel FieldSampling
open scoped NNReal

noncomputable section

variable {cells : ℕ} {T S : ℝ≥0} {p : Law} {r : StockRange} {h : History T}
variable (c : Continuation p r h S)

theorem state_before (m : Model cells Unit) (initial : Field cells) {t : ℝ}
    (time : t ∈ Icc 0 (T : ℝ)) :
    state m initial h.initialStock c.history.rate t = state m initial h.initialStock h.rate t := by
  have source : m.sourceField () c.history.rate t = m.sourceField () h.rate t := by
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only
    change c.rate u • _ = h.rate u • _
    rw [c.rate_before (uIcc_subset_Icc ⟨le_rfl, T.coe_nonneg⟩ time hu).2]
  funext i
  cases i with
  | inl j => simp only [state, source]
  | inr i => exact c.history_stock_before time

theorem state_derivative (m : Model cells Unit) (initial : Field cells)
    (background : ∀ t, h.background t = m.inverseVolume *
      FieldSampling.sample (fun j => m.weight j ()) (evolve m.transport t initial))
    (kernel : h.kernel = m.responseKernel () ()) (saturation : m.saturation = p.saturation)
    (conductance : ∀ s, m.conductance () s = p.coefficient * s ^ (1 / 3 : ℝ))
    {t : ℝ} (time : t ∈ Icc 0 (T + S : ℝ)) :
    HasDerivWithinAt (state m initial h.initialStock c.history.rate)
      (m.rhs (state m initial h.initialStock c.history.rate t)) (Icc 0 (T + S : ℝ)) t :=
  admitted_state_derivative m p r c.history c.history_admissible initial background kernel
    saturation conductance time

end
end Navier.Semantics.VolterraDiffusion.Continuation

/-- info: 'Navier.Semantics.VolterraDiffusion.Continuation.state_before' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Continuation.state_before

/-- info: 'Navier.Semantics.VolterraDiffusion.Continuation.state_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Continuation.state_derivative
