import Navier.Semantics.DissolutionKinetics
import Navier.Semantics.SourceResponse

/-! Diffusion-limited Volterra comparison bound to the single-grain integral model. -/

namespace Navier.Semantics.VolterraDiffusion

open Set DissolutionKinetics VolterraComparison CoupledAmount HybridModel FieldSampling
open scoped NNReal

noncomputable section

def state {cells : ℕ} (m : Model cells Unit) (initial : Field cells)
    (stock : ℝ) (rate : ℝ → ℝ) (t : ℝ) : State cells Unit
  | .inl j => (evolve m.transport t initial + m.sourceField () rate t) j
  | .inr _ => stock - ∫ u in 0..t, rate u

theorem state_sample {cells : ℕ} (m : Model cells Unit) (initial : Field cells)
    (stock T : ℝ) (rate : ℝ → ℝ) (continuous : ContinuousOn rate (Icc 0 T))
    {t : ℝ} (time : t ∈ Icc 0 T) :
    m.sample (state m initial stock rate t) () =
      (m.responseHistory () initial stock T rate continuous).sample t := by
  rw [m.responseHistory_sample () initial stock T rate continuous time]
  rfl

/-- Both the constitutive law and its domain are evidence about this history. -/
structure Admissible {T : ℝ} (p : Law) (r : StockRange) (h : History T) : Prop where
  stock : ∀ t ∈ Icc 0 T, r.Contains (h.stock t)
  concentration : ∀ t ∈ Icc 0 T, 0 ≤ h.sample t
  equation : ∀ t ∈ Icc 0 T, h.rate t = p.rate (h.stock t) (h.sample t)

/-- Transfer an assumed model-rate equation on the integral state to history admissibility. -/
def admissible {cells : ℕ} (m : Model cells Unit) (p : Law) (r : StockRange)
    (initial : Field cells) (stock T : ℝ) (rate : ℝ → ℝ)
    (continuous : ContinuousOn rate (Icc 0 T))
    (field_nonnegative : ∀ j, 0 ≤ initial j)
    (saturation : m.saturation = p.saturation)
    (conductance : ∀ s, m.conductance () s = p.coefficient * s ^ (1 / 3 : ℝ))
    (stocks : ∀ t ∈ Icc 0 T, r.Contains (state m initial stock rate t (.inr ())))
    (equation : ∀ t ∈ Icc 0 T, rate t = m.rate (state m initial stock rate t) ()) :
    Admissible p r (m.responseHistory () initial stock T rate continuous) := by
  have kinetics : ∀ t ∈ Icc 0 T, rate t = p.rate
      ((m.responseHistory () initial stock T rate continuous).stock t)
      ((m.responseHistory () initial stock T rate continuous).sample t) := by
    intro t ht
    rw [equation t ht, p.coupled_rate m () saturation conductance,
      state_sample m initial stock T rate continuous ht]
    rfl
  refine ⟨stocks, ?_, kinetics⟩
  intro t ht
  apply m.responseHistory_nonnegative () initial stock T rate continuous field_nonnegative ?_ ht
  intro u hu
  rw [kinetics u hu]
  exact p.rate_nonnegative (r.floor.property.trans_le (stocks u hu).1).le

theorem rate_stability {T : ℝ} (duration : 0 ≤ T) (p : Law) (r : StockRange)
    (a b : History T) (ha : Admissible p r a) (hb : Admissible p r b)
    (kernelMass kernelError backgroundError stockError : ℝ≥0)
    (initial : |a.initialStock - b.initialStock| ≤ stockError)
    (background : ∀ t ∈ Icc 0 T, |a.background t - b.background t| ≤ backgroundError)
    (mass : ∀ t ∈ Icc 0 T, (∫ u in 0..t, |a.kernel (t - u)|) ≤ kernelMass)
    (kernel_error : ∀ t ∈ Icc 0 T,
      (∫ u in 0..t, |a.kernel (t - u) - b.kernel (t - u)|) ≤ kernelError)
    (gain : (p.stockLip r : ℝ) * T + p.sampleLip r * kernelMass < 1) :
    ∀ t ∈ Icc 0 T, |a.rate t - b.rate t| ≤
      (p.stockLip r * stockError + p.sampleLip r * (backgroundError + kernelError * p.rateCap r)) /
        (1 - ((p.stockLip r : ℝ) * T + p.sampleLip r * kernelMass)) := by
  apply VolterraComparison.rate_stability duration a b
    (p.stockLip r) (p.sampleLip r) kernelMass kernelError (p.rateCap r) backgroundError stockError
    initial background mass kernel_error
  · intro t ht
    rw [hb.equation t ht]
    exact p.rate_bound r (hb.stock t ht) (hb.concentration t ht)
  · intro t ht
    rw [ha.equation t ht, hb.equation t ht]
    exact p.rate_lipschitz r (ha.stock t ht) (hb.stock t ht) (hb.concentration t ht)
  · exact gain

end
end Navier.Semantics.VolterraDiffusion

/-- info: 'Navier.Semantics.VolterraDiffusion.state_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.state_sample

/-- info: 'Navier.Semantics.VolterraDiffusion.admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.admissible

/-- info: 'Navier.Semantics.VolterraDiffusion.rate_stability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.rate_stability
