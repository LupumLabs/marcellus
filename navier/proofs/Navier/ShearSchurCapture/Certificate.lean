import Navier.ShearSchurCapture.Replay
import Navier.Analysis.ShearAssembly

/-!
# From the finite signed replay to the storage weight

The executable premise concerns only integer matrices and rational data.
Fourier identifications and heat comparison remain separate hypotheses.
-/

namespace Navier.ShearSchurCapture

open Navier.Shear Navier.Shear.Nonlinear Navier.Shear.Joint
open Navier.Shear.Joint.Assembly (Data shifts core shear field scale)
open Navier.HomPolyCapture.Meaning.ShearStorage
open Set MeasureTheory

set_option autoImplicit false
noncomputable section

theorem checked (D : Data) (h : checkEndpoint D = true) :
    Certificate shifts core (field D) shear (Assembly.price D) (-(D.slope / (scale:ℝ))) := by
  unfold checkEndpoint at h
  obtain ⟨hn, hc, ht, blocks⟩ := of_decide_eq_true h
  exact Assembly.certificate D hn hc ht fun a ha => block_sound D a (blocks a ha)

private theorem at_knot (i k : ℕ) (h : checkEndpoint (endpoint i k) = true) :
    Certificate shifts core (field (endpoint i k)) shear (price k)
      (64*(price i - price (i+1)) + 0.17*price k + 0.06) := by
  have w : Assembly.price (endpoint i k) = price k := by
    simp only [Assembly.price, endpoint, scale, price]
    push_cast
    ring
  have slope : -((endpoint i k).slope / (scale:ℝ)) =
      64*(price i - price (i+1)) + 0.17*price k + 0.06 := by
    simp only [endpoint, scale, price]
    push_cast
    ring
  rw [← slope, ← w]
  exact checked _ h

/-- Both endpoints use the derivative of cell i, including at shared knots. -/
theorem endpoints (ok : replay 64 = true) (i : ℕ) (hi : i < 64) :
    Certificate shifts core (field (endpoint i i)) shear (price i)
      (64*(price i - price (i+1)) + 0.17*price i + 0.06) ∧
    Certificate shifts core (field (endpoint i (i+1))) shear (price (i+1))
      (64*(price i - price (i+1)) + 0.17*price (i+1) + 0.06) := by
  have h := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true] at h
  exact ⟨at_knot _ _ h.1, at_knot _ _ h.2⟩

/-- Physical readings on one common field and their adjoint comparison.
No finite matrix or exterior inequality is required from the caller. -/
def Readings (i : ℕ) (τ L B E : ℝ) : Prop :=
  ∃ (f : Wave → Coeff) (b c z : ℝ),
    Domain f ∧ energy f = E ∧ -dissipation f - stress shifts shear f = L ∧
    |b| ≤ 6*E ∧ |c| ≤ 10*E ∧ |z| ≤ 2*E ∧ B ≤ profile b c z τ + 0.052*E ∧
    profile b c z (i/64) ≤ stress shifts (field (endpoint i i)) f + 0.000001*E ∧
    profile b c z (i/64 + 1/64) ≤ stress shifts (field (endpoint i (i+1))) f + 0.000001*E

theorem Readings.onCell {i : ℕ} {τ L B E : ℝ} (h : Readings i τ L B E)
    (ok : replay 64 = true) (hi : i < 64) (hs : 64*τ-i ∈ Ioo (0:ℝ) 1) :
    OnCell τ (mix (64*τ-i) (price i) (price (i+1))) (64*(price i-price (i+1))) L B E := by
  obtain ⟨f,b,c,z,dom,energyEq,rate,hb,hc,hz,adj,lo,up⟩ := h
  exact ⟨shifts, core, shear, _, _, f, i/64, 64*τ-i, price i, price (i+1), b,c,z,
    dom, energyEq, rate, by positivity, ⟨hs.1.le, hs.2.le⟩, by ring, rfl, rfl,
    hb,hc,hz,adj,lo,up,endpoints ok i hi⟩

theorem storage {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : EnergyForms V H} {S : Set (ℝ → H)} {C : H → ℂ} {ε t : ℝ}
    {q : ResidualTrial S C ε t} {a : ObservableTest P q}
    (ok : replay 64 = true) (ht : t ∈ Icc (0:ℝ) 1) (radial : q.a ≤ q.μ)
    (readings : ∀ᵐ s ∂volume.restrict (Icc 0 t), ∀ i : ℕ, i < 64 →
      64*(t-s)-i ∈ Ioo (0:ℝ) 1 → ∀ x : V,
      Readings i (t-s) (P.L x x) (a.B s (P.lift x) (P.lift x)) (‖P.lift x‖^2)) :
    ∃ p, LateStorage a p := by
  apply certified_weight ht radial
  filter_upwards [readings] with s hs
  exact fun i hi h x => (hs i hi h x).onCell ok hi h

end
end Navier.ShearSchurCapture

/-- info: 'Navier.ShearSchurCapture.endpoints' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ShearSchurCapture.endpoints

/-- info: 'Navier.ShearSchurCapture.storage' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ShearSchurCapture.storage
