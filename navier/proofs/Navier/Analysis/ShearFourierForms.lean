import Navier.Analysis.ShearFourierForm
import Navier.Analysis.ShearFourierTransport
import Navier.Analysis.ShearSelection

/-! # Three-dimensional Fourier weak forms and the signed detector -/

namespace Navier.Shear.Nonlinear.Fourier

set_option autoImplicit false
noncomputable section

def forms : EnergyForms Form FullEnergy := ⟨lift, diffusion, transport, transport_skew⟩

/-- Extend the real-field sensor to the ambient complex sequence space by
taking its real-field part first. Both signed frequencies carry energy. -/
def sensor (x : FullEnergy) : ℂ :=
  (x (0,1,1) 0 + star (x (0,-1,-1) 0)) / (Real.sqrt 2 : ℂ)

theorem linear_bound (x : Form) : forms.L x x ≤ 5 * ‖forms.lift x‖ ^ 2 := by
  change diffusion x x ≤ 5 * ‖lift x‖ ^ 2
  rw [diffusion_self, lift_sq]
  exact production_le x.val (form_energy x) (form_diss x) (form_mean x)

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.linear_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.linear_bound
