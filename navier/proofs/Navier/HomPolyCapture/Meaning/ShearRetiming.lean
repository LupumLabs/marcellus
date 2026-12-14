import Navier.Analysis.ShearLocalRise
import Navier.Analysis.ShearRetimingTarget
import Navier.HomPolyCapture.Meaning.StrictRatio

/-! #. Resolve the slope at the stationary linear anchor -/

namespace Navier.HomPolyCapture.Meaning.ShearRetiming

open Navier.Shear.Nonlinear Set

set_option autoImplicit false

def lower : StrictRatio := ⟨74845239, 10^8, 17657942482, 23592606130⟩
def upper : StrictRatio := ⟨17657942867, 23592606129, 74845241, 10^8⟩

private theorem fits : lower.Fits ∧ upper.Fits := by
  unfold StrictRatio.Fits
  repeat' first | rfl | constructor

theorem margins : lower.Accepted ∧ upper.Accepted := by
  rw [lower.accepted_iff fits.1, upper.accepted_iff fits.2]
  decide

variable {T ε : ℝ}

theorem slope (p : LinearPeak T) :
    -deriv quartic T ∈ Icc (0.74845239 : ℝ) 0.74845241 := by
  have gp : 0 < G T := by linarith only [p.height.1]
  have gd : DifferentiableAt ℝ G T := by unfold G Navier.Shear.gainSq; fun_prop
  have eq : deriv quartic T = deriv numerator T / G T := by
    change deriv (numerator / G) T = _
    rw [deriv_div (numerator_hasDerivAt T).differentiableAt gd gp.ne', p.stationary]
    field_simp
    ring
  have lo := lower.bound fits.1 margins.1 (by decide) rfl
  have hi := upper.bound fits.2 margins.2 (by decide) rfl
  rw [eq, ← neg_div]
  rw [show (lower.num : ℝ) / lower.den = 0.74845239 by norm_num [lower]] at lo
  rw [show (upper.units : ℝ) / upper.scale = 0.74845241 by norm_num [upper]] at hi
  refine ⟨lo.le.trans ?_, le_trans ?_ hi.le⟩
  · norm_num [lower]
    rw [le_div_iff₀ gp]
    linarith only [p.numerator_slope.1, p.height.2]
  · norm_num [upper]
    rw [div_le_iff₀ gp]
    linarith only [p.numerator_slope.2, p.height.1]

/-- The only remaining inputs concern the selected envelope. -/
theorem earlier {F : ℝ → ℝ} (p : LinearPeak T) (hε : ε ∈ Ioc (0 : ℝ) 0.01)
    (data : Retiming.Target F T (ε^2) 500) :
    ∃ t, Retiming.Peak F 0.62329 0.67330 T (ε^2)
      (0.74845239 - 500 * ε^2) (0.74845241 + 500 * ε^2) 8 10 t :=
  (p.retiming_target hε (slope p) data).peak

end Navier.HomPolyCapture.Meaning.ShearRetiming

/-- info: 'Navier.HomPolyCapture.Meaning.ShearRetiming.margins' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearRetiming.margins

/-- info: 'Navier.HomPolyCapture.Meaning.ShearRetiming.slope' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearRetiming.slope

/-- info: 'Navier.HomPolyCapture.Meaning.ShearRetiming.earlier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearRetiming.earlier
