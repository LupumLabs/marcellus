import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRingRow
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRestriction

/-! # Restricted payment uniform in the small mass

Use the constant multiplier (2εr)⁻¹ and the degree-one polynomial
from the exact one-source representation. This buys the full third
coordinate, with cost below 2^−20 for every 0 < ε ≤ 1/4. The
ambient test of HeightAdaptiveRingFailure fails on precisely this
coordinate for small enough ε at any fixed Taylor cutoff.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRingPayment

open Electrostatics MvPolynomial BranchJetRing BranchJetRingChart
open HeightAdaptiveRingSurface HeightAdaptiveRingRow HeightAdaptiveRestriction
open HeightAdaptiveIdeal HeightAdaptiveMap HeightAdaptiveOmit HeightAdaptiveProjected
open BranchFormMass (size)

set_option autoImplicit false
noncomputable section

variable {ε : ℝ}

def combine (lo : 0 < ε) : Term site (charge ε) 0 r where
  direction := e
  degree := 2
  norm := 2*ε*t
  multiplier := C (2*ε*r)⁻¹
  valid := measured lo.le

def locus (ε : ℝ) := {y | ‖y‖ ≤ BranchJetAxis.width ∧ Surface ε y}

theorem model (C : BranchJetAxis.Chart ε) (lo : 0 < ε) :
    Matches p (q ε) e (locus ε) (combine lo) :=
  fun _ h => compressed C h.1 h.2

theorem identity (lo : 0 < ε) : (combine lo).poly standard = X 2 := by
  have pos := rp
  change C (2*ε*r)⁻¹ * truncation site (charge ε) 0 e r standard 2 = X 2
  rw [merged,← mul_assoc,← map_mul,inv_mul_cancel₀ (by positivity),map_one,one_mul]

theorem paid (lo : 0 < ε) : (combine lo).fee ≤ 1/2^20 := by
  have pos := rp
  have s : size (C (2*ε*r)⁻¹ : BranchFormShear.Form) = |(2*ε*r)⁻¹| :=
    BranchFormMass.single 0 _
  change size (C (2*ε*r)⁻¹ : BranchFormShear.Form) * (2*price site 0 r (2*ε*t) 2) ≤ _
  rw [s,abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity)]
  have root : Real.sqrt 8 ≤ 3 := (Real.sqrt_le_iff.mpr (by norm_num))
  norm_num [price,speed,tr,gap_one,r,t]
  linarith only [mul_le_mul_of_nonneg_right root lo.le,lo]

theorem bill_le (lo : 0 < ε) :
    bill standard (fun _ : Fin 1 => combine lo) (X 2) ≤ 1/2^20 := by
  rw [bill,Fin.sum_univ_one,identity,sub_self,Fin.sum_univ_one]
  simpa only [show size (0 : BranchFormShear.Form) = 0 by simp [size],zero_add]
    using paid lo

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveRingPayment
