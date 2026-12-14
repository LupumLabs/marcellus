import Mhd.Hall.HallDirectionalCertificate
import Mhd.Hall.HallMidpointBranchWitness

namespace Mhd.HallMidpointBranchWitness

open HallMidpoint NativeHallGuide

/-- Even a trial at either exact root cannot certify this ambiguous step. -/
theorem no_directional_certificate (x : Density Site) (R E : ℝ)
    (hres : densityL2 (faradayResidual grid coefficient 2 start x) ≤ R)
    (cert : DirectionalCertificate grid coefficient 2 start x R E) : False := by
  obtain ⟨_, _, _, hu⟩ := cert.endpoint hres
  have he (s : Bool) : faradayResidual grid coefficient 2 start (endpoint s) = 0 := by
    rw [faradayResidual, same_start_opposite_helicity.1 s, rate, neg_smul, smul_neg, sub_self]
  exact same_start_opposite_helicity.2.2.1 ((hu _ (he true)).trans (hu _ (he false)).symm)

/-- info: 'Mhd.HallMidpointBranchWitness.no_directional_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_directional_certificate

end Mhd.HallMidpointBranchWitness
