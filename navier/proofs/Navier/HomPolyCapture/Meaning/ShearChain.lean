import Navier.Analysis.ShearChainTransfer
import Navier.HomPolyCapture.Meaning.StrictRatio

/-!
# Captured strict spatial budgets for the (1,1) shear sensor

The producer reduces a rational before packing it. Check the decoded
fraction against the shell expression, including every power of ten.
The extracted comparison takes no time or cutoff from the producer.
-/

namespace Navier.HomPolyCapture.Meaning.ShearChain

open Navier.Shear.Chain

set_option autoImplicit false

def probe : StrictRatio :=
  ⟨4635770464873023714229177596801687297720320000000000000000,
   5560498976250839017154920430781002275096335935856471393136651308099921, 834, 10^15⟩

def localCell : StrictRatio :=
  ⟨1763963961659829883240448000000000000000000000000000000000,
   1853499658750279672384973476927000758365445311952157131045550436033307, 952, 10^15⟩

def horizon : StrictRatio :=
  ⟨31959845240171677629682810880000000000000000000000000000000000,
   50044490786257551154394283877029020475867023422708242538229861772899289, 639, 10^12⟩

private theorem fits : probe.Fits ∧ localCell.Fits ∧ horizon.Fits := by
  unfold StrictRatio.Fits
  repeat' first | rfl | constructor

theorem accepted : probe.Accepted ∧ localCell.Accepted ∧ horizon.Accepted := by
  rw [probe.accepted_iff fits.1, localCell.accepted_iff fits.2.1, horizon.accepted_iff fits.2.2]
  decide

theorem spatial_caps : SpatialCaps := by
  constructor
  · simpa only [probe, Nat.cast_pow, Nat.cast_ofNat] using
      probe.bound fits.1 accepted.1 (by decide) (e := spatial 20 0.130126079520)
        (by norm_num [probe, spatial, shell, tailRatio])
  · simpa only [localCell, Nat.cast_pow, Nat.cast_ofNat] using
      localCell.bound fits.2.1 accepted.2.1 (by decide) (e := spatial 20 0.14)
        (by norm_num [localCell, spatial, shell, tailRatio])
  · simpa only [horizon, Nat.cast_pow, Nat.cast_ofNat] using
      horizon.bound fits.2.2 accepted.2.2 (by decide) (e := spatial 20 4)
        (by norm_num [horizon, spatial, shell, tailRatio])

def shortCut : StrictRatio :=
  ⟨4765796170061040534293649952694035546112000000000000,
   478326492022608863183827288059502425959645368169968823091921, 834, 10^15⟩

/-- The same probe budget fails at 18. This rejects the estimate only. -/
theorem rejected :
    spatial 18 0.130126079520 = (shortCut.num : ℝ) / shortCut.den ∧
    shortCut.Fits ∧ ¬ shortCut.Accepted := by
  have fit : shortCut.Fits := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨by norm_num [shortCut, spatial, shell, tailRatio], fit, ?_⟩
  rw [shortCut.accepted_iff fit]
  decide

/-- The spatial tests are discharged. The evolution and the compressed
time enclosures still have to be supplied for the physical chain. -/
theorem peak {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Ports H E} {j : ℝ → Jet H E}
    {G : ℝ → ℝ} (ev : Evolution P j G) (checks : FiniteChecks j) :
    ∃ p, PeakResult G p :=
  shear_sensor_peak (enclosures ev checks spatial_caps)

end Navier.HomPolyCapture.Meaning.ShearChain

/-- info: 'Navier.HomPolyCapture.Meaning.ShearChain.spatial_caps' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearChain.spatial_caps

/-- info: 'Navier.HomPolyCapture.Meaning.ShearChain.rejected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearChain.rejected

/-- info: 'Navier.HomPolyCapture.Meaning.ShearChain.peak' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearChain.peak
