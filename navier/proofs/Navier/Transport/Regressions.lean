import Navier.Endpoint.Exposure
import Navier.Spatial.Transport

namespace Navier.Transport.Regressions

open scoped NNReal
open Aeneas.Std Navier.SourceProofs

noncomputable section

private def domain : Spatial.Domain := ⟨3, by norm_num⟩
private def grid : Spatial.Grid domain := ⟨4, by decide⟩

theorem nominal_non_dyadic :
    ((grid.nominalExposure 0 1 1).right : ℝ) = 4 / 3 := by
  norm_num [Spatial.Grid.nominalExposure, Spatial.Grid.spacing, grid, domain]

theorem negative_velocity_orientation :
    ((grid.nominalExposure 0 (-1) 1).right : ℝ) = 0 ∧
      ((grid.nominalExposure 0 (-1) 1).left : ℝ) = 4 / 3 := by
  norm_num [Spatial.Grid.nominalExposure, Spatial.Grid.spacing, grid, domain]

theorem nominal_joint_moments :
    grid.drift (grid.nominalExposure 2 (-3) 5) = -15 ∧
      (grid.variance (grid.nominalExposure 2 (-3) 5) : ℝ) = 125 / 4 := by
  rw [grid.nominal_drift, grid.nominal_variance]
  norm_num [Spatial.Grid.spacing, grid, domain]

theorem zero_age (diffusion : ℝ≥0) (velocity : ℝ) :
    (grid.nominalExposure diffusion velocity 0).flow grid.cells = 1 := by
  have zero : grid.nominalExposure diffusion velocity 0 = Exposure.mk 0 0 := by
    unfold Spatial.Grid.nominalExposure
    congr 1 <;> apply NNReal.coe_injective <;> simp
  rw [zero, Exposure.flow_zero]

theorem compensated_rate_clock (cells : Nat) (q : State cells) :
    (Exposure.ofRates 1 2 3).flow cells q = (Exposure.ofRates 3 6 1).flow cells q := by
  have same : Exposure.ofRates 1 2 3 = Exposure.ofRates 3 6 1 := by
    norm_num [Exposure.ofRates]
  rw [same]

theorem three_exposure_prefixes (first second third : Exposure) (cells : Nat) (q : State cells) :
    ((first.add second).add third).flow cells q =
      third.flow cells (second.flow cells (first.flow cells q)) := by
  rw [Exposure.flow_add, Exposure.flow_add]
  rfl

theorem signed_amount_contraction (exposure : Exposure) :
    ∑ i, |exposure.flow 3 ![2, -4, 6] i| ≤ 12 := by
  convert exposure.flow_contracts 3 ![2, -4, 6] using 1
  norm_num [Fin.sum_univ_succ]

private def zeroWord : Endpoint.NonnegativeWord := ⟨0#u64, Word.signed_zeros_admitted.1⟩
private def unitWord : Endpoint.NonnegativeWord :=
  ⟨4607182418800017408#u64, by norm_num [Word.Admitted, Word.exponent, Word.fraction]⟩
private def doubleWord : Endpoint.NonnegativeWord :=
  ⟨4611686018427387904#u64, by norm_num [Word.Admitted, Word.exponent, Word.fraction]⟩

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 4096 in
private theorem decoded_rates :
    Endpoint.decode unitWord.val = 1 ∧ Endpoint.decode doubleWord.val = 2 ∧
      Endpoint.decode zeroWord.val = 0 := by
  norm_num [Endpoint.decode, unitWord, doubleWord, zeroWord,
    Word.magnitude, Word.exponent, Word.fraction]

private def unitRing : Endpoint.Ring := ⟨3, le_rfl, by decide, unitWord, zeroWord⟩
private def doubleRing : Endpoint.Ring := ⟨3, le_rfl, by decide, doubleWord, zeroWord⟩

theorem stored_clock_compensation (q : Fin 3 → ℝ) :
    unitRing.endpoint 2 q = doubleRing.endpoint 1 q := by
  have same : unitRing.exposure 2 = doubleRing.exposure 1 := by
    unfold Endpoint.Ring.exposure Exposure.ofRates unitRing doubleRing
    congr 1 <;> apply NNReal.coe_injective <;>
      simp [decoded_rates.1, decoded_rates.2.1, decoded_rates.2.2]
  have comparison := Endpoint.Ring.equal_exposures (first := unitRing) (second := doubleRing)
    rfl 2 1 same q
  simpa [unitRing, doubleRing, Fin.cast_eq_self] using comparison

end
end Navier.Transport.Regressions

/-- info: 'Navier.Transport.Regressions.nominal_non_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Regressions.nominal_non_dyadic


/-- info: 'Navier.Transport.Regressions.negative_velocity_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Regressions.negative_velocity_orientation


/-- info: 'Navier.Transport.Regressions.nominal_joint_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Regressions.nominal_joint_moments


/-- info: 'Navier.Transport.Regressions.zero_age' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Regressions.zero_age


/-- info: 'Navier.Transport.Regressions.compensated_rate_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Regressions.compensated_rate_clock


/-- info: 'Navier.Transport.Regressions.three_exposure_prefixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Regressions.three_exposure_prefixes


/-- info: 'Navier.Transport.Regressions.signed_amount_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Regressions.signed_amount_contraction


/-- info: 'Navier.Transport.Regressions.stored_clock_compensation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Transport.Regressions.stored_clock_compensation
