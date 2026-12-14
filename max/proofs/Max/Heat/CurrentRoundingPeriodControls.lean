import Max.Heat.CurrentRoundingPeriod
import Max.Geometry.WindingTopologyFixture
import Mathlib.Data.Fin.VecNotation

/-!
# Current quantization on the archived 3 × 2 × 2 relative product

The angular cells form a ring. The transverse sides are closed to face current.
All 24 archived positive-normal faces and all 12 original divergence rows are
retained. The archived cut counts signed crossings of the angular seam.
-/

namespace Max.CurrentRoundingPeriod.Controls

open Matrix
open Max.WindingTopology.Fixture (Cell Face divergence cut thin broad admitted)

set_option autoImplicit false

/-- The ten distinct cells, in traversal order, are
(0,0,0), (1,0,0), (1,1,0), (2,1,0), (0,1,0), (0,1,1), (1,1,1),
(2,1,1), (2,0,1), (0,0,1). The traversal returns to (0,0,0).
It crosses the seam on faces 2 and 1, and traverses faces 17 and 18 backwards. -/
def twoWrap : SignedCycle divergence 9 where
  cell := ⟨![0, 4, 6, 10, 2, 3, 7, 11, 9, 1], by decide +kernel⟩
  face := ⟨![4, 14, 10, 2, 19, 7, 11, 17, 1, 18], by decide +kernel⟩
  forward := ![true, true, true, true, true, true, true, false, true, false]
  column := by decide +kernel

def halfCurrent : Face → ℚ := twoWrap.segment 0 (1 / 2)

/-- Two positive seam crossings give winding two for one full traversal. -/
theorem full_winding : cut ⬝ᵥ castCurrent twoWrap.unitCurrent = 2 := by decide +kernel

theorem half_data : divergence *ᵥ halfCurrent = 0 ∧ cut ⬝ᵥ halfCurrent = 1 := by
  constructor
  · rw [halfCurrent, twoWrap.segment_balance, castCurrent_zero, mulVec_zero]
  · rw [halfCurrent, twoWrap.segment_period, castCurrent_zero, dotProduct_zero, full_winding]
    norm_num

/-- Neither sign of a half tie prescribes a tie breaker. Off-cycle face 3 is frozen. -/
theorem signed_brackets :
    halfCurrent 2 = 1 / 2 ∧ halfCurrent 17 = -(1 / 2) ∧
    (⌊halfCurrent 2⌋, ⌈halfCurrent 2⌉) = (0, 1) ∧
    (⌊halfCurrent 17⌋, ⌈halfCurrent 17⌉) = (-1, 0) ∧
    (⌊halfCurrent 3⌋, ⌈halfCurrent 3⌉) = (0, 0) := by decide +kernel

/-- Conservation alone admits exactly the zero current and the complete traversal. -/
theorem balanced_choices (z : Face → ℤ) :
    InBrackets halfCurrent z ∧ divergence *ᵥ castCurrent z = 0 ↔
      z = 0 ∨ z = twoWrap.unitCurrent := by
  simpa only [halfCurrent, twoWrap.segment_balance, castCurrent_zero, mulVec_zero, zero_add] using
    twoWrap.balanced_roundings_iff 0 z (show 0 < (1 / 2 : ℚ) by norm_num) (by norm_num)

/-- The two attainable winding values exclude the half-current's integral winding one. -/
theorem attainable_windings (p : ℚ) :
    (∃ z, RoundsAt divergence cut halfCurrent p z) ↔ p = 0 ∨ p = 2 := by
  simpa only [halfCurrent, castCurrent_zero, dotProduct_zero, full_winding, zero_add] using
    twoWrap.attainable_period_iff cut 0 (show 0 < (1 / 2 : ℚ) by norm_num) (by norm_num) p

theorem integral_period_obstruction :
    divergence *ᵥ halfCurrent = 0 ∧ cut ⬝ᵥ halfCurrent = 1 ∧
      ¬ ∃ z, RoundsAt divergence cut halfCurrent 1 z := by
  exact ⟨half_data.1, half_data.2, by rw [attainable_windings]; norm_num⟩

/-- The pre-existing thin, single-wrap representative, in integer coordinates. -/
def oneWrap : Face → ℤ := fun e => ⌊thin e⌋

theorem oneWrap_eq : castCurrent oneWrap = thin := by decide +kernel

/-- Letting just face 3 move from zero to one repairs the unit winding. Every
other face respects its original half-current bracket. -/
theorem one_face_repair :
    divergence *ᵥ castCurrent oneWrap = 0 ∧ cut ⬝ᵥ castCurrent oneWrap = 1 ∧
      oneWrap 3 = 1 ∧
      ∀ f, (⌊halfCurrent f⌋ ≤ oneWrap f ∧ oneWrap f ≤ ⌈halfCurrent f⌉) ↔ f ≠ 3 := by
  rw [oneWrap_eq]
  exact ⟨admitted.divThin, admitted.cutThin, by decide +kernel, by decide +kernel⟩

/-- Four parallel single-wrap currents of amplitude one quarter have winding one.
Concentrating the current on one ring preserves every bracket, balance, and period. -/
theorem distributed_rounds :
    divergence *ᵥ broad = 0 ∧ cut ⬝ᵥ broad = 1 ∧ RoundsAt divergence cut broad 1 oneWrap := by
  refine ⟨admitted.divBroad, admitted.cutBroad, ?_, ?_, ?_⟩
  · unfold InBrackets
    decide +kernel
  · rw [oneWrap_eq]
    exact admitted.divThin.trans admitted.divBroad.symm
  · rw [oneWrap_eq]
    exact admitted.cutThin

end Max.CurrentRoundingPeriod.Controls

/-- info: 'Max.CurrentRoundingPeriod.Controls.integral_period_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurrentRoundingPeriod.Controls.integral_period_obstruction

/-- info: 'Max.CurrentRoundingPeriod.Controls.one_face_repair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurrentRoundingPeriod.Controls.one_face_repair

/-- info: 'Max.CurrentRoundingPeriod.Controls.distributed_rounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurrentRoundingPeriod.Controls.distributed_rounds
