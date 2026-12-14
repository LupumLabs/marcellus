import Navier.Channel3.Certificate.Strain
import Navier.Channel3.CenteredRegressions

/-! Exact source-backed thin-channel controls and a divergent-candidate
counterexample with a solenoidal direction. Rational evaluation is checked
by the kernel and related to the actual selected gather. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.Regressions

open FaceTable CenteredSelectors CenteredCoordinates CenteredRegressionEvaluation SourceRegressions CenteredTransport

def value (v w : Nat → ℚ) : Datum → ℚ
  | .interior minus plus first second => (v first + v second) / 2 * ((w minus + w plus) / 2)
  | .normalCut _ face => v face / 2 * (w face / 2)
  | .closedWall _ => 0

def qB (grid : ChannelLayout3) (c : Axis3 → ℚ) (v w : Nat → ℚ) (face : Nat) : ℚ :=
  ∑ direction : Fin 3, c (SourceBridge.axisOf direction) *
    (value v w (description grid face (SourceBridge.axisOf direction) true) -
      value v w (description grid face (SourceBridge.axisOf direction) false))

theorem value_cast (grid : ChannelLayout3) (v w : Nat → ℚ) (boundary : Boundary grid) :
    CenteredFlux.boundaryValue grid (kernel grid (lift grid v) (lift grid w))
      (cut grid (lift grid v) (lift grid w)) boundary = (value v w (datum grid boundary) : ℝ) := by
  cases boundary <;> simp [CenteredFlux.boundaryValue, CenteredFlux.interiorValue, CenteredFlux.cutValue,
    kernel, cut, CenteredRegressionEvaluation.lift, datum, value]

theorem B_cast (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (coefficients : Axis3 → ℚ) (same : ∀ axis, (c axis : ℝ) = (coefficients axis : ℝ))
    (v w : Nat → ℚ) (face : Faces grid) :
    B grid admitted c (lift grid v) (lift grid w) face = (qB grid coefficients v w face.val : ℝ) := by
  simp only [B, CenteredFlux.gather, value_cast, selected_description, qB,
    Rat.cast_sum, Rat.cast_mul, Rat.cast_sub, same]

theorem pair_cast (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (coefficients : Axis3 → ℚ) (same : ∀ axis, (c axis : ℝ) = (coefficients axis : ℝ))
    (u v w : Nat → ℚ) :
    pair grid (lift grid u) (B grid admitted c (lift grid v) (lift grid w)) =
      (qWork grid u (qB grid coefficients v w) : ℝ) := by
  rw [pair, qWork, ← Fin.sum_univ_eq_sum_range]
  simp only [Rat.cast_sum, Rat.cast_mul, CenteredRegressionEvaluation.lift, B_cast grid admitted c coefficients same]

theorem thin_one_closed (v w : Nat → ℚ) (face : Faces thinOne) (forward : Bool) :
    CenteredFlux.boundaryValue thinOne (kernel thinOne (lift thinOne v) (lift thinOne w))
      (cut thinOne (lift thinOne v) (lift thinOne w))
      (selected thinOne thin_one_admitted face .Y forward) = 0 := by
  rw [value_cast, CenteredSourceRegressions.thin_one_closed]
  norm_num [value]

def firstIndex (face : Nat) : ℚ := face + 1
def secondIndex (face : Nat) : ℚ := face + 2

theorem thin_one_numbers : qB thinOne CenteredSourceRegressions.coefficients firstIndex secondIndex 0 = -3423 / 4 ∧
    qB thinOne CenteredSourceRegressions.coefficients firstIndex secondIndex 15 = -3943 / 4 := by
  decide +kernel

theorem thin_one_horizontal :
    B thinOne thin_one_admitted CenteredSourceRegressions.spacings (lift thinOne firstIndex) (lift thinOne secondIndex) ⟨0, by decide⟩ = -3423 / 4 ∧
    B thinOne thin_one_admitted CenteredSourceRegressions.spacings (lift thinOne firstIndex) (lift thinOne secondIndex) ⟨15, by decide⟩ = -3943 / 4 := by
  rw [B_cast _ _ _ _ CenteredSourceRegressions.coefficients_exact,
    B_cast _ _ _ _ CenteredSourceRegressions.coefficients_exact, thin_one_numbers.1, thin_one_numbers.2]
  norm_num

def normalUnit (face : Nat) : ℚ := if 30 ≤ face ∧ face < 45 then 1 else 0
def normalTwo (face : Nat) : ℚ := 2 * normalUnit face
def normalThree (face : Nat) : ℚ := 3 * normalUnit face

theorem thin_two_cut_records (forward : Bool) :
    datum thinTwo (selected thinTwo thin_two_admitted ⟨30, by decide⟩ .Y forward) = .normalCut forward 30 ∧
    CenteredFlux.boundaryValue thinTwo (kernel thinTwo (lift thinTwo normalTwo) (lift thinTwo normalThree))
      (cut thinTwo (lift thinTwo normalTwo) (lift thinTwo normalThree))
      (selected thinTwo thin_two_admitted ⟨30, by decide⟩ .Y forward) = 3 / 2 := by
  have record : datum thinTwo (selected thinTwo thin_two_admitted ⟨30, by decide⟩ .Y forward) = .normalCut forward 30 := by
    cases forward
    · exact (CenteredSourceRegressions.thin_two_distinct_cuts 0).1
    · exact (CenteredSourceRegressions.thin_two_distinct_cuts 0).2
  refine ⟨record, ?_⟩
  rw [value_cast, record]
  norm_num [value, normalTwo, normalThree, normalUnit]

theorem thin_two_numbers : ∀ face : Faces thinTwo,
    qB thinTwo CenteredSourceRegressions.coefficients normalTwo normalThree face.val = 0 := by
  decide +kernel

theorem thin_two_cancel : B thinTwo thin_two_admitted CenteredSourceRegressions.spacings
    (lift thinTwo normalTwo) (lift thinTwo normalThree) = 0 := by
  funext face
  rw [B_cast _ _ _ _ CenteredSourceRegressions.coefficients_exact, thin_two_numbers]
  norm_num

def shear (face : Nat) : ℚ := if face < 30 then (if face / 3 % 2 = 0 then 1 else 2) else 0

theorem shear_numbers :
    (∀ cell : Cells thinTwo, qDivergence thinTwo CenteredSourceRegressions.coefficients shear cell.val = 0) ∧
    (∀ face : Faces thinTwo, qConvection thinTwo CenteredSourceRegressions.coefficients shear face.val = 0) ∧
    qWork thinTwo shear (qB thinTwo CenteredSourceRegressions.coefficients normalUnit shear) +
      qWork thinTwo shear (qB thinTwo CenteredSourceRegressions.coefficients shear normalUnit) = -135 / 2 ∧
    qDivergence thinTwo CenteredSourceRegressions.coefficients normalUnit 0 = 3 ∧
    qB thinTwo CenteredSourceRegressions.coefficients normalUnit shear 0 = 9 / 2 ∧
    qB thinTwo CenteredSourceRegressions.coefficients shear normalUnit 0 = 0 := by
  decide +kernel

theorem direction_solenoidal (cell : Cells thinTwo) :
    (FaceTable.model thinTwo thin_two_admitted CenteredSourceRegressions.spacings).divergence (lift thinTwo shear) cell = 0 := by
  rw [divergence_cast _ _ _ _ CenteredSourceRegressions.coefficients_exact, shear_numbers.1]
  norm_num

theorem direction_convection_zero : convection thinTwo thin_two_admitted CenteredSourceRegressions.spacings (lift thinTwo shear) = 0 := by
  funext face
  rw [convection_cast _ _ _ _ CenteredSourceRegressions.coefficients_exact, shear_numbers.2.1]
  norm_num

theorem H_zero : H thinTwo thin_two_admitted CenteredSourceRegressions.spacings (lift thinTwo normalUnit) (lift thinTwo shear) = 0 := by
  rw [H, direction_convection_zero]
  simp only [pair, Pi.zero_apply, mul_zero, sum_const_zero, neg_zero]

theorem linear_pair_value : pair thinTwo (lift thinTwo shear)
    (linearPart thinTwo thin_two_admitted CenteredSourceRegressions.spacings (lift thinTwo normalUnit) (lift thinTwo shear)) = -135 / 2 := by
  simp only [pair, linearPart, Pi.add_apply, mul_add, sum_add_distrib]
  change pair thinTwo (lift thinTwo shear) (B thinTwo thin_two_admitted CenteredSourceRegressions.spacings (lift thinTwo normalUnit) (lift thinTwo shear)) +
    pair thinTwo (lift thinTwo shear) (B thinTwo thin_two_admitted CenteredSourceRegressions.spacings (lift thinTwo shear) (lift thinTwo normalUnit)) = _
  rw [pair_cast _ _ _ _ CenteredSourceRegressions.coefficients_exact,
    pair_cast _ _ _ _ CenteredSourceRegressions.coefficients_exact, ← Rat.cast_add, shear_numbers.2.2.1]
  norm_num

theorem candidate_not_solenoidal :
    ¬∀ cell, (FaceTable.model thinTwo thin_two_admitted CenteredSourceRegressions.spacings).divergence (lift thinTwo normalUnit) cell = 0 := by
  intro closed
  have actual := closed ⟨0, by decide⟩
  rw [divergence_cast _ _ _ _ CenteredSourceRegressions.coefficients_exact, shear_numbers.2.2.2.1] at actual
  norm_num at actual

theorem nonsymmetric_values :
    B thinTwo thin_two_admitted CenteredSourceRegressions.spacings (lift thinTwo normalUnit) (lift thinTwo shear) ⟨0, by decide⟩ = 9 / 2 ∧
    B thinTwo thin_two_admitted CenteredSourceRegressions.spacings (lift thinTwo shear) (lift thinTwo normalUnit) ⟨0, by decide⟩ = 0 := by
  rw [B_cast _ _ _ _ CenteredSourceRegressions.coefficients_exact,
    B_cast _ _ _ _ CenteredSourceRegressions.coefficients_exact, shear_numbers.2.2.2.2.1, shear_numbers.2.2.2.2.2]
  norm_num

/-- Independent finite values disprove omission of the candidate divergence
term, even though the direction is exactly source-solenoidal. -/
theorem divergence_term_necessary :
    pair thinTwo (lift thinTwo shear)
      (linearPart thinTwo thin_two_admitted CenteredSourceRegressions.spacings (lift thinTwo normalUnit) (lift thinTwo shear)) ≠
        H thinTwo thin_two_admitted CenteredSourceRegressions.spacings (lift thinTwo normalUnit) (lift thinTwo shear) := by
  rw [linear_pair_value, H_zero]
  norm_num

theorem volume_is_explicit : work thinTwo (2 / 5) (lift thinTwo shear)
    (linearPart thinTwo thin_two_admitted CenteredSourceRegressions.spacings (lift thinTwo normalUnit) (lift thinTwo shear)) = -27 ∧
    (2 / 5 : ℝ) * H thinTwo thin_two_admitted CenteredSourceRegressions.spacings (lift thinTwo normalUnit) (lift thinTwo shear) = 0 := by
  rw [work, linear_pair_value, H_zero]
  norm_num

theorem H_cast (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (coefficients : Axis3 → ℚ) (same : ∀ axis, (c axis : ℝ) = (coefficients axis : ℝ))
    (x e : Nat → ℚ) : H grid admitted c (lift grid x) (lift grid e) =
      -(qWork grid x (qConvection grid coefficients e) : ℝ) := by
  rw [H, pair, qWork, ← Fin.sum_univ_eq_sum_range]
  simp only [Rat.cast_sum, Rat.cast_mul, CenteredRegressionEvaluation.lift, convection_cast grid admitted c coefficients same]

abbrev controlGrid := CenteredCutRegressions.grid
abbrev controlAdmitted := CenteredCutRegressions.admitted

def largeTangential (face : Nat) : ℚ :=
  match componentAt controlGrid face with | .X => 1000000 | .Y => 0 | .Z => -2000000

theorem large_uniform_number : qWork controlGrid largeTangential
    (qConvection controlGrid CenteredCutRegressions.coefficients CenteredCutRegressions.velocity) = 0 ∧
    qConvection controlGrid CenteredCutRegressions.coefficients CenteredCutRegressions.velocity 0 = 1 := by
  decide +kernel

/-- Independent cancellation against a direction with nonzero convection. -/
theorem large_uniform_candidate :
    (∀ cell, (FaceTable.model controlGrid controlAdmitted CenteredCutRegressions.spacings).divergence
      (lift controlGrid CenteredCutRegressions.velocity) cell = 0) ∧
    H controlGrid controlAdmitted CenteredCutRegressions.spacings
      (uniformTangential controlGrid controlAdmitted 1000000 (-2000000))
      (lift controlGrid CenteredCutRegressions.velocity) = 0 ∧
    convection controlGrid controlAdmitted CenteredCutRegressions.spacings
      (lift controlGrid CenteredCutRegressions.velocity) ⟨0, by decide⟩ = 1 ∧
    uniformTangential controlGrid controlAdmitted 1000000 (-2000000) ⟨0, by decide⟩ = 1000000 ∧
    uniformTangential controlGrid controlAdmitted 1000000 (-2000000) ⟨45, by decide⟩ = -2000000 := by
  have lifted : uniformTangential controlGrid controlAdmitted 1000000 (-2000000) = lift controlGrid largeTangential := by
    funext face
    simp only [uniformTangential, Viscosity.constant, (block_description controlGrid controlAdmitted face).1,
      CenteredRegressionEvaluation.lift, largeTangential]
    cases componentAt controlGrid face.val <;> norm_num
  refine ⟨CenteredCutRegressions.actual_divergence_zero, ?_, ?_, ?_, ?_⟩
  · rw [lifted, H_cast _ _ _ _ CenteredCutRegressions.coefficients_exact, large_uniform_number.1]
    norm_num
  · rw [convection_cast _ _ _ _ CenteredCutRegressions.coefficients_exact, large_uniform_number.2]
    norm_num
  all_goals
    simp only [uniformTangential, Viscosity.constant, (block_description controlGrid controlAdmitted _).1]
    rfl

end Navier.Channel3.Certificate.Regressions
