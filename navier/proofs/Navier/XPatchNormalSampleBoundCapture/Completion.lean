import Navier.XPatchNormalSampleBoundCapture.Entry

open Aeneas Aeneas.Std Result WP
open NavierXPatchNormalSampleBoundCapture
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open Navier.RadauEndpointTermsCapture
open Navier.Grid3 FaceTable
open Navier.SourceProofs
open Navier.SourceProofs.Arithmetic (denote)
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)
open Navier.SourceProofs.Inventory (Ordered)

namespace Navier.XPatchNormalSampleBoundCapture.Completion

open cartesian.stokes3 (Stokes3Budget)
open cartesian.stokes3.stress.patch (PatchTraction3)
open cartesian.stokes3.stress.patch.arithmetic (Integer Interval)
open cartesian.stokes3.stress.patch.normal_sample_bound
  (within_absolute_limit within_absolute_limit_loop)
open Navier.XPatchNormalSampleCapture (ObservationFits sampleWords)
open Navier.PeriodicPatchTractionSource
open Gauge (dyadic realDenote)
open Cap (binaryUnits)

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private def decodedReal (word : binary64.Nonnegative) : ℝ :=
  (binaryUnits word : ℝ) / 2 ^ 1074

private theorem nonnegative_word (bits : U64) (word : binary64.Nonnegative)
    (decoded : Word.Decoded bits word) :
    (rationalWord bits : ℝ) = decodedReal word := by
  have same : binaryUnits word = Word.magnitude bits := decoded.2.1
  have signed : Arithmetic.Signed.signedWord bits = (Word.magnitude bits : ℤ) := by
    rcases decoded.1.2 with sign | ⟨exponent, fraction⟩
    · simp only [Arithmetic.Signed.signedWord, if_pos sign]
    · have zero : Word.magnitude bits = 0 := by simp [Word.magnitude, exponent, fraction]
      simp [Arithmetic.Signed.signedWord, zero]
  simp only [rationalWord, decodedReal, signed, same, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
    Rat.cast_ofNat, Int.cast_natCast]

private theorem decoded_positive (word : binary64.Nonnegative) (positive : 0 < word.significand.val) :
    0 < decodedReal word := by
  have unitsPositive : 0 < binaryUnits word := Nat.mul_pos positive (Nat.two_pow_pos _)
  exact div_pos (by exact_mod_cast unitsPositive) (pow_pos (by norm_num) _)

private theorem abs_dyadic (value : Integer) :
    |dyadic 3366 value| = (denote value.magnitude : ℝ) / 2 ^ 3366 := by
  rw [dyadic, abs_div, abs_of_pos (show 0 < (2 : ℝ) ^ (3366 : Nat) from pow_pos (by norm_num) _),
    realDenote, SharedArithmetic.intDenote_eq]
  cases value.negative <;> simp [SharedArithmetic.signed]

def enclosureMagnitude (out : Interval) : ℝ :=
  max |dyadic 3366 out.lower| |dyadic 3366 out.upper|

/-- The actual comparison selects the larger absolute endpoint exactly. -/
theorem selected_magnitude (out : Interval) (order : Ordering)
    (compared : Integer.compare_abs out.lower out.upper = ok order) :
    (denote (Entry.selectedEndpoint out order).magnitude : ℝ) / 2 ^ 3366 =
      enclosureMagnitude out := by
  have provider : NavierPeriodicPatchTractionSource.cartesian.stokes3.stress.patch.arithmetic.Integer.compare_abs
      out.lower out.upper = ok order := compared
  have ordered : Ordered (denote out.lower.magnitude) (denote out.upper.magnitude) order := by
    simpa only [provider, spec_ok] using Register104.compare_abs_spec out.lower out.upper
  have positive : (0 : ℝ) ≤ 2 ^ (3366 : Nat) := pow_nonneg (by norm_num) _
  rw [enclosureMagnitude, abs_dyadic, abs_dyadic]
  cases order with
  | lt =>
    have le : (denote out.lower.magnitude : ℝ) ≤ denote out.upper.magnitude := by
      exact_mod_cast Nat.le_of_lt (show denote out.lower.magnitude < denote out.upper.magnitude from ordered)
    rw [max_eq_right (div_le_div_of_nonneg_right le positive)]
    rfl
  | eq =>
    have eq : (denote out.lower.magnitude : ℝ) = denote out.upper.magnitude := by
      exact_mod_cast (show denote out.lower.magnitude = denote out.upper.magnitude from ordered)
    rw [max_eq_left (div_le_div_of_nonneg_right (le_of_eq eq.symm) positive)]
    rfl
  | gt =>
    have le : (denote out.upper.magnitude : ℝ) ≤ denote out.lower.magnitude := by
      exact_mod_cast Nat.le_of_lt (show denote out.upper.magnitude < denote out.lower.magnitude from ordered)
    rw [max_eq_left (div_le_div_of_nonneg_right le positive)]
    rfl

private theorem scale_area (m y z : ℝ) :
    (m * y * z) / 2 ^ 5514 =
      m / 2 ^ 3366 * (y / 2 ^ 1074) * (z / 2 ^ 1074) := by
  rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add]

/-- A successful Boolean reports whether the selected endpoint enclosure,
after the two positive original tangent factors, fits the cap. A false
result reports failure of this enclosure test. -/
theorem enclosure_gate (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (obs : PatchTraction3) (frame : obs.frame = p.candidate) (limit : F64)
    (budget after : Stokes3Budget) (passed : Bool)
    (actual : within_absolute_limit obs limit budget = ok (.Ok passed, after)) :
    ∃ scanned out,
      within_absolute_limit_loop obs budget (sourceLayout p).cells
        ⟨PressureSum.initial, PressureSum.initial⟩ 0#usize none = ok (scanned, out, none) ∧
      Stokes3Budget.charge scanned 1#usize = ok (.Ok (), after) ∧
      0 < XPatchPressure.lengthProduct ((Geometry.geometry obs).words p) ∧
      (passed = true ↔ XPatchPressure.lengthProduct ((Geometry.geometry obs).words p) *
        enclosureMagnitude out ≤ (rationalWord limit.bits : ℝ)) := by
  obtain ⟨fits, _, cap, y, z, scanned, out, order, _, capMeaning, yCall, zCall, scan,
    charge, selected, compareCall⟩ := Entry.stages p inputs obs frame limit budget after passed actual
  obtain ⟨_, yMeaning, yPositive⟩ := Entry.positive_length_successful _ y yCall
  obtain ⟨_, zMeaning, zPositive⟩ := Entry.positive_length_successful _ z zCall
  have tangents := Geometry.tangent_words p inputs obs fits
  have area : XPatchPressure.lengthProduct ((Geometry.geometry obs).words p) =
      decodedReal y * decodedReal z := by
    rw [XPatchPressure.lengthProduct, tangents.1, tangents.2,
      nonnegative_word _ _ yMeaning, nonnegative_word _ _ zMeaning]
  have numeric := Cap.capped_product_real (Entry.selectedEndpoint out order).magnitude y z cap
    yMeaning.2.2.2 zMeaning.2.2.2 capMeaning.2.2.2 passed compareCall
  simp only [Nat.cast_mul, scale_area, selected_magnitude out order selected] at numeric
  change passed = true ↔ enclosureMagnitude out * decodedReal y * decodedReal z ≤ decodedReal cap at numeric
  refine ⟨scanned, out, scan, charge, ?_, ?_⟩
  · rw [area]
    exact mul_pos (decoded_positive y yPositive) (decoded_positive z zPositive)
  · rw [area, nonnegative_word _ _ capMeaning, show
      decodedReal y * decodedReal z * enclosureMagnitude out =
        enclosureMagnitude out * decodedReal y * decodedReal z by ac_rfl]
    exact numeric

private theorem orientation_abs (words : XPatchPressure.Words) :
    |XPatchPressure.orientation words| = 1 := by
  cases negative : words.negative <;> simp [XPatchPressure.orientation, negative]

/-- An actual accepted radius bounds the signed weighted sample defect of the
same borrowed X-normal observation and the exact pressure-bearing endpoint. -/
theorem within_absolute_limit_sound (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (obs : PatchTraction3) (fits : ObservationFits p obs)
    (outward : Geometry.OutwardTables p obs)
    (finite : ∀ cell, XPatchNormalSample.FiniteWords
      (XPatchNormalSample.preparedWords p inputs cell (sampleWords p obs fits cell)))
    (limit : F64) (budget after : Stokes3Budget)
    (actual : within_absolute_limit obs limit budget = ok (.Ok true, after)) :
    |XPatchRadauPressure.sampleDefect p inputs (Geometry.geometry obs) (sampleWords p obs fits)
      (XPatchNormalSample.viscousX p inputs)| ≤ (rationalWord limit.bits : ℝ) := by
  obtain ⟨scanned, out, scan, _, areaPositive, gate⟩ :=
    enclosure_gate p inputs obs fits.frame limit budget after true actual
  have inside := Scan.enclosure p inputs obs fits outward.fits (Geometry.factors p inputs obs)
    (Geometry.enclosed_factors p inputs obs outward) finite budget scanned out scan
  have bounded := abs_le_max_abs_abs inside.1 inside.2
  rw [Geometry.sample_defect p inputs obs fits, abs_mul, orientation_abs, one_mul, abs_mul,
    abs_of_pos areaPositive]
  exact (mul_le_mul_of_nonneg_left bounded areaPositive.le).trans (gate.mp rfl)

end
end Navier.XPatchNormalSampleBoundCapture.Completion

/-- info: 'Navier.XPatchNormalSampleBoundCapture.Completion.selected_magnitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchNormalSampleBoundCapture.Completion.selected_magnitude

/-- info: 'Navier.XPatchNormalSampleBoundCapture.Completion.enclosure_gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchNormalSampleBoundCapture.Completion.enclosure_gate

/-- info: 'Navier.XPatchNormalSampleBoundCapture.Completion.within_absolute_limit_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchNormalSampleBoundCapture.Completion.within_absolute_limit_sound
