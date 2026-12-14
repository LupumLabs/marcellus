import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedSignedFold
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneCatalogue
import Navier.Stokes3ArchivedRowMaximumCapture.DirectedPatchWeight

/-! Directed Q48 row sums for the exact archived reference operand. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedDirectedFold

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Reference
open Bilinear Trace Lattice Supplier
open Observation.DegreeTwoFixtureNormal (primaryPatch)
open Observation.TwoSlabNormal (referenceNormal)
open ArchivedCorrection (RawIndex endpoint endpointCarrier)
open ArchivedResidual (positiveKeys mem_positiveKeys)
open ArchivedPressure (pressureAmplitude)
open ArchivedSignedFold (velocityAmplitude stressAmplitude normalFold referenceNormal_eq_fold)
open DegreeTwoSignedRow (patchWeight prescribedRows)
open DirectedTurnTrig (piLower piUpper pi_bounds)
open DirectedPatchWeight (Interval weight rawTurn weight_contains archived_weight_contains)
open PrescribedCosines (Harmonic fixtureModes fixturePressure)

set_option autoImplicit false

private def normalFactor (n : Mode) : ℚ := (frequency fixtureK n 0 : ℚ) * velocityAmplitude n 0 / 10

private def viscousBounds (n : Mode) : Interval :=
  (Interval.point (normalFactor n)).mul ⟨piLower, piUpper⟩

private def stressBounds (n : Mode) : Interval :=
  ⟨(viscousBounds n).lo - pressureAmplitude n, (viscousBounds n).hi - pressureAmplitude n⟩

private theorem stress_contains (n : Mode) :
    (stressBounds n).Contains (stressAmplitude primaryPatch n) := by
  have visc : (viscousBounds n).Contains ((normalFactor n : ℝ) * Real.pi) :=
    Interval.mul_contains (Interval.point_contains (normalFactor n)) pi_bounds
  have waveform : 2 * (1 / 20 : ℝ) * kappa fixtureLengths (frequency fixtureK n) 0 *
      (velocityAmplitude n 0 : ℝ) = (normalFactor n : ℝ) * Real.pi := by
    rw [kappa_apply, show fixtureLengths.L (0 : Fin 3) = 2 from rfl]
    simp only [normalFactor, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_ofNat]
    ring
  unfold stressAmplitude
  change (stressBounds n).Contains
    (2 * (1 / 20 : ℝ) * kappa fixtureLengths (frequency fixtureK n) 0 * (velocityAmplitude n 0 : ℝ) -
      (pressureAmplitude n : ℝ))
  rw [waveform]
  simp only [stressBounds, Interval.Contains, Rat.cast_sub]
  exact ⟨sub_le_sub_right visc.1 _, sub_le_sub_right visc.2 _⟩

/-- One complete signed pair's half contribution before area and orientation. -/
def dynamicRow (n : Mode) : Interval :=
  ((weight (frequency fixtureK n) (rawTurn n)).mul (stressBounds n)).roundQ48

theorem dynamic_contains (n : Mode) :
    (dynamicRow n).Contains
      (patchWeight fixtureLengths primaryPatch (frequency fixtureK n)
        (Residual.phaseAngle (fun i => (PrimarySeeds.turns i : ℝ)) n) * stressAmplitude primaryPatch n) :=
  Interval.roundQ48_contains (Interval.mul_contains (archived_weight_contains n) (stress_contains n))

/-- All six prescribed cosines already carry both signs. -/
def prescribedRow (h : Harmonic) : Interval :=
  ((Interval.point h.amplitude).mul (weight h.frequency h.turns)).roundQ48

theorem prescribed_contains (h : Harmonic) :
    (prescribedRow h).Contains ((h.amplitude : ℝ) *
      patchWeight fixtureLengths primaryPatch h.frequency (2 * Real.pi * (h.turns : ℝ))) :=
  Interval.roundQ48_contains
    (Interval.mul_contains (Interval.point_contains h.amplitude) (weight_contains h.frequency h.turns))

private theorem keys_catalogue :
    (positiveKeys 6).toFinset.image RawIndex.mode = rawModes 6 := by
  classical
  ext n
  constructor
  · rintro present
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp present
    exact mem_positiveKeys.mp (List.mem_toFinset.mp hk)
  · intro present
    let k : RawIndex := (n 0, n 1, n 2)
    have mode : k.mode = n := by funext j; fin_cases j <;> rfl
    have inside : k ∈ positiveKeys 6 := mem_positiveKeys.mpr (mode.symm ▸ present)
    exact Finset.mem_image.mpr ⟨k, List.mem_toFinset.mpr inside, mode⟩

private theorem raw_injective : Function.Injective RawIndex.mode := by
  intro a b same
  exact Prod.ext (congrFun same 0) (Prod.ext (congrFun same 1) (congrFun same 2))

private theorem keys_nodup : (positiveKeys 6).Nodup := by
  rw [← ArchivedResidual.SecondOne.keys]
  exact ArchivedResidual.SecondOne.unique

set_option maxRecDepth 1024 in
private theorem sum_keys (f : Mode → ℝ) :
    (∑ n : Index 6, f n.val) = ((positiveKeys 6).map fun k => f k.mode).sum := by
  classical
  change (∑ n ∈ (rawModes 6).attach, f n.val) = _
  rw [Finset.sum_attach, ← keys_catalogue, Finset.sum_image (fun _ _ _ _ same => raw_injective same),
    List.sum_toFinset _ keys_nodup]

private def sumRows {ι : Type} (keys : List ι) (f : ι → Interval) : Interval :=
  ⟨(keys.map fun i => (f i).lo).sum, (keys.map fun i => (f i).hi).sum⟩

private theorem sumRows_contains {ι : Type} (keys : List ι) (f : ι → Interval) (v : ι → ℝ)
    (checked : ∀ i ∈ keys, (f i).Contains (v i)) :
    (sumRows keys f).Contains (keys.map v).sum := by
  induction keys with
  | nil => norm_num [Interval.Contains, sumRows]
  | cons i rest ih =>
    have term := checked i (by simp)
    have tail := ih (fun j member => checked j (by simp [member]))
    simpa only [Interval.Contains, sumRows, List.map_cons, List.sum_cons, Rat.cast_add] using
      And.intro (add_le_add term.1 tail.1) (add_le_add term.2 tail.2)

/-- Sum all directed dynamic rows and the oppositely directed prescribed rows.
Each row was rounded before summation, so the list subtotal has a common Q48 denominator. -/
def bounds : Interval :=
  let dynamic := sumRows (positiveKeys 6) fun k => dynamicRow k.mode
  let prescribed := sumRows fixtureModes prescribedRow
  ⟨(24 / 25) * (2 * dynamic.lo - prescribed.hi), (24 / 25) * (2 * dynamic.hi - prescribed.lo)⟩

set_option maxRecDepth 1024 in
/-- The enclosure follows from the exact coefficient and phase definitions
on the original wrapped X patch. It covers the same operand used in the verdict. -/
theorem reference_contains : bounds.Contains
    (referenceNormal (1 / 20) fixtureLengths primaryPatch endpointCarrier
      (PrescribedCosines.carrier fixtureModes) endpoint fixturePressure) := by
  rw [referenceNormal_eq_fold]
  have area : primaryPatch.area = 24 / 25 := by norm_num [Patch.area, primaryPatch]
  have orientation : primaryPatch.sign.re = 1 := by simp [Patch.sign, primaryPatch]
  let term (n : Mode) : ℝ := patchWeight fixtureLengths primaryPatch (frequency fixtureK n)
    (Residual.phaseAngle (fun i => (PrimarySeeds.turns i : ℝ)) n) * stressAmplitude primaryPatch n
  unfold normalFold
  rw [area, orientation, one_mul]
  change bounds.Contains ((24 / 25) * (2 * (∑ n : Index 6, term n.val) -
    prescribedRows fixtureLengths primaryPatch fixtureModes))
  rw [sum_keys term]
  have dyn := sumRows_contains (positiveKeys 6) (fun k => dynamicRow k.mode)
    (fun k => term k.mode) (fun k _ => dynamic_contains k.mode)
  have pres := sumRows_contains fixtureModes prescribedRow _ (fun h _ => prescribed_contains h)
  simp only [bounds, Interval.Contains, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat,
    prescribedRows]
  exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left dyn.1 (by norm_num)) pres.2)
      (by norm_num),
    mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left dyn.2 (by norm_num)) pres.1)
      (by norm_num)⟩

end NavierStokes3ArchivedRowMaximumCapture.ArchivedDirectedFold

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedDirectedFold.dynamic_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedDirectedFold.dynamic_contains

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedDirectedFold.prescribed_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedDirectedFold.prescribed_contains

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedDirectedFold.reference_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedDirectedFold.reference_contains
