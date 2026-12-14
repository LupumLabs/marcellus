import Navier.FreeSurfaceResponseCurl.ProjectedKineticPower.Spectrum
import Navier.FreeSurfaceResponseCurl.ProjectedKineticPower.Words

/-! Conditional contact between the native wet-stage Fourier rows, their
picowatt readout, and the extracted tolerance decision. -/

namespace Navier.FreeSurfaceResponseCurl.ProjectedKineticPower

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open GraphFlux (graphFlux ExactSpectrum IntegerSpectrum Radical Spectrum)
open GraphFlux.ExactSpectrum (realRadical value)
open GraphHeightUpdate (phaseVector phaseVector_cos phaseVector_sin)
open GraphKinetic (SignedWords advectiveBulk kineticDensity movingBoundaryPower PeriodicVelocity
  constantCoefficient oppositeMean oppositeMean_eq)
open ReciprocalGraph (Coordinates PhaseIndex Trace rowMap heightPhases IsGraphTrace surface)
open Stretching (cartesianGradient)
open Transport (SlabVelocity SmoothVelocity)
open NavierKineticPowerSource (classify DecisionSound POWER_TOLERANCE_PW_M2 wattsPerSquareMetre)
open Aeneas Aeneas.Std Result
open scoped BigOperators ContDiff

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable {ι : Type} [Fintype ι]

private def nativePhase (rows : IntegerSpectrum) (k : Wavevector) (ph : Fin 2) : Radical :=
  let z := rows.coefficient k
  let part := if ph = 0 then z.re else -z.im
  ⟨2 * part.im, part.re⟩

private theorem native_coefficient_eq (rows : IntegerSpectrum) {a : ExactSpectrum}
    (matched : rows.Matches a) (k : Wavevector) : rows.coefficient k = a k := by
  classical
  by_cases stored : k ∈ rows.coefficients.support ∪ a.support
  · exact matched k stored
  · rw [Finset.mem_union, not_or] at stored
    simp [IntegerSpectrum.coefficient, GraphFlux.ExactSpectrum.decodeLimbs,
      Finsupp.notMem_support_iff.1 stored.1, Finsupp.notMem_support_iff.1 stored.2]
    rfl

private theorem native_phase_eq (rows : IntegerSpectrum) {a : ExactSpectrum}
    (matched : rows.Matches a) (k : Wavevector) (ph : Fin 2) :
    realRadical (nativePhase rows k ph) = phaseVector a k ph := by
  have scaled (r : Radical) : realRadical (⟨2 * r.im, r.re⟩ : Radical) = Real.sqrt 2 * realRadical r := by
    simp only [GraphFlux.ExactSpectrum.realRadical_apply, Rat.cast_mul, Rat.cast_ofNat, mul_add]
    rw [mul_left_comm (Real.sqrt 2), Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have phases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases phases ph with rfl | rfl
  · rw [phaseVector_cos]
    simp only [nativePhase, if_true, native_coefficient_eq rows matched, scaled,
      GraphFlux.ExactSpectrum.lift_coeff, GraphFlux.ExactSpectrum.complexRadical_re]
  · rw [phaseVector_sin]
    simp only [nativePhase, show (1 : Fin 2) ≠ 0 by decide, if_false,
      native_coefficient_eq rows matched, scaled, map_neg, mul_neg, GraphFlux.ExactSpectrum.lift_coeff,
      GraphFlux.ExactSpectrum.complexRadical_im]

private def nativeRetainedPair (band : Band ι) (x y : IntegerSpectrum) : Radical :=
  ∑ m, ∑ ph, nativePhase x (band.frequency m).wavevector ph * nativePhase y (band.frequency m).wavevector ph

/-- The retained phase contraction minus the full zero-mode contraction, in
the sign convention of moving-boundary power minus Cartesian advection. -/
def nativeSignedWork (band : Band ι) (kinetic flux : IntegerSpectrum) : Radical :=
  nativeRetainedPair band kinetic flux - oppositeMean kinetic flux

def nativeMeanSquare (band : Band ι) (s : IntegerSpectrum) : Radical :=
  oppositeMean s s - nativeRetainedPair band s s

private theorem physical_continuous (p : Parameters) {a : ExactSpectrum} {f : Horizontal → ℝ}
    (field : ∀ x, value (p.fundamental • x) a = (f x : ℂ)) : Continuous f := by
  rw [← GraphFlux.ExactSpectrum.physical_eq p field]
  exact (Spectrum.denote_continuous _).comp (continuous_id.const_smul _)

private theorem native_retained_pair_eq (p : Parameters) (band : Band ι)
    {f g : Horizontal → ℝ} {a b : ExactSpectrum}
    (fieldA : ∀ x, value (p.fundamental • x) a = (f x : ℂ))
    (fieldB : ∀ x, value (p.fundamental • x) b = (g x : ℂ))
    (rowsA rowsB : IntegerSpectrum) (matchA : rowsA.Matches a) (matchB : rowsB.Matches b) :
    realRadical (nativeRetainedPair band rowsA rowsB) = meanProduct p f (projectField p band g) := by
  rw [projected_pair_eq_phases p band (physical_continuous p fieldA),
    project_eq_phases p band fieldA, project_eq_phases p band fieldB, nativeRetainedPair]
  simp_rw [map_sum, map_mul, native_phase_eq rowsA matchA, native_phase_eq rowsB matchB]

private theorem native_full_pair_eq (p : Parameters) {f g : Horizontal → ℝ} {a b : ExactSpectrum}
    (fieldA : ∀ x, value (p.fundamental • x) a = (f x : ℂ))
    (fieldB : ∀ x, value (p.fundamental • x) b = (g x : ℂ))
    (rowsA rowsB : IntegerSpectrum) (matchA : rowsA.Matches a) (matchB : rowsB.Matches b) :
    realRadical (oppositeMean rowsA rowsB) = meanProduct p f g := by
  have realA := GraphFlux.ExactSpectrum.hermitian_of_physical_value p fieldA
  have realB := GraphFlux.ExactSpectrum.hermitian_of_physical_value p fieldB
  rw [oppositeMean_eq _ _ matchA matchB, ← constantCoefficient, exact_cross_eq p realA realB,
    GraphFlux.ExactSpectrum.physical_eq p fieldA, GraphFlux.ExactSpectrum.physical_eq p fieldB]

private theorem native_mean_square_eq (p : Parameters) (band : Band ι)
    {f : Horizontal → ℝ} {a : ExactSpectrum} (field : ∀ x, value (p.fundamental • x) a = (f x : ℂ))
    (rows : IntegerSpectrum) (matched : rows.Matches a) :
    realRadical (nativeMeanSquare band rows) = rms p (omitted p band f) ^ 2 := by
  have continuous := physical_continuous p field
  have gap := projected_pair_gap p band continuous continuous
  have real := outsideBand_hermitian band (GraphFlux.ExactSpectrum.hermitian_of_physical_value p field)
  have square := GraphFlux.ExactSpectrum.power_eq_physical p _ real
  rw [← omitted_eq_outsideBand p band field] at square
  calc
    _ = meanProduct p f f - meanProduct p f (projectField p band f) := by
      rw [nativeMeanSquare, map_sub, native_full_pair_eq p field field rows rows matched matched,
        native_retained_pair_eq p band field field rows rows matched matched]
    _ = meanProduct p (omitted p band f) (omitted p band f) := by linarith only [gap]
    _ = rms p (omitted p band f) ^ 2 := by
      simpa only [meanProduct, pow_two] using square.symm.trans (exact_omitted_power_eq p band field)

/-- The full native zero-mode contractions and their retained phase sums
give the physical omitted pairing and both omitted Parseval squares. -/
theorem native_accumulators_eq (p : Parameters) (band : Band ι)
    {kappa q : Horizontal → ℝ} {kinetic flux : ExactSpectrum}
    (kineticField : ∀ x, value (p.fundamental • x) kinetic = (kappa x : ℂ))
    (fluxField : ∀ x, value (p.fundamental • x) flux = (q x : ℂ))
    (kineticRows fluxRows : IntegerSpectrum)
    (kineticMatches : kineticRows.Matches kinetic) (fluxMatches : fluxRows.Matches flux) :
    realRadical (nativeSignedWork band kineticRows fluxRows) =
        -meanProduct p (omitted p band kappa) (omitted p band q) ∧
    realRadical (nativeMeanSquare band kineticRows) = rms p (omitted p band kappa) ^ 2 ∧
    realRadical (nativeMeanSquare band fluxRows) = rms p (omitted p band q) ^ 2 := by
  refine ⟨?_, native_mean_square_eq p band kineticField kineticRows kineticMatches,
    native_mean_square_eq p band fluxField fluxRows fluxMatches⟩
  rw [nativeSignedWork, map_sub,
    native_retained_pair_eq p band kineticField fluxField kineticRows fluxRows kineticMatches fluxMatches,
    native_full_pair_eq p kineticField fluxField kineticRows fluxRows kineticMatches fluxMatches]
  exact projected_pair_gap p band (physical_continuous p kineticField) (physical_continuous p fluxField)

def nativeSignedWords (band : Band ι) (kinetic flux : IntegerSpectrum) : SignedWords :=
  signedPicowattWords (nativeSignedWork band kinetic flux)

def nativeRmsCap (band : Band ι) (kinetic flux : IntegerSpectrum) : ℤ :=
  rmsCapWord (nativeMeanSquare band kinetic) (nativeMeanSquare band flux)

/-- The captured machine decision applies to a matched instantaneous wet
stage. The graph, Cartesian fields, signed rows and returned word conversions
are explicit matches to the native operands. -/
theorem matched_trace_native_power_decision {ν : Type} [Fintype ν] [DecidableEq ν]
    (p : Parameters) (band : Band ι) (trace : Trace ν (PhaseIndex ι))
    {eta : Horizontal → ℝ} (u : Coordinates ν → SlabVelocity) (a : Coordinates ν)
    (matched : IsGraphTrace p band trace eta u) (hu : SmoothVelocity (u a)) (heta : ContDiff ℝ ∞ eta)
    (periodicU : PeriodicVelocity p (u a))
    (periodicEta : ∀ x j, eta (x + p.period • Pi.single j 1) = eta x)
    (divergence : ∀ z x, ∑ j, cartesianGradient (u a) z x j j = 0)
    (bed : ∀ x, u a (-p.physical.1.depth) x 2 = 0)
    (kinetic flux : ExactSpectrum)
    (kineticField : ∀ x, value (p.fundamental • x) kinetic =
      (kineticDensity p.physical.1.density (u a) (eta x) x : ℂ))
    (fluxField : ∀ x, value (p.fundamental • x) flux = (graphFlux (u a) eta x : ℂ))
    (kineticRows fluxRows : IntegerSpectrum)
    (kineticMatches : kineticRows.Matches kinetic) (fluxMatches : fluxRows.Matches flux)
    (lower upper cap : Std.I64)
    (lowerMatches : lower.val = (nativeSignedWords band kineticRows fluxRows).lower)
    (upperMatches : upper.val = (nativeSignedWords band kineticRows fluxRows).upper)
    (capMatches : cap.val = nativeRmsCap band kineticRows fluxRows) :
    let q := graphFlux (u a) eta
    let kappa := fun x => kineticDensity p.physical.1.density (u a) (eta x) x
    let e := surface p band (heightPhases (rowMap trace.matrix a))
    let gap := movingBoundaryPower p (u a) eta e - advectiveBulk p (u a) eta
    heightPhases (rowMap trace.matrix a) = (fun m ph => phaseVector flux (band.frequency m).wavevector ph) ∧
    wattsPerSquareMetre lower.val ≤ gap ∧ gap ≤ wattsPerSquareMetre upper.val ∧
    rms p (omitted p band kappa) * rms p (omitted p band q) ≤ wattsPerSquareMetre cap.val ∧
    ∃ answer, classify lower upper cap POWER_TOLERANCE_PW_M2 = ok (some answer) ∧
      DecisionSound answer (wattsPerSquareMetre lower.val) (wattsPerSquareMetre upper.val)
        (wattsPerSquareMetre cap.val) (15 / 100000000) gap := by
  dsimp only
  obtain ⟨gap, bound⟩ := matched_trace_boundary_gap p band trace u a matched hu heta periodicU periodicEta divergence bed
  obtain ⟨signed, kineticSq, fluxSq⟩ :=
    native_accumulators_eq p band kineticField fluxField kineticRows fluxRows kineticMatches fluxMatches
  have enclosure := signedPicowattWords_encloses (nativeSignedWork band kineticRows fluxRows)
  rw [signed, ← gap] at enclosure
  have lowerBound := enclosure.1
  have upperBound := enclosure.2
  change wattsPerSquareMetre (nativeSignedWords band kineticRows fluxRows).lower ≤ _ at lowerBound
  change _ ≤ wattsPerSquareMetre (nativeSignedWords band kineticRows fluxRows).upper at upperBound
  rw [← lowerMatches] at lowerBound
  rw [← upperMatches] at upperBound
  have kNonnegative : 0 ≤ realRadical (nativeMeanSquare band kineticRows) := by rw [kineticSq]; positivity
  have qNonnegative : 0 ≤ realRadical (nativeMeanSquare band fluxRows) := by rw [fluxSq]; positivity
  have capBound := rmsCapWord_bounds _ _ kNonnegative qNonnegative
  have sqrtRms (f : Horizontal → ℝ) : Real.sqrt (rms p f ^ 2) = rms p f :=
    Real.sqrt_sq (Real.sqrt_nonneg _)
  rw [kineticSq, fluxSq, sqrtRms, sqrtRms] at capBound
  change _ ≤ wattsPerSquareMetre (nativeRmsCap band kineticRows fluxRows) at capBound
  rw [← capMatches] at capBound
  have phases := (matched a).trans (project_eq_phases p band fluxField)
  refine ⟨phases, lowerBound, upperBound, capBound, ?_⟩
  rw [← NavierKineticPowerSource.tolerance_wattsPerSquareMetre]
  exact NavierKineticPowerSource.classify_sound _ _ _ _ lowerBound upperBound (bound.trans capBound)
    (by norm_num [POWER_TOLERANCE_PW_M2])

end
end Navier.FreeSurfaceResponseCurl.ProjectedKineticPower
