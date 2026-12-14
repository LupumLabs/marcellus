import Navier.Stokes3Analytic.Reference.DegreeTwoPhase
import Navier.Stokes3Analytic.Reference.DegreeTwoSine
import Navier.Stokes3Analytic.Reference.FinitePressureNormal
import Navier.Stokes3Analytic.Reference.PrescribedCosines

/-! Exact denotation of the positive-mode normal fold in
`src/cartesian/stokes3/certificate/observation/row/reference_normal.rs`. -/

namespace Navier.Stokes3Analytic.Reference.DegreeTwoSignedRow

open Bilinear Pressure Trace Lattice Supplier FinitePath
open PrescribedCosines (Harmonic)
open Observation.HeatRowPhase (angle symbol)

/-- The dimensionless real patch weight at the exact original phase in radians. -/
noncomputable def patchWeight (L : Lengths) (P : Patch) (l : Mode) (theta : ℝ) : ℝ :=
  symbol L P l * Real.cos (angle L P l + theta)

/-- A listed cosine is already a full signed pair, independently of the velocity lattice. -/
noncomputable def prescribedRows (L : Lengths) (P : Patch) (harmonics : List Harmonic) : ℝ :=
  (harmonics.map fun h => (h.amplitude : ℝ) * patchWeight L P h.frequency (2 * Real.pi * (h.turns : ℝ))).sum

private theorem pressureTrace_cons (h : Harmonic) (hs : List Harmonic) (L : Lengths) (P : Patch) :
    (∑' l, patchIntegral L P l * PrescribedCosines.coefficients (h :: hs) l) =
      (patchIntegral L P h.frequency * h.amplitudeAtMode +
        patchIntegral L P (-h.frequency) * starRingEnd ℂ h.amplitudeAtMode) +
      ∑' l, patchIntegral L P l * PrescribedCosines.coefficients hs l := by
  let single (l : Mode) (c : ℂ) := fun m => if m = l then c else 0
  have one (l : Mode) (c : ℂ) : HasSum (single l c) c := by
    have off (m : Mode) (outside : m ∉ ({l} : Finset Mode)) : single l c m = 0 := by
      simp [single, Finset.notMem_singleton.mp outside]
    simpa [single] using hasSum_sum_of_ne_finset_zero off
  have finite : Summable fun l => patchIntegral L P l * PrescribedCosines.coefficients hs l :=
    (hasSum_sum_of_ne_finset_zero (s := PrescribedCosines.carrier hs) fun l outside => by
      simp [PrescribedCosines.coefficients_off_carrier hs outside]).summable
  have total := ((one h.frequency (patchIntegral L P h.frequency * h.amplitudeAtMode)).add
    (one (-h.frequency) (patchIntegral L P (-h.frequency) * starRingEnd ℂ h.amplitudeAtMode))).add
      finite.hasSum
  exact (total.congr_fun fun l => by
    change patchIntegral L P l * (h.coefficient l + PrescribedCosines.coefficients hs l) =
      (single h.frequency _ l + single (-h.frequency) _ l) +
        patchIntegral L P l * PrescribedCosines.coefficients hs l
    simp only [Harmonic.coefficient, single, mul_add]
    split_ifs <;> simp_all).tsum_eq

/-- The signed integral of all prescribed pressure rows. The amplitude of each original
cosine contributes once, including axial or coincident modes. -/
theorem prescribed_rows (L : Lengths) (P : Patch) (harmonics : List Harmonic) :
    (P.sign * ∑' l, patchIntegral L P l * PrescribedCosines.coefficients harmonics l).re =
      P.sign.re * P.area * prescribedRows L P harmonics := by
  induction harmonics with
  | nil => simp [PrescribedCosines.coefficients, prescribedRows]
  | cons h hs ih =>
    have pair_real :
        (P.sign * (patchIntegral L P h.frequency * h.amplitudeAtMode +
          patchIntegral L P (-h.frequency) * starRingEnd ℂ h.amplitudeAtMode)).re =
          P.sign.re * P.area * ((h.amplitude : ℝ) *
            patchWeight L P h.frequency (2 * Real.pi * (h.turns : ℝ))) := by
      rw [Reality.patchIntegral_neg, ← map_mul, mul_add, Complex.add_re,
        ← Reality.sign_conj P, ← map_mul, Complex.conj_re, Reality.sign_conj P]
      have term := FinitePressureNormal.phased_real_term L P h.frequency
        (2 * Real.pi * (h.turns : ℝ)) ((h.amplitude : ℝ) / 2)
      have ordered :
          P.sign * (patchIntegral L P h.frequency * h.amplitudeAtMode) =
            patchIntegral L P h.frequency * P.sign *
              (phase (2 * Real.pi * (h.turns : ℝ)) * (((h.amplitude : ℝ) / 2 : ℝ) : ℂ)) := by
        unfold Harmonic.amplitudeAtMode
        ring
      rw [ordered, term]
      unfold patchWeight
      ring
    rw [pressureTrace_cons, mul_add, Complex.add_re, pair_real, ih]
    simp only [prescribedRows, List.map_cons, List.sum_cons, mul_add]

private theorem normal_add_potential {nu : ℝ} {L : Lengths} (P : Patch) {z : Coeff}
    {f : Scalar} (finite : InX 0 L z) (first : InH 0 L z) (forcing : InS 0 L f) :
    ((Physical.physicalTrue nu L P z (pressure L z z + f)) P.axis).re =
      ((Physical.physicalTrue nu L P z (pressure L z z + 0)) P.axis).re -
        (P.sign * ∑' l, patchIntegral L P l * f l).re := by
  have pres := (pressure_estimate le_rfl finite finite).2.1
  rw [add_zero, Physical.traction_eq_physicalTrue (nu := nu) P finite first (pres.add forcing),
    Physical.traction_eq_physicalTrue (nu := nu) P finite first pres]
  have difference : traction nu L P z (pressure L z z + f) - traction nu L P z (pressure L z z) =
      pressureTraction L P f := by
    simp only [traction, add_sub_add_left_eq_sub]
    rw [pressureTraction_sub P (pres.add forcing) pres, add_sub_cancel_left]
  have normal := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => (v P.axis).re) difference
  simp only [PiLp.sub_apply, Complex.sub_re, pressureTraction, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, if_true, mul_one, Complex.neg_re] at normal
  linarith

/-- The phase-free Taylor field used by the real-amplitude fold. -/
noncomputable def plain (nu : ℝ) (L : Lengths) (t : ℝ) : Coeff :=
  PhysicalTimePolynomial.value
    (DegreeTwoTaylor.coefficients nu L (initialField fixtureK 0 PrimarySeeds.amplitudes)) t

/-- The exact Taylor field with the original initial phase. -/
noncomputable def phased (nu : ℝ) (L : Lengths) (t : ℝ) : Coeff :=
  PhysicalTimePolynomial.value (DegreeTwoTaylor.coefficients nu L PrimarySeeds.velocity) t

/-- The real recovered pressure amplitude used by the signed row. -/
noncomputable def recovered (nu : ℝ) (L : Lengths) (t : ℝ) (l : Mode) : ℝ :=
  (pressure L (plain nu L t) (plain nu L t) l).re

private theorem regular {K : IntMatrix} {U : Coeff} (determinant : K.det ≠ 0)
    (seed : OnCarrier (carrier K 1) U) (nu : ℝ) (L : Lengths) (t : ℝ) :
    OnCarrier (carrier K 3) (PhysicalTimePolynomial.value (DegreeTwoTaylor.coefficients nu L U) t) := by
  rw [PhysicalTimePolynomial.value_eq]
  exact Residual.polynomial_onCarrier (DegreeTwoTaylor.coefficients_catalogue determinant seed nu L) t

private theorem phased_real (nu : ℝ) (L : Lengths) (t : ℝ) : IsReal (phased nu L t) := by
  have hc := DegreeTwoTaylor.coefficients_real PrimarySeeds.velocity_onCarrier PrimarySeeds.velocity_real nu L
  have scale {z : Coeff} (hz : IsReal z) (r : ℝ) : IsReal (r • z) := by
    intro l i
    simp only [Pi.smul_apply, PiLp.smul_apply, Complex.real_smul, hz l i, map_mul, Complex.conj_ofReal]
  rw [phased, PhysicalTimePolynomial.value_eq, Residual.polynomial_four]
  exact Local.IsReal.add (Local.IsReal.add (Local.IsReal.add (hc 0) (scale (hc 1) t))
    (scale (hc 2) (t ^ 2))) (scale (hc 3) (t ^ 3))

private theorem determinant : fixtureK.det ≠ 0 := by rw [fixtureK_det]; norm_num

private theorem pressure_eq_real_sum (nu : ℝ) (t : ℝ) (l : Mode) :
    pressure fixtureLengths (plain nu fixtureLengths t) (plain nu fixtureLengths t) l =
      let z := plain nu fixtureLengths t
      let w := EnergyBasis.wave EnergyBasis.fixtureScale l
      (((∑ m ∈ carrier fixtureK 3,
        (∑ i, (w i : ℝ) * DegreeTwoSine.amplitude z (l - m) i) *
          (∑ i, (w i : ℝ) * DegreeTwoSine.amplitude z m i)) /
        (EnergyBasis.normSq w : ℝ) : ℝ) : ℂ) := by
  let z := plain nu fixtureLengths t
  have finite : OnCarrier (carrier fixtureK 3) z :=
    regular determinant (initialField_onCarrier le_rfl fixtureK 0 PrimarySeeds.amplitudes)
      nu fixtureLengths t
  have b (m : Mode) : z m = (-Complex.I) • Residual.complexVector (DegreeTwoSine.amplitude z m) := by
    unfold z plain
    rw [PhysicalTimePolynomial.value_eq]
    exact DegreeTwoSine.polynomial_eq_sine fixtureK PrimarySeeds.amplitudes nu fixtureLengths t m
  have sine (m : Mode) (i : Fin 3) : z m i = Complex.I * ((-DegreeTwoSine.amplitude z m i : ℝ) : ℂ) := by
    rw [congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v i) (b m)]
    change -Complex.I * (DegreeTwoSine.amplitude z m i : ℂ) = _
    rw [Complex.ofReal_neg, mul_neg, neg_mul]
  have exact_pressure := FinitePressureNormal.pressure_eq_integer_wave_sum EnergyBasis.fixture_scaled
    finite (fun m i => -DegreeTwoSine.amplitude z m i) sine l
  change pressure fixtureLengths z z l = _
  rw [exact_pressure]
  simp only [mul_neg, Finset.sum_neg_distrib, neg_mul, neg_neg]
  rfl

/-- The pressure amplitude is the full ordered integer-wave sum. Both factors use the
same output wavevector and the divisor is its squared length, as in the native row.
Changing the pure sine convention from `i` to `-i` leaves this quadratic product unchanged. -/
theorem recovered_eq_sum (nu : ℝ) (t : ℝ) (l : Mode) :
    recovered nu fixtureLengths t l =
      let z := plain nu fixtureLengths t
      let w := EnergyBasis.wave EnergyBasis.fixtureScale l
      (∑ m ∈ carrier fixtureK 3,
        (∑ i, (w i : ℝ) * DegreeTwoSine.amplitude z (l - m) i) *
          (∑ i, (w i : ℝ) * DegreeTwoSine.amplitude z m i)) /
        (EnergyBasis.normSq w : ℝ) := by
  unfold recovered
  rw [pressure_eq_real_sum, Complex.ofReal_re]

/-- The two phase-free normal amplitudes combine before any patch weighting. -/
noncomputable def stressAmplitude (nu : ℝ) (L : Lengths) (P : Patch) (t : ℝ) (l : Mode) : ℝ :=
  2 * nu * kappa L l P.axis * DegreeTwoSine.amplitude (plain nu L t) l P.axis - recovered nu L t l

private theorem opposite (K : IntMatrix) (N : ℕ) :
    (positiveCarrier K N).image Neg.neg = negativeCarrier K N := by
  unfold positiveCarrier negativeCarrier
  rw [Finset.image_image]
  rfl

private theorem covers (K : IntMatrix) (N : ℕ) :
    carrier K N ∪ Residual.sumCarrier (carrier K N) (carrier K N) ∪ (∅ : Finset Mode) ⊆
      insert 0 (positiveCarrier K (2 * N) ∪ (positiveCarrier K (2 * N)).image Neg.neg) := by
  rw [Finset.union_empty, opposite]
  intro l inside
  by_cases zero : l = 0
  · simp [zero]
  · apply Finset.mem_insert_of_mem
    exact residual_carrier_subset K N (Finset.mem_erase.mpr ⟨zero, inside⟩)

/-- The finite signed fold used to enclose the fixture proposal. -/
noncomputable def normalFold (nu t : ℝ) (P : Patch) : ℝ :=
  P.sign.re * P.area * (2 * (∑ m : Index 6,
    patchWeight fixtureLengths P (frequency fixtureK m.val)
      (Residual.phaseAngle (fun i => (PrimarySeeds.turns i : ℝ)) m.val) *
    stressAmplitude nu fixtureLengths P t (frequency fixtureK m.val)) -
    prescribedRows fixtureLengths P PrescribedCosines.fixtureModes)

set_option maxRecDepth 1024 in
set_option maxHeartbeats 800000 in
/-- The exact row on any oriented patch of the fixture torus. The 188 positive order-six
outputs each carry twice their real velocity/recovered-pressure contribution. Each original
prescribed cosine contributes once with its own phase and pressure sign. -/
theorem physical_normal_eq_fold (nu : ℝ) (t : ℝ) (P : Patch) :
    ((Physical.physicalTrue nu fixtureLengths P (phased nu fixtureLengths t)
      (pressure fixtureLengths (phased nu fixtureLengths t) (phased nu fixtureLengths t) +
        PrescribedCosines.fixturePressure)) P.axis).re = normalFold nu t P := by
  unfold normalFold
  let L := fixtureLengths
  let S := carrier fixtureK 3
  let R := positiveCarrier fixtureK 6
  let z := phased nu L t
  let p := plain nu L t
  let φ : Fin 3 → ℝ := fun i => (PrimarySeeds.turns i : ℝ)
  have finite : OnCarrier S z := regular determinant PrimarySeeds.velocity_onCarrier nu L t
  have disjoint : Disjoint R (R.image Neg.neg) := by
    change Disjoint (positiveCarrier fixtureK 6) ((positiveCarrier fixtureK 6).image Neg.neg)
    rw [opposite]
    exact carrier_disjoint determinant
  have reduced := FinitePressureNormal.physical_normal_eq_twice (S := S) (F := ∅) (R := R) (z := z)
    (f := 0) finite (fun _ _ => rfl) (phased_real nu L t) (by intro l; simp)
    disjoint (covers fixtureK 3) nu L P
  have correction := prescribed_rows L P PrescribedCosines.fixtureModes
  change ((Physical.physicalTrue nu L P z (pressure L z z + PrescribedCosines.fixturePressure)) P.axis).re = _
  rw [normal_add_potential P (inX finite 0 L) (inH finite 0 L) PrescribedCosines.fixturePressure_inS, reduced]
  simp only [Pi.zero_apply, mul_zero, Complex.zero_re, neg_zero, zero_add, sub_zero]
  change _ - (P.sign * ∑' l, patchIntegral L P l *
    PrescribedCosines.coefficients PrescribedCosines.fixtureModes l).re = _
  rw [correction]
  let term (l : Mode) : ℝ :=
    (patchIntegral L P l * P.sign * (2 * (nu : ℂ) * Complex.I *
      (kappa L l P.axis : ℂ) * z l P.axis - pressure L z z l)).re
  have row (m : Mode) :
      term (frequency fixtureK m) = P.sign.re * P.area *
        (patchWeight L P (frequency fixtureK m) (Residual.phaseAngle φ m) *
          stressAmplitude nu L P t (frequency fixtureK m)) := by
    let l := frequency fixtureK m
    let θ := Residual.phaseAngle φ m
    let b := DegreeTwoSine.amplitude p l P.axis
    have common : PhaseTransfer.HasPhase fixtureK φ p z :=
      DegreeTwoPhase.value_hasPhase
        (DegreeTwoPhase.coefficients_of_initial_hasPhase determinant PrimarySeeds.turns
          PrimarySeeds.amplitudes nu L) t
    have seed_amplitude : p l = (-Complex.I) • Residual.complexVector (DegreeTwoSine.amplitude p l) := by
      unfold p plain
      rw [PhysicalTimePolynomial.value_eq]
      exact DegreeTwoSine.polynomial_eq_sine fixtureK PrimarySeeds.amplitudes nu L t l
    have velocity : z l P.axis = phase θ * (Complex.I * ((-b : ℝ) : ℂ)) := by
      have v := common m
      change z l = Residual.phase φ m • p l at v
      rw [v, seed_amplitude]
      simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_neg, mul_neg, neg_mul]
      rfl
    have pressure_phase := DegreeTwoPhase.pressure_of_initial_hasPhase determinant
      PrimarySeeds.turns PrimarySeeds.amplitudes nu L t m
    change pressure L z z l = Residual.phase φ m * pressure L p p l at pressure_phase
    have real_pressure : pressure L p p l = (recovered nu L t l : ℂ) := by
      unfold recovered
      change pressure L p p l = ((pressure L p p l).re : ℂ)
      rw [show pressure L p p l = _ from pressure_eq_real_sum nu t l, Complex.ofReal_re]
    have pressure_value : pressure L z z l = phase θ * (recovered nu L t l : ℂ) :=
      pressure_phase.trans (congrArg (Residual.phase φ m * ·) real_pressure)
    change (patchIntegral L P l * P.sign * (2 * (nu : ℂ) * Complex.I *
      (kappa L l P.axis : ℂ) * z l P.axis - pressure L z z l)).re = _
    rw [velocity, pressure_value, ← sub_zero
      (2 * (nu : ℂ) * Complex.I * (kappa L l P.axis : ℂ) *
        (phase θ * (Complex.I * ((-b : ℝ) : ℂ))) - phase θ * (recovered nu L t l : ℂ)),
      FinitePressureNormal.phased_stress_term]
    change P.sign.re * P.area * symbol L P l * (-2 * nu * kappa L l P.axis * (-b) - recovered nu L t l) *
      Real.cos (angle L P l + θ) - (patchIntegral L P l * P.sign * 0).re =
      P.sign.re * P.area * (patchWeight L P l θ * stressAmplitude nu L P t l)
    simp only [patchWeight, stressAmplitude, b, p, mul_zero, Complex.zero_re, sub_zero]
    ring
  have sum_rows :
      (∑ l ∈ R, term l) = P.sign.re * P.area * ∑ m : Index 6,
        patchWeight L P (frequency fixtureK m.val) (Residual.phaseAngle φ m.val) *
          stressAmplitude nu L P t (frequency fixtureK m.val) := by
    unfold R positiveCarrier
    rw [Finset.sum_image (fun m _ n _ equal => index_frequency_injective determinant equal), Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => row m.val
  change 2 * (∑ l ∈ R, term l) - P.sign.re * P.area * prescribedRows L P PrescribedCosines.fixtureModes = _
  rw [sum_rows]
  ring

end Navier.Stokes3Analytic.Reference.DegreeTwoSignedRow

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoSignedRow.prescribed_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoSignedRow.prescribed_rows

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoSignedRow.recovered_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoSignedRow.recovered_eq_sum

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoSignedRow.physical_normal_eq_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoSignedRow.physical_normal_eq_fold
