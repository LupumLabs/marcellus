import Navier.Stokes3Analytic.Momentum
import Navier.Stokes3Analytic.Reality
import Navier.Stokes3Analytic.Reference.PrimarySeeds

/-! The prescribed pressure potential from a list of exact cosine rows. The signed amplitude
and positive turn phase follow `TerminalMode3` and `AxisPressure3` in
`src/cartesian/stokes3/certificate/problem.rs`. -/

namespace Navier.Stokes3Analytic.Reference.PrescribedCosines

open Pressure Physical Trace

/-- One cosine with an integer physical mode, a signed amplitude and a phase in turns. -/
structure Harmonic where
  frequency : Mode
  amplitude : ℚ
  turns : ℚ

/-- The coefficient supplied by the positive exponential of a cosine. -/
noncomputable def Harmonic.amplitudeAtMode (h : Harmonic) : ℂ :=
  (((h.amplitude : ℝ) / 2 : ℝ) : ℂ) * phase (2 * Real.pi * (h.turns : ℝ))

/-- Both exponential terms, including both occurrences if the frequency is zero. -/
noncomputable def Harmonic.coefficient (h : Harmonic) (l : Mode) : ℂ :=
  (if l = h.frequency then h.amplitudeAtMode else 0) +
    (if l = -h.frequency then starRingEnd ℂ h.amplitudeAtMode else 0)

theorem Harmonic.coefficient_at_frequency (h : Harmonic) (nonzero : h.frequency ≠ 0) :
    h.coefficient h.frequency = h.amplitudeAtMode ∧
      h.coefficient (-h.frequency) = starRingEnd ℂ h.amplitudeAtMode := by
  have distinct : h.frequency ≠ -h.frequency := by
    intro equal
    apply nonzero
    funext i
    have at_i := congrFun equal i
    change h.frequency i = -(h.frequency i) at at_i
    change h.frequency i = 0
    omega
  simp [Harmonic.coefficient, distinct, Ne.symm distinct]

/-- Sum every listed row at the requested frequency. Repeated modes retain their multiplicity. -/
noncomputable def coefficients (harmonics : List Harmonic) : Scalar :=
  fun l => (harmonics.map (fun h => h.coefficient l)).sum

/-- The complete coefficient includes all rows at either sign of the requested frequency. -/
theorem coefficients_apply (harmonics : List Harmonic) (l : Mode) :
    coefficients harmonics l =
      (harmonics.map fun h =>
        (if l = h.frequency then h.amplitudeAtMode else 0) +
          (if l = -h.frequency then starRingEnd ℂ h.amplitudeAtMode else 0)).sum := rfl

/-- A finite cover of the frequencies from all rows and both signs. -/
def carrier : List Harmonic → Finset Mode
  | [] => ∅
  | h :: hs => insert h.frequency (insert (-h.frequency) (carrier hs))

theorem coefficients_off_carrier (harmonics : List Harmonic) {l : Mode}
    (outside : l ∉ carrier harmonics) : coefficients harmonics l = 0 := by
  induction harmonics with
  | nil => rfl
  | cons h hs ih =>
    simp only [carrier, Finset.mem_insert, not_or] at outside
    change h.coefficient l + coefficients hs l = 0
    rw [ih outside.2.2]
    simp [Harmonic.coefficient, outside.1, outside.2.1]

theorem coefficients_real (harmonics : List Harmonic) : Reality.IsRealScalar (coefficients harmonics) := by
  intro l
  induction harmonics with
  | nil => simp [coefficients]
  | cons h hs ih =>
    change h.coefficient (-l) + coefficients hs (-l) =
      starRingEnd ℂ (h.coefficient l + coefficients hs l)
    rw [ih, map_add]
    congr 1
    simp only [Harmonic.coefficient, neg_eq_iff_eq_neg, neg_neg, map_add]
    split_ifs <;> simp [add_comm]

/-- All admitted nonzero frequencies give exactly the zero-mean pressure representative. -/
theorem coefficients_zero (harmonics : List Harmonic) (nonzero : ∀ h ∈ harmonics, h.frequency ≠ 0) :
    coefficients harmonics 0 = 0 := by
  induction harmonics with
  | nil => rfl
  | cons h hs ih =>
    have nz := nonzero h List.mem_cons_self
    have tail := ih (fun m hm => nonzero m (List.mem_cons_of_mem h hm))
    change h.coefficient 0 + coefficients hs 0 = 0
    have not_pos : (0 : Mode) ≠ h.frequency := Ne.symm nz
    have not_neg : (0 : Mode) ≠ -h.frequency := Ne.symm (neg_ne_zero.mpr nz)
    simp only [Harmonic.coefficient, if_neg not_pos, if_neg not_neg, tail, add_zero]

theorem coefficients_inS (harmonics : List Harmonic) (ρ : ℝ) (L : Lengths) :
    InS ρ L (coefficients harmonics) :=
  (hasSum_sum_of_ne_finset_zero (s := carrier harmonics) fun l outside => by
    simp [coefficients_off_carrier harmonics outside]).summable

/-- The actual gradient coefficient inherits the same finite carrier. -/
theorem gradCoeff_onCarrier (harmonics : List Harmonic) (L : Lengths) :
    FinitePath.OnCarrier (carrier harmonics) (Momentum.gradCoeff L (coefficients harmonics)) := by
  intro l outside
  simp [Momentum.gradCoeff, coefficients_off_carrier harmonics outside]

theorem gradCoeff_inX (harmonics : List Harmonic) (ρ : ℝ) (L : Lengths) :
    InX ρ L (Momentum.gradCoeff L (coefficients harmonics)) :=
  FinitePath.inX (gradCoeff_onCarrier harmonics L) ρ L

private theorem pressureField_cons (h : Harmonic) (hs : List Harmonic) (L : Lengths) (x : Fin 3 → ℝ) :
    pressureField L (coefficients (h :: hs)) x =
      (wave L h.frequency x * h.amplitudeAtMode +
        wave L (-h.frequency) x * starRingEnd ℂ h.amplitudeAtMode) +
      pressureField L (coefficients hs) x := by
  let single (l : Mode) (c : ℂ) := fun m => if m = l then c else 0
  have one (l : Mode) (c : ℂ) : HasSum (single l c) c := by
    have off (m : Mode) (outside : m ∉ ({l} : Finset Mode)) : single l c m = 0 := by
      simp [single, Finset.notMem_singleton.mp outside]
    simpa [single] using hasSum_sum_of_ne_finset_zero off
  have total := ((one h.frequency (wave L h.frequency x * h.amplitudeAtMode)).add
    (one (-h.frequency) (wave L (-h.frequency) x * starRingEnd ℂ h.amplitudeAtMode))).add
      (pressureField_hasSum (coefficients_inS hs 0 L) x)
  exact (total.congr_fun fun l => by
    change wave L l x * (h.coefficient l + coefficients hs l) =
      (single h.frequency _ l + single (-h.frequency) _ l) + wave L l x * coefficients hs l
    simp only [Harmonic.coefficient, single, mul_add]
    split_ifs <;> simp_all).tsum_eq

/-- The reconstruction uses the physical `kappa · x` and the original positive turn phase.
The input amplitude is the coefficient of the full cosine in physical space. -/
theorem pressureField_eq_cosines (harmonics : List Harmonic) (L : Lengths) (x : Fin 3 → ℝ) :
    (pressureField L (coefficients harmonics) x).re =
      (harmonics.map fun h => (h.amplitude : ℝ) *
        Real.cos (pairing L h.frequency x + 2 * Real.pi * (h.turns : ℝ))).sum := by
  induction harmonics with
  | nil => simp [coefficients, pressureField]
  | cons h hs ih =>
    rw [pressureField_cons, Reality.wave_neg, ← map_mul, Complex.add_re, Complex.add_re,
      Complex.conj_re, ih, List.map_cons, List.sum_cons]
    have exponential : wave L h.frequency x * h.amplitudeAtMode =
        (((h.amplitude : ℝ) / 2 : ℝ) : ℂ) *
          phase (pairing L h.frequency x + 2 * Real.pi * (h.turns : ℝ)) := by
      rw [wave, Harmonic.amplitudeAtMode, Physical.phase_add]
      ring
    rw [exponential, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      phase, Complex.exp_ofReal_mul_I_re]
    ring

open Lattice Supplier

/-- The original three mixed and three axial cosine rows. The pairs of words match
`tests/stokes3/patch_traction_oracle.rs` and the exact factory in
`tests/stokes3/terminal_verdict.rs`. -/
def fixtureModes : List Harmonic :=
  [⟨frequency fixtureK (unit 0), 1 / 10, PrimarySeeds.turns 0⟩,
   ⟨frequency fixtureK (unit 1), -7 / 100, PrimarySeeds.turns 1⟩,
   ⟨frequency fixtureK (unit 2), 1 / 25, PrimarySeeds.turns 2⟩,
   ⟨unit 0, 2 / 25, 1 / 13⟩,
   ⟨unit 1, 3 / 50, 2 / 17⟩,
   ⟨unit 2, -1 / 20, 3 / 19⟩]

/-- The baseline potential that enters total pressure with the recovered quadratic term. -/
noncomputable def fixturePressure : Scalar := coefficients fixtureModes

private theorem fixture_nonzero : ∀ h ∈ fixtureModes, h.frequency ≠ 0 := by
  have determinant : fixtureK.det ≠ 0 := by rw [fixtureK_det]; norm_num
  have mixed (j : Fin 3) : frequency fixtureK (unit j) ≠ 0 :=
    index_frequency_nonzero determinant (unitIndex (N := 1) le_rfl j)
  have axial (j : Fin 3) : unit j ≠ 0 := positive_nonzero (unit_positive j)
  intro h hh
  simp only [fixtureModes, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact mixed _ | exact axial _

theorem fixturePressure_zero : fixturePressure 0 = 0 :=
  coefficients_zero fixtureModes fixture_nonzero

theorem fixturePressure_real : Reality.IsRealScalar fixturePressure := coefficients_real fixtureModes

theorem fixturePressure_inS : InS 0 fixtureLengths fixturePressure :=
  coefficients_inS fixtureModes 0 fixtureLengths

theorem fixturePressure_gradient_inX : InX 0 fixtureLengths (Momentum.gradCoeff fixtureLengths fixturePressure) :=
  gradCoeff_inX fixtureModes 0 fixtureLengths

end Navier.Stokes3Analytic.Reference.PrescribedCosines

/-- info: 'Navier.Stokes3Analytic.Reference.PrescribedCosines.Harmonic.coefficient_at_frequency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.PrescribedCosines.Harmonic.coefficient_at_frequency

/-- info: 'Navier.Stokes3Analytic.Reference.PrescribedCosines.coefficients_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.PrescribedCosines.coefficients_real

/-- info: 'Navier.Stokes3Analytic.Reference.PrescribedCosines.pressureField_eq_cosines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.PrescribedCosines.pressureField_eq_cosines

/-- info: 'Navier.Stokes3Analytic.Reference.PrescribedCosines.fixturePressure_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.PrescribedCosines.fixturePressure_zero

/-- info: 'Navier.Stokes3Analytic.Reference.PrescribedCosines.fixturePressure_gradient_inX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.PrescribedCosines.fixturePressure_gradient_inX
