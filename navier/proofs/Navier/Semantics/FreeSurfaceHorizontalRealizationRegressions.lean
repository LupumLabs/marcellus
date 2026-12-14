import Navier.Semantics.FreeSurfaceHorizontalRealization
import Navier.Semantics.FreeSurfaceModeFamilyRegressions

/-! Signed quadratures, spatial derivatives, and finite real sign-pair controls. -/

namespace Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions

open MeasureTheory FreeSurfacePhysical FreeSurfaceCellCertificate FreeSurfaceModeFamily
  FreeSurfaceModeFamilyRegressions FreeSurfaceHorizontalRealization
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def signedPhases : PhaseVector := WithLp.toLp 2 ![(1 : ℝ), -1]

def cosinePhase : PhaseVector := WithLp.toLp 2 ![(1 : ℝ), 0]

def nominalPoint : Point := ⟨⟨1, 1, 1, 1, 1⟩, by
  constructor <;> norm_num⟩

def doubleY : Frequency := ⟨![0, 2], by
  intro zero
  have second := congrFun zero 1
  norm_num at second⟩

def fourFrequencies : Fin 4 → Frequency := ![unitX, unitY, doubleX, doubleY]

def fourModeBand : Band (Fin 4) where
  frequency := fourFrequencies
  distinct := by decide
  noOpposite := by decide

def twoDirectionBand : Band (Fin 2) where
  frequency := ![unitX, unitY]
  distinct := by decide
  noOpposite := by decide

theorem signed_phases_have_joint_norm_two : ‖signedPhases‖ ^ 2 = 2 := by
  norm_num [signedPhases, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

theorem signed_quadratures_and_derivative_sign :
    height unitX.wavevector signedPhases 0 = Real.sqrt 2 ∧
      height unitX.wavevector signedPhases ![Real.pi / 2, 0] = -Real.sqrt 2 ∧
      HasDerivAt (fun s : ℝ => height unitX.wavevector signedPhases (0 + s • ![1, 0]))
        (-Real.sqrt 2) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [height_apply, signedPhases, angle, unitX]
  · norm_num [height_apply, signedPhases, angle, unitX]
  · simpa [FreeSurfaceHorizontalRealization.slope, signedPhases, directionFactor, angle, unitX] using
      height_hasDerivAt unitX.wavevector signedPhases ![1, 0] 0

theorem doubled_frequency_doubles_signed_derivative :
    slope doubleX.wavevector signedPhases ![1, 0] 0 = -(2 * Real.sqrt 2) ∧
      slope doubleY.wavevector signedPhases ![0, 1] 0 = -(2 * Real.sqrt 2) := by
  constructor <;> norm_num [FreeSurfaceHorizontalRealization.slope, signedPhases,
    directionFactor, angle, doubleX, doubleY] <;> ring

theorem transverse_directions_have_zero_slope (a : PhaseVector) (x : Horizontal) :
    slope unitX.wavevector a ![0, 1] x = 0 ∧
      slope unitY.wavevector a ![1, 0] x = 0 ∧
      slope doubleX.wavevector a ![0, 1] x = 0 ∧
      slope doubleY.wavevector a ![1, 0] x = 0 := by
  simp [FreeSurfaceHorizontalRealization.slope, directionFactor, angle, unitX, unitY, doubleX, doubleY]

theorem both_coordinate_periods_preserve_signed_height (x : Horizontal) :
    height diagonal.wavevector signedPhases (x + period • Pi.single 0 1) =
      height diagonal.wavevector signedPhases x ∧
    height diagonal.wavevector signedPhases (x + period • Pi.single 1 1) =
      height diagonal.wavevector signedPhases x :=
  ⟨height_periodic _ _ _ 0, height_periodic _ _ _ 1⟩

theorem two_directions_two_magnitudes_have_correct_weights (p : Point) :
    restoringWeight p (fourModeBand.frequency 0) = p.1.density * p.1.gravity + p.1.surfaceTension ∧
      restoringWeight p (fourModeBand.frequency 1) = p.1.density * p.1.gravity + p.1.surfaceTension ∧
      restoringWeight p (fourModeBand.frequency 2) = p.1.density * p.1.gravity + 4 * p.1.surfaceTension ∧
      restoringWeight p (fourModeBand.frequency 3) = p.1.density * p.1.gravity + 4 * p.1.surfaceTension := by
  simp [restoringWeight, waveNumber_sq, waveSquare, fourModeBand, fourFrequencies,
    unitX, unitY, doubleX, doubleY]
  ring

theorem signed_band_mean_square_and_spatial_energy :
    patchMean (fun x => bandHeight fourModeBand (fun _ => signedPhases) x ^ 2) = 8 ∧
      patchMean (fun x => bandSlope fourModeBand (fun _ => signedPhases) ![1, 0] x ^ 2) = 10 ∧
      patchMean (fun x => bandSlope fourModeBand (fun _ => signedPhases) ![0, 1] x ^ 2) = 10 ∧
      surfaceEnergy fourModeBand nominalPoint (fun _ => signedPhases) = 28 := by
  rw [bandHeight_mean_square, bandSlope_mean_square, bandSlope_mean_square]
  norm_num [surfaceEnergy, fourModeBand, fourFrequencies, signedPhases, nominalPoint,
    directionFactor, angle, restoringWeight, waveNumber_sq, waveSquare,
    unitX, unitY, doubleX, doubleY, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]

theorem signed_band_surface_energy_uses_both_spatial_derivatives (p : Point) :
    surfaceEnergy fourModeBand p (fun _ => signedPhases) =
      8 * (p.1.density * p.1.gravity) + 20 * p.1.surfaceTension := by
  rw [surfaceEnergy_physical]
  rw [signed_band_mean_square_and_spatial_energy.1,
    signed_band_mean_square_and_spatial_energy.2.1,
    signed_band_mean_square_and_spatial_energy.2.2.1]
  ring

theorem zero_frequency_cannot_enter_band {ι : Type*} (band : Band ι) (i : ι) :
    (band.frequency i).wavevector ≠ 0 := (band.frequency i).nonzero

theorem duplicate_labels_cannot_form_band :
    ¬∃ band : Band (Fin 2), (band.frequency 0).wavevector = unitX.wavevector ∧
      (band.frequency 1).wavevector = unitX.wavevector := by
  rintro ⟨band, first, second⟩
  have same := band.distinct (first.trans second.symm)
  norm_num at same

theorem opposite_labels_cannot_form_band :
    ¬∃ band : Band (Fin 2), (band.frequency 0).wavevector = unitX.wavevector ∧
      (band.frequency 1).wavevector = -unitX.wavevector := by
  rintro ⟨band, first, second⟩
  apply band.noOpposite 0 1
  rw [first, second, neg_neg]

theorem opposite_sign_pair_is_not_an_independent_mode :
    patchMean (fun x => height unitX.wavevector signedPhases x *
      height (-unitX.wavevector) (WithLp.toLp 2 ![(1 : ℝ), 1]) x) = 2 := by
  have distinct : unitX.wavevector ≠ -unitX.wavevector := by decide
  rw [patchMean_height_product, if_neg distinct, neg_neg, if_pos rfl]
  norm_num [signedPhases]

-- PublicBoundaryGuards

universe u v

section PublicStatementGuards

example : Type :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.Horizontal

example : Type :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.Wavevector

example : ℝ :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.period

example : 0 < period :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.period_pos

example : ∀ (_ : Wavevector) (_ : Horizontal),
    ℝ :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.angle

example : ∀ (_ : Wavevector) (_ : Horizontal),
    ℝ :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.directionFactor

example : ∀ (_ : Wavevector) (_ : Horizontal),
    PhaseVector :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.quadrature

example : ∀ (_ : Wavevector) (_ : PhaseVector) (_ : Horizontal),
    ℝ :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.height

example : ∀ (_ : Wavevector) (_ : PhaseVector) (_ _ : Horizontal),
    ℝ :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.slope

example : ∀ (k : Wavevector) (a : PhaseVector) (x : Horizontal),
    height k a x = Real.sqrt 2 *
      (a 0 * Real.cos (angle k x) + a 1 * Real.sin (angle k x)) :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.height_apply

example : ∀ (k : Wavevector) (x : Horizontal),
    ‖quadrature k x‖ = Real.sqrt 2 :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.quadrature_norm

example : ∀ (k : Wavevector) (a : PhaseVector) (x : Horizontal),
    |height k a x| ≤ Real.sqrt 2 * ‖a‖ :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.height_bound

example : ∀ (_ : PhaseVector),
    PhaseVector :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.rotate

example : ∀ (a : PhaseVector),
    ‖rotate a‖ = ‖a‖ :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.rotate_norm

example : ∀ (k : Wavevector) (a : PhaseVector) (d x : Horizontal),
    slope k a d x = directionFactor k d * height k (rotate a) x :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.slope_eq_height

example : ∀ (k : Wavevector) (a : PhaseVector) (d x : Horizontal),
    |slope k a d x| ≤ Real.sqrt 2 * |directionFactor k d| * ‖a‖ :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.slope_bound

example : ∀ (k : Wavevector) (a : PhaseVector) (d x : Horizontal),
    HasDerivAt (fun s : ℝ => height k a (x + s • d)) (slope k a d x) 0 :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.height_hasDerivAt

example : ∀ (k : Wavevector) (a : PhaseVector) (x : Horizontal) (i : Fin 2),
    height k a (x + period • Pi.single i 1) = height k a x :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.height_periodic

example : ∀ (_ : Horizontal → ℝ),
    ℝ :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.patchMean

example : ∀ {f g : Horizontal → ℝ} (_ : Continuous f) (_ : Continuous g),
    patchMean (f + g) = patchMean f + patchMean g :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.patchMean_add

example : ∀ (c : ℝ) (f : Horizontal → ℝ),
    patchMean (c • f) = c * patchMean f :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.patchMean_smul

example : ∀ (c : ℝ),
    patchMean (fun _ => c) = c :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.patchMean_const

example : ∀ (k : Wavevector),
    patchMean (fun x => Real.cos (angle k x)) = if k = 0 then 1 else 0 :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.patchMean_cos

example : ∀ (k : Wavevector),
    patchMean (fun x => Real.sin (angle k x)) = 0 :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.patchMean_sin

example : ∀ (k l : Wavevector) (x : Horizontal),
    angle (k + l) x = angle k x + angle l x :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.angle_add

example : ∀ (k l : Wavevector) (x : Horizontal),
    angle (k - l) x = angle k x - angle l x :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.angle_sub

example : ∀ (k : Wavevector) (a : PhaseVector),
    Continuous (height k a) :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.height_continuous

example : ∀ (k : Wavevector) (a : PhaseVector) (d : Horizontal),
    Continuous (slope k a d) :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.slope_continuous

example : ∀ (k l : Wavevector) (a b : PhaseVector) (x : Horizontal),
    height k a x * height l b x =
      (a 0 * b 0 + a 1 * b 1) * Real.cos (angle (k - l) x) +
      (a 0 * b 0 - a 1 * b 1) * Real.cos (angle (k + l) x) +
      (a 1 * b 0 + a 0 * b 1) * Real.sin (angle (k + l) x) +
      (a 1 * b 0 - a 0 * b 1) * Real.sin (angle (k - l) x) :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.height_product

example : ∀ (k l : Wavevector) (a b : PhaseVector),
    patchMean (fun x => height k a x * height l b x) =
      (if k = l then inner ℝ a b else 0) +
      (if k = -l then a 0 * b 0 - a 1 * b 1 else 0) :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.patchMean_height_product

example : Type u → Type u :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.Band

example : ∀ {ι : Type*} [Fintype ι] (_ : Band ι) (_ : ι → PhaseVector) (_ : Horizontal),
    ℝ :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.bandHeight

example : ∀ {ι : Type*} [Fintype ι] (_ : Band ι) (_ : ι → PhaseVector) (_ _ : Horizontal),
    ℝ :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.bandSlope

example : ∀ {ι : Type*} [Fintype ι] (_ : Band ι) (_ : Point) (_ : ι → PhaseVector),
    ℝ :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.surfaceEnergy

example : ∀ {ι : Type*} [Fintype ι] (band : Band ι) (a : ι → PhaseVector),
    Continuous (bandHeight band a) :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.bandHeight_continuous

example : ∀ {ι : Type*} [Fintype ι] (band : Band ι) (a : ι → PhaseVector) (d : Horizontal),
    Continuous (bandSlope band a d) :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.bandSlope_continuous

example : ∀ {ι : Type*} [Fintype ι] (band : Band ι) (a : ι → PhaseVector) (d x : Horizontal),
    HasDerivAt (fun s : ℝ => bandHeight band a (x + s • d)) (bandSlope band a d x) 0 :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.bandHeight_hasDerivAt

example : ∀ {ι : Type*} [Fintype ι] (f : ι → Horizontal → ℝ) (_ : ∀ i, Continuous (f i)),
    patchMean (fun x => ∑ i, f i x) = ∑ i, patchMean (f i) :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.patchMean_sum

example : ∀ {ι : Type*} [Fintype ι] (band : Band ι) (a b : ι → PhaseVector),
    patchMean (fun x => bandHeight band a x * bandHeight band b x) = ∑ i, inner ℝ (a i) (b i) :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.bandHeight_inner

example : ∀ {ι : Type*} [Fintype ι] (band : Band ι) (a : ι → PhaseVector),
    patchMean (fun x => bandHeight band a x ^ 2) = ∑ i, ‖a i‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.bandHeight_mean_square

example : ∀ {ι : Type*} (_ : Band ι) (_ : ι → PhaseVector) (_ : Horizontal) (_ : ι),
    PhaseVector :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.slopeCoefficients

example : ∀ {ι : Type*} [Fintype ι] (band : Band ι) (a : ι → PhaseVector) (d : Horizontal),
    bandSlope band a d = bandHeight band (slopeCoefficients band a d) :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.bandSlope_eq_height

example : ∀ {ι : Type*} [Fintype ι] (band : Band ι) (a : ι → PhaseVector) (d : Horizontal),
    patchMean (fun x => bandSlope band a d x ^ 2) =
      ∑ i, directionFactor (band.frequency i).wavevector d ^ 2 * ‖a i‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.bandSlope_mean_square

example : ∀ {ι : Type*} [Fintype ι] (band : Band ι) (p : Point) (a : ι → PhaseVector),
    surfaceEnergy band p a =
      p.1.density * p.1.gravity * patchMean (fun x => bandHeight band a x ^ 2) +
      p.1.surfaceTension * (patchMean (fun x => bandSlope band a ![1, 0] x ^ 2) +
        patchMean (fun x => bandSlope band a ![0, 1] x ^ 2)) :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.surfaceEnergy_physical

example : PhaseVector :=
  @Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.signedPhases

example : PhaseVector :=
  @Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.cosinePhase

example : Point :=
  @Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.nominalPoint

example : Frequency :=
  @Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.doubleY

example : Fin 4 → Frequency :=
  @Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.fourFrequencies

example : Band (Fin 4) :=
  @Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.fourModeBand

example : Band (Fin 2) :=
  @Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.twoDirectionBand

example : ‖signedPhases‖ ^ 2 = 2 :=
  @Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.signed_phases_have_joint_norm_two

example : height unitX.wavevector signedPhases 0 = Real.sqrt 2 ∧
      height unitX.wavevector signedPhases ![Real.pi / 2, 0] = -Real.sqrt 2 ∧
      HasDerivAt (fun s : ℝ => height unitX.wavevector signedPhases (0 + s • ![1, 0]))
        (-Real.sqrt 2) 0 :=
  @Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.signed_quadratures_and_derivative_sign

example : slope doubleX.wavevector signedPhases ![1, 0] 0 = -(2 * Real.sqrt 2) ∧
      slope doubleY.wavevector signedPhases ![0, 1] 0 = -(2 * Real.sqrt 2) :=
  @Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.doubled_frequency_doubles_signed_derivative

example : ∀ (a : PhaseVector) (x : Horizontal),
    slope unitX.wavevector a ![0, 1] x = 0 ∧
      slope unitY.wavevector a ![1, 0] x = 0 ∧
      slope doubleX.wavevector a ![0, 1] x = 0 ∧
      slope doubleY.wavevector a ![1, 0] x = 0 :=
  @Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.transverse_directions_have_zero_slope

example : ∀ (x : Horizontal),
    height diagonal.wavevector signedPhases (x + period • Pi.single 0 1) =
      height diagonal.wavevector signedPhases x ∧
    height diagonal.wavevector signedPhases (x + period • Pi.single 1 1) =
      height diagonal.wavevector signedPhases x :=
  @Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.both_coordinate_periods_preserve_signed_height

example : ∀ (p : Point),
    restoringWeight p (fourModeBand.frequency 0) = p.1.density * p.1.gravity + p.1.surfaceTension ∧
      restoringWeight p (fourModeBand.frequency 1) = p.1.density * p.1.gravity + p.1.surfaceTension ∧
      restoringWeight p (fourModeBand.frequency 2) = p.1.density * p.1.gravity + 4 * p.1.surfaceTension ∧
      restoringWeight p (fourModeBand.frequency 3) = p.1.density * p.1.gravity + 4 * p.1.surfaceTension :=
  @Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.two_directions_two_magnitudes_have_correct_weights

example : patchMean (fun x => bandHeight fourModeBand (fun _ => signedPhases) x ^ 2) = 8 ∧
      patchMean (fun x => bandSlope fourModeBand (fun _ => signedPhases) ![1, 0] x ^ 2) = 10 ∧
      patchMean (fun x => bandSlope fourModeBand (fun _ => signedPhases) ![0, 1] x ^ 2) = 10 ∧
      surfaceEnergy fourModeBand nominalPoint (fun _ => signedPhases) = 28 :=
  @Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.signed_band_mean_square_and_spatial_energy

example : ∀ (p : Point),
    surfaceEnergy fourModeBand p (fun _ => signedPhases) =
      8 * (p.1.density * p.1.gravity) + 20 * p.1.surfaceTension :=
  @Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.signed_band_surface_energy_uses_both_spatial_derivatives

example : ∀ {ι : Type*} (band : Band ι) (i : ι),
    (band.frequency i).wavevector ≠ 0 :=
  @Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.zero_frequency_cannot_enter_band

example : ¬∃ band : Band (Fin 2), (band.frequency 0).wavevector = unitX.wavevector ∧
      (band.frequency 1).wavevector = unitX.wavevector :=
  @Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.duplicate_labels_cannot_form_band

example : ¬∃ band : Band (Fin 2), (band.frequency 0).wavevector = unitX.wavevector ∧
      (band.frequency 1).wavevector = -unitX.wavevector :=
  @Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.opposite_labels_cannot_form_band

example : patchMean (fun x => height unitX.wavevector signedPhases x *
      height (-unitX.wavevector) (WithLp.toLp 2 ![(1 : ℝ), 1]) x) = 2 :=
  @Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.opposite_sign_pair_is_not_an_independent_mode

example : ∀ {ι : Type u}, Band ι → ι → Frequency :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.Band.frequency

example : ∀ {ι : Type u} (band : Band ι), Function.Injective (fun i => (band.frequency i).wavevector) :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.Band.distinct

example : ∀ {ι : Type u} (band : Band ι) (i j : ι), (band.frequency i).wavevector ≠ -(band.frequency j).wavevector :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.Band.noOpposite

example : ∀ {ι : Type u} (frequency : ι → Frequency),
    Function.Injective (fun i => (frequency i).wavevector) →
    (∀ i j, (frequency i).wavevector ≠ -(frequency j).wavevector) → Band ι :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.Band.mk

example : {ι : Type u} → {motive : Band ι → Sort v} →
    ((frequency : ι → Frequency) →
      (distinct : Function.Injective (fun i => (frequency i).wavevector)) →
      (noOpposite : ∀ i j, (frequency i).wavevector ≠ -(frequency j).wavevector) →
      motive ⟨frequency, distinct, noOpposite⟩) → (t : Band ι) → motive t :=
  @Navier.Semantics.FreeSurfaceHorizontalRealization.Band.rec

end PublicStatementGuards

section PublicValueGuards

example : Horizontal = (Fin 2 → ℝ) := rfl

example : Wavevector = (Fin 2 → ℤ) := rfl

example  :
    period =
      (2 * Real.pi) := rfl

example (k : Wavevector) (x : Horizontal) :
    angle k x =
      ((k 0 : ℝ) * x 0 + (k 1 : ℝ) * x 1) := rfl

example (k : Wavevector) (d : Horizontal) :
    directionFactor k d =
      (angle k d) := rfl

example (k : Wavevector) (x : Horizontal) :
    quadrature k x =
      (WithLp.toLp 2 ![Real.sqrt 2 * Real.cos (angle k x), Real.sqrt 2 * Real.sin (angle k x)]) := rfl

example (k : Wavevector) (a : PhaseVector) (x : Horizontal) :
    height k a x =
      (inner ℝ (quadrature k x) a) := rfl

example (k : Wavevector) (a : PhaseVector) (d x : Horizontal) :
    slope k a d x =
      (Real.sqrt 2 * directionFactor k d *
        (-a 0 * Real.sin (angle k x) + a 1 * Real.cos (angle k x))) := rfl

example (a : PhaseVector) :
    rotate a =
      (WithLp.toLp 2 ![a 1, -a 0]) := rfl

example (f : Horizontal → ℝ) :
    patchMean f =
      (period⁻¹ * ∫ u in (0 : ℝ)..period, period⁻¹ * ∫ v in (0 : ℝ)..period, f ![u, v]) := rfl

example {ι : Type*} [Fintype ι] (band : Band ι) (a : ι → PhaseVector) (x : Horizontal) :
    bandHeight band a x =
      (∑ i, height (band.frequency i).wavevector (a i) x) := rfl

example {ι : Type*} [Fintype ι] (band : Band ι) (a : ι → PhaseVector) (d x : Horizontal) :
    bandSlope band a d x =
      (∑ i, slope (band.frequency i).wavevector (a i) d x) := rfl

example {ι : Type*} [Fintype ι] (band : Band ι) (p : Point) (a : ι → PhaseVector) :
    surfaceEnergy band p a =
      (∑ i, restoringWeight p (band.frequency i) * ‖a i‖ ^ 2) := rfl

example {ι : Type*} (band : Band ι) (a : ι → PhaseVector) (d : Horizontal) (i : ι) :
    slopeCoefficients band a d i =
      (directionFactor (band.frequency i).wavevector d • rotate (a i)) := rfl

example {ι : Type*} (frequency : ι → Frequency)
    (distinct : Function.Injective (fun i => (frequency i).wavevector))
    (noOpposite : ∀ i j, (frequency i).wavevector ≠ -(frequency j).wavevector) :
    (Band.mk frequency distinct noOpposite).frequency = frequency := rfl

example : signedPhases = WithLp.toLp 2 ![(1 : ℝ), -1] := rfl

example : cosinePhase = WithLp.toLp 2 ![(1 : ℝ), 0] := rfl

example : nominalPoint.1 = ⟨1, 1, 1, 1, 1⟩ := rfl

example : doubleY.wavevector = ![0, 2] := rfl

example : fourFrequencies = ![unitX, unitY, doubleX, doubleY] := rfl

example : fourModeBand.frequency = fourFrequencies := rfl

example : twoDirectionBand.frequency = ![unitX, unitY] := rfl

end PublicValueGuards

end
end Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions

-- ExactPublicAxiomGuards

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.Horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.Horizontal

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.Wavevector' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.Wavevector

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.period

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.period_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.period_pos

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.angle

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.directionFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.directionFactor

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.quadrature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.quadrature

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.height

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.slope

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.height_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.height_apply

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.quadrature_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.quadrature_norm

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.height_bound

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.rotate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.rotate

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.rotate_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.rotate_norm

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.slope_eq_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.slope_eq_height

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.slope_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.slope_bound

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.height_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.height_hasDerivAt

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.height_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.height_periodic

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.patchMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.patchMean

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.patchMean_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.patchMean_add

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.patchMean_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.patchMean_smul

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.patchMean_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.patchMean_const

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.patchMean_cos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.patchMean_cos

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.patchMean_sin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.patchMean_sin

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.angle_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.angle_add

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.angle_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.angle_sub

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.height_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.height_continuous

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.slope_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.slope_continuous

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.height_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.height_product

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.patchMean_height_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.patchMean_height_product

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.Band' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.Band

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.bandHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.bandHeight

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.bandSlope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.bandSlope

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.surfaceEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.surfaceEnergy

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.bandHeight_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.bandHeight_continuous

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.bandSlope_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.bandSlope_continuous

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.bandHeight_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.bandHeight_hasDerivAt

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.patchMean_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.patchMean_sum

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.bandHeight_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.bandHeight_inner

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.bandHeight_mean_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.bandHeight_mean_square

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.slopeCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.slopeCoefficients

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.bandSlope_eq_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.bandSlope_eq_height

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.bandSlope_mean_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.bandSlope_mean_square

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.surfaceEnergy_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.surfaceEnergy_physical

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.signedPhases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.signedPhases

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.cosinePhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.cosinePhase

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.nominalPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.nominalPoint

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.doubleY' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.doubleY

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.fourFrequencies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.fourFrequencies

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.fourModeBand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.fourModeBand

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.twoDirectionBand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.twoDirectionBand

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.signed_phases_have_joint_norm_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.signed_phases_have_joint_norm_two

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.signed_quadratures_and_derivative_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.signed_quadratures_and_derivative_sign

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.doubled_frequency_doubles_signed_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.doubled_frequency_doubles_signed_derivative

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.transverse_directions_have_zero_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.transverse_directions_have_zero_slope

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.both_coordinate_periods_preserve_signed_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.both_coordinate_periods_preserve_signed_height

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.two_directions_two_magnitudes_have_correct_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.two_directions_two_magnitudes_have_correct_weights

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.signed_band_mean_square_and_spatial_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.signed_band_mean_square_and_spatial_energy

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.signed_band_surface_energy_uses_both_spatial_derivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.signed_band_surface_energy_uses_both_spatial_derivatives

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.zero_frequency_cannot_enter_band' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.zero_frequency_cannot_enter_band

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.duplicate_labels_cannot_form_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.duplicate_labels_cannot_form_band

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.opposite_labels_cannot_form_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.opposite_labels_cannot_form_band

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.opposite_sign_pair_is_not_an_independent_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealizationRegressions.opposite_sign_pair_is_not_an_independent_mode

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.Band.frequency' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.Band.frequency

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.Band.distinct' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.Band.distinct

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.Band.noOpposite' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.Band.noOpposite

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.Band.mk' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.Band.mk

/-- info: 'Navier.Semantics.FreeSurfaceHorizontalRealization.Band.rec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHorizontalRealization.Band.rec
