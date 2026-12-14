import Navier.Stokes3PressureFoldCapture.Fold
import Navier.Stokes3ProjectionBoxCapture.Projection

/-! Compose the emitted pressure fold and the emitted projection and root. -/

open Aeneas Aeneas.Std Result
open Navier.Stokes3Analytic
open Navier.Stokes3Analytic.Observation.HeatRowPhase
open Navier.Stokes3ProjectionBoxCapture
  (Row Frequency Endpoints word encloses partSquare projected_norm_encloses)
open NavierStokes3PressureFoldCapture (Indices ComplexRow Admitted rowBound rowBox modeOf scaleOf signedTerm)
open Navier.Stokes3PressureStepCapture (pressureContribution)
open scoped BigOperators

namespace NavierStokes3RowComposeCapture

set_option autoImplicit false

local notation "Frame" => NavierStokes3PressureFoldCapture.cartesian.stokes3.certificate.observation.row.kernel.Frame
local notation "foldRow" => NavierStokes3PressureFoldCapture.cartesian.stokes3.certificate.observation.row.kernel.pressure_fold
local notation "squareRow" => NavierStokes3ProjectionBoxCapture.cartesian.stokes3.certificate.observation.row.kernel.projected_square
local notation "ceilRoot" => NavierStokes3RowIntervalCapture.cartesian.stokes3.certificate.observation.row.kernel.root_ceil

/-- The normalized normal viscous term whose word enclosure is supplied. -/
noncomputable def normalViscous (nu D : ℝ) (frame : Frame)
    (L : Lengths) (P : Trace.Patch) (l : Indices) : ComplexRow :=
  let g := wave (scaleOf frame) (modeOf l)
  (Complex.I * (nu * (2 * Real.pi / D) : ℝ) * (symbol L P (modeOf l) : ℂ)) •
    ((g P.axis : ℂ) • EuclideanSpace.single P.axis 1 + (g P.axis : ℂ) • EuclideanSpace.single P.axis 1)

/-- Each physical signed support occurs once in the exact emitted list. -/
structure Carrier (frame : Frame) (S : Finset Mode) : Prop where
  noDuplicates : (frame.support.val.map modeOf).Nodup
  values : (frame.support.val.map modeOf).toFinset = S

/-- An exact checked pressure fold returns a rectangle enclosing the
normalized analytic normal row when its seed encloses the viscous term. -/
theorem fold_encloses_normalized_row (frame : Frame) (products : Slice Endpoints)
    (l : Indices) (b c : Usize) (L : Lengths) (P : Trace.Patch) (v : Coeff)
    (admitted : Admitted frame products l b c L P v)
    (S : Finset Mode) (carrier : Carrier frame S)
    (seed : Row) (nu D : ℝ) (seedCap : rowBound seed ((2 : ℤ)^77))
    (seedExact : rowBox seed (normalViscous nu D frame L P l)) :
    ∃ x, foldRow seed frame products l b c = ok x ∧
      rowBound x ((2 : ℤ)^111) ∧
      rowBox x (normalizedRow nu D (scaleOf frame) L P v S P.axis (modeOf l)) := by
  obtain ⟨x, call, w, enclose⟩ :=
    NavierStokes3PressureFoldCapture.pressure_fold_encloses frame products l b c L P v admitted
      seed (normalViscous nu D frame L P l) seedCap seedExact
  refine ⟨x, call, ?_, ?_⟩
  · intro i j
    refine (w i j).trans ?_
    have cap : (frame.support.val.length : ℤ) ≤ 4096 := by exact_mod_cast admitted.supportCap
    norm_num at cap ⊢
    omega
  · let term (m : Mode) : ComplexRow :=
      pressureContribution (wave (scaleOf frame) (modeOf l + m))
        (symbol L P (modeOf l + m)) (shifted L P v m)
    have sumEq : (frame.support.val.map (signedTerm frame l L P v)).sum = ∑ m ∈ S, term m := by
      calc
        _ = ((frame.support.val.map modeOf).map term).sum := by rw [List.map_map]; rfl
        _ = _ := by rw [← List.sum_toFinset term carrier.noDuplicates, carrier.values]
    rw [sumEq] at enclose
    have split := Navier.Stokes3PressureStepCapture.normalizedRow_eq_viscous_add_pressure_sum
      nu D (scaleOf frame) L P v S (modeOf l)
    change normalizedRow nu D (scaleOf frame) L P v S P.axis (modeOf l) =
      normalViscous nu D frame L P l + ∑ m ∈ S, term m at split
    rwa [split]

private theorem norm_wave_sq (w : EuclideanSpace ℝ (Fin 3)) :
    ‖w‖^2 = w 0^2 + w 1^2 + w 2^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]

private theorem pressureSymbol_coordinate (w : EuclideanSpace ℝ (Fin 3)) (X : ComplexRow) (i : Fin 3) :
    let D := w 0^2 + w 1^2 + w 2^2
    let dot := w 0 * X 0 + w 1 * X 1 + w 2 * X 2
    pressureSymbol w X i = dot / (D : ℂ) * (w i : ℂ) := by
  dsimp only
  unfold pressureSymbol dotWave
  simp only [PiLp.smul_apply, smul_eq_mul, norm_wave_sq, Fin.sum_univ_three]
  rfl

private theorem component_formula (w : EuclideanSpace ℝ (Fin 3)) (X : ComplexRow) (i : Fin 3) :
    let D := w 0^2 + w 1^2 + w 2^2
    let R := w 0 * (X 0).re + w 1 * (X 1).re + w 2 * (X 2).re
    let I := w 0 * (X 0).im + w 1 * (X 1).im + w 2 * (X 2).im
    ((X - pressureSymbol w X) i).re = (X i).re - R / D * w i ∧
      ((X - pressureSymbol w X) i).im = (X i).im - I / D * w i := by
  dsimp only
  rw [PiLp.sub_apply, pressureSymbol_coordinate]
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_assoc, ← Complex.ofReal_mul]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, zero_add, add_zero,
    mul_assoc, div_eq_mul_inv, and_self]

private theorem partSquare_scale (Q : ℝ) (a b c u v w : ℝ) :
    partSquare (Q*a) (Q*b) (Q*c) u v w = Q^2 * partSquare a b c u v w := by
  unfold partSquare
  simp only [div_eq_mul_inv]
  ring

private theorem projected_coordinate_norm (X : ComplexRow) (w : EuclideanSpace ℝ (Fin 3)) :
    ‖X - pressureSymbol w X‖^2 =
    partSquare (X 0).re (X 1).re (X 2).re (w 0) (w 1) (w 2) +
      partSquare (X 0).im (X 1).im (X 2).im (w 0) (w 1) (w 2) := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h0 := component_formula w X 0
  have h1 := component_formula w X 1
  have h2 := component_formula w X 2
  dsimp only at h0 h1 h2
  rw [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  unfold partSquare
  ring

/-- From one enclosure of a complex row and the separately required
endpoint-cap predicate, the emitted square/root sequence encloses the
normalized projected norm. -/
theorem projected_row_encloses (x : Row) (X : ComplexRow) (g : Frequency)
    (c : Fin 3 → ℤ) (l : Mode)
    (capacity : rowBound x ((2 : ℤ)^59))
    (gFit : ∀ i : Fin 3, |(word g i).val| ≤ (2 : ℤ)^20)
    (gNZ : ∃ i : Fin 3, (word g i).val ≠ 0)
    (gMeaning : ∀ i : Fin 3, (word g i).val = c i * l i)
    (enclosure : rowBox x X) :
    ∃ raw, (do
      let square ← squareRow x g
      ceilRoot square) = ok raw ∧ 0 ≤ raw.val ∧
      (2 : ℝ)^48 * ‖X - pressureSymbol (wave c l) X‖ ≤ raw.val := by
  obtain ⟨out, call, outNN, bounded⟩ := projected_norm_encloses x g capacity gFit gNZ
  refine ⟨out, call, outNN, ?_⟩
  have hw (i : Fin 3) : ((word g i).val : ℝ) = wave c l i := by
    change ((word g i).val : ℝ) = ((c i * l i : ℤ) : ℝ)
    rw [gMeaning]
  have scalar := bounded (fun i => (2 : ℝ)^48 * (X i).re)
    (fun i => (2 : ℝ)^48 * (X i).im) enclosure.1 enclosure.2
  rw [hw 0, hw 1, hw 2, partSquare_scale, partSquare_scale, ← mul_add, ← projected_coordinate_norm,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)] at scalar
  exact scalar

/-- The exact returned pressure-fold rectangle is the only input to the
projection. The endpoint admission is a predicate on that actual return. -/
theorem projected_normalized_fold_encloses (frame : Frame) (products : Slice Endpoints)
    (l : Indices) (b c : Usize) (L : Lengths) (P : Trace.Patch) (v : Coeff)
    (admitted : Admitted frame products l b c L P v)
    (S : Finset Mode) (carrier : Carrier frame S)
    (seed : Row) (nu D : ℝ) (seedCap : rowBound seed ((2 : ℤ)^77))
    (seedExact : rowBox seed (normalViscous nu D frame L P l))
    (capacity : ∀ x, foldRow seed frame products l b c = ok x → rowBound x ((2 : ℤ)^59))
    (g : Frequency) (gFit : ∀ i : Fin 3, |(word g i).val| ≤ (2 : ℤ)^20)
    (gNZ : ∃ i : Fin 3, (word g i).val ≠ 0)
    (gMeaning : ∀ i : Fin 3, (word g i).val = scaleOf frame i * modeOf l i) :
    let X := normalizedRow nu D (scaleOf frame) L P v S P.axis (modeOf l)
    ∃ x raw, foldRow seed frame products l b c = ok x ∧
      (do let square ← squareRow x g; ceilRoot square) = ok raw ∧
      0 ≤ raw.val ∧
      (2 : ℝ)^48 * ‖X - pressureSymbol (wave (scaleOf frame) (modeOf l)) X‖ ≤ raw.val := by
  intro X
  obtain ⟨x, call, _, enclosure⟩ :=
    fold_encloses_normalized_row frame products l b c L P v admitted S carrier seed nu D seedCap seedExact
  obtain ⟨raw, proj, nonneg, bound⟩ := projected_row_encloses x X g (scaleOf frame) (modeOf l)
    (capacity x call) gFit gNZ gMeaning enclosure
  exact ⟨x, raw, call, proj, nonneg, bound⟩

end NavierStokes3RowComposeCapture

/-- info: 'NavierStokes3RowComposeCapture.projected_normalized_fold_encloses' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3RowComposeCapture.projected_normalized_fold_encloses
