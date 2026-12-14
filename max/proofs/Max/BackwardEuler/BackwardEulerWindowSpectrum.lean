import Max.BackwardEuler.BackwardEulerWindowSpectrumChecks
import Max.BackwardEuler.BackwardEulerWindowCapture
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-! # Spectral soundness of the extracted backward Euler window verifier -/

namespace Max.BackwardEulerWindowSpectrum

open Aeneas Aeneas.Std Result
open MaxBackwardEulerWindowSource.euler_word
open MaxBackwardEulerWindowSource.euler_word.window
open MaxBackwardEulerWindowSource.euler_word.window.arithmetic
open Max.BackwardEulerWindowArithmetic
open Max.BackwardEulerWindowCapture (windowAdmitted windowState windowWord)
open Max.BackwardEulerWordCapture (decodeDuration decodeGenerator dimension durationValue numerator packedBlock
  stepAt submittedSteps)
open Max.GuardFaceEulerWordCapture (passed_guard)
open Max.SwitchedQuadraticReadCapture (bind_ok_iff index_of_ok usize_add_of_ok usize_mul_of_ok)
open scoped BigOperators Matrix NNReal

set_option autoImplicit false
noncomputable section

local notation "PackedWord" => MaxBackwardEulerWordSource.euler_word.Word
local notation "PackedGenerator" => MaxBackwardEulerWordSource.euler_word.Generator

/-- The native deadline as a nonnegative time. -/
def deadlineTime (deadline : Ratio) : ℝ≥0 :=
  durationValue deadline.numerator.val deadline.denominator.val

theorem deadlineTime_coe (deadline : Ratio) : (deadlineTime deadline : ℝ) = (ratioValue deadline : ℝ) := by
  change (deadline.numerator.val : ℝ) / deadline.denominator.val = (ratioValue deadline : ℝ)
  simp [ratioValue]

/-- The window extraction uses the same slice and denominator as the word extraction. -/
def windowGenerator (g : PackedGenerator) : Generator := ⟨g.numerators, g.denominator⟩

abbrev stepMatrix (w : PackedWord) (k : Fin w.steps.val.length) :=
  decodeGenerator (dimension w) (stepAt w k).generator

abbrev stepDuration (w : PackedWord) (k : Fin w.steps.val.length) :=
  decodeDuration (stepAt w k).duration

/-- A complete orthogonal frame with nonnegative eigenvalues diagonalizes the decoded loss matrix. -/
private theorem spectrum_of_frame {g : PackedGenerator} {n : ℕ} {frame : SpectralFrame} {spacing : ℚ}
    (checked : CheckedIntegerFrame (windowGenerator g) n frame spacing) (positive : 0 < spacing) :
    ∃ psd : (decodeGenerator n g).PosSemidef, ∀ μ : ℝ,
      (∃ i, psd.isHermitian.eigenvalues i = μ) ↔
        ∃ j : Fin n, (degreeAt frame.degrees j.val : ℝ) * (spacing : ℝ) = μ := by
  let L := decodeGenerator n g
  let V : Matrix (Fin n) (Fin n) ℝ := fun i j => (coordinateAt frame.vectors (j.val * n + i.val) : ℝ)
  let normSq (i : Fin n) : ℝ := (columnDot frame.vectors n i.val i.val : ℝ)
  let lambda (i : Fin n) : ℝ := (degreeAt frame.degrees i.val : ℝ) * (spacing : ℝ)
  let B := Matrix.diagonal (fun i => (normSq i)⁻¹) * Vᴴ
  have norms (i : Fin n) : 0 < normSq i := by
    have nonneg : 0 ≤ columnDot frame.vectors n i.val i.val := by
      exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    change 0 < (columnDot frame.vectors n i.val i.val : ℝ)
    exact_mod_cast lt_of_le_of_ne nonneg (checked.nonzero i.val i.isLt).symm
  have gram : Vᴴ * V = Matrix.diagonal normSq := by
    ext i j
    have product : (Vᴴ * V) i j = (columnDot frame.vectors n i.val j.val : ℝ) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, V, columnDot, Int.cast_sum, Int.cast_mul]
      exact Fin.sum_univ_eq_sum_range (fun k => (coordinateAt frame.vectors (i.val * n + k) : ℝ) *
        (coordinateAt frame.vectors (j.val * n + k) : ℝ)) n
    rw [product]
    by_cases eq : i = j
    · subst j
      simp [normSq]
    · rw [Matrix.diagonal_apply_ne _ eq]
      have zero : columnDot frame.vectors n i.val j.val = 0 := by
        rcases lt_or_gt_of_ne (fun h : i.val = j.val => eq (Fin.ext h)) with lt | gt
        · exact checked.orthogonal j.val j.isLt i.val lt
        · simpa [columnDot, mul_comm] using checked.orthogonal i.val i.isLt j.val gt
      simp [zero]
  have leftInverse : B * V = 1 := by
    change (Matrix.diagonal (fun i => (normSq i)⁻¹) * Vᴴ) * V = _
    rw [Matrix.mul_assoc, gram, Matrix.diagonal_mul_diagonal]
    have one (i : Fin n) : (normSq i)⁻¹ * normSq i = 1 := inv_mul_cancel₀ (norms i).ne'
    simp [one]
  have rightInverse : V * B = 1 := mul_eq_one_comm.mp leftInverse
  have intertwine : L * V = V * Matrix.diagonal lambda := by
    ext r c
    rw [Matrix.mul_diagonal]
    change (∑ j : Fin n, (numerator g.numerators (r.val * n + j.val) : ℝ) /
      g.denominator.val * (coordinateAt frame.vectors (c.val * n + j.val) : ℝ)) =
      (coordinateAt frame.vectors (c.val * n + r.val) : ℝ) * lambda c
    rw [Fin.sum_univ_eq_sum_range (fun j => (numerator g.numerators (r.val * n + j) : ℝ) /
      g.denominator.val * (coordinateAt frame.vectors (c.val * n + j) : ℝ))]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, mul_comm _ (lambda c)]
    have eigen := congrArg (fun x : ℚ => (x : ℝ)) (checked.eigen c.val c.isLt r.val r.isLt)
    push_cast at eigen
    simpa [lambda, windowGenerator] using eigen
  have conjugate : L = V * Matrix.diagonal lambda * B := by
    rw [← intertwine, Matrix.mul_assoc, rightInverse, Matrix.mul_one]
  have factor : L = V * Matrix.diagonal (fun i => lambda i * (normSq i)⁻¹) * Vᴴ := by
    rw [conjugate]
    change (V * Matrix.diagonal lambda) * (Matrix.diagonal (fun i => (normSq i)⁻¹) * Vᴴ) = _
    rw [← Matrix.mul_assoc (V * Matrix.diagonal lambda), Matrix.mul_assoc V, Matrix.diagonal_mul_diagonal]
  have psd : L.PosSemidef := by
    rw [factor]
    refine (Matrix.PosSemidef.diagonal (fun i => mul_nonneg ?_ (inv_nonneg.mpr (norms i).le))).mul_mul_conjTranspose_same V
    exact mul_nonneg (Nat.cast_nonneg _) (Rat.cast_nonneg.mpr positive.le)
  let U := Units.mkOfMulEqOne V B rightInverse
  have spectrumEq : spectrum ℝ L = Set.range lambda := by
    rw [conjugate, ← spectrum_diagonal]
    exact spectrum.units_conjugate (u := U)
  refine ⟨psd, fun μ => ?_⟩
  change μ ∈ Set.range psd.isHermitian.eigenvalues ↔ μ ∈ Set.range lambda
  rw [← psd.isHermitian.spectrum_real_eq_range_eigenvalues, spectrumEq]

/-- A window's scale factors and complete spectral witness for its selected submitted Euler step. -/
structure CheckedWindow (w : PackedWord) (k : Fin w.steps.val.length) (deadline : Ratio)
    (frame : SpectralFrame) (scales : Scales) : Prop where
  duration_pos : 0 < stepDuration w k
  deadline_pos : 0 < deadlineTime deadline
  spacing_pos : 0 < (ratioValue frame.spacing : ℝ)
  gamma_valid : fractionValid scales.gamma
  span_valid : fractionValid scales.span
  gamma_eq : (fractionValue scales.gamma : ℝ) = (stepDuration w k : ℝ) * (ratioValue frame.spacing : ℝ)
  span_eq : (fractionValue scales.span : ℝ) = (deadlineTime deadline : ℝ) * (ratioValue frame.spacing : ℝ)
  degree_shape : frame.degrees.val.length = dimension w
  vector_shape : frame.vectors.val.length = dimension w * dimension w
  integer_frame : CheckedIntegerFrame (windowGenerator (stepAt w k).generator) (dimension w) frame
    (ratioValue frame.spacing)
  psd : (stepMatrix w k).PosSemidef
  spectrum : ∀ μ : ℝ, (∃ i, psd.isHermitian.eigenvalues i = μ) ↔
    ∃ j : Fin (dimension w), (degreeAt frame.degrees j.val : ℝ) * (ratioValue frame.spacing : ℝ) = μ

/-- Exactly the degrees in the submitted complete frame occur as spaced eigenvalues. -/
theorem CheckedWindow.degree_occurs {w : PackedWord} {k : Fin w.steps.val.length} {deadline : Ratio}
    {frame : SpectralFrame} {scales : Scales} (checked : CheckedWindow w k deadline frame scales) (d : ℕ) :
    (∃ i, checked.psd.isHermitian.eigenvalues i = (d : ℝ) * (ratioValue frame.spacing : ℝ)) ↔
      ∃ j : Fin frame.degrees.val.length, degreeAt frame.degrees j.val = d := by
  rw [checked.spectrum]
  constructor
  · rintro ⟨i, eq⟩
    refine ⟨Fin.cast checked.degree_shape.symm i, ?_⟩
    change degreeAt frame.degrees i.val = d
    exact_mod_cast mul_right_cancel₀ checked.spacing_pos.ne' eq
  · rintro ⟨i, eq⟩
    exact ⟨Fin.cast checked.degree_shape i, by simp only [Fin.val_cast, eq]⟩

/-- The two-rate cover certifies all nonzero eigenvalues and detects the presence of both tested rates. -/
theorem CheckedWindow.twoRateCover {w : PackedWord} {k : Fin w.steps.val.length} {deadline : Ratio}
    {frame : SpectralFrame} {scales : Scales} (checked : CheckedWindow w k deadline frame scales)
    {lower upper : U64} {both : Bool} (run : two_rate_cover frame.degrees lower upper = ok (.Ok both))
    (ord : lower.val < upper.val) :
    (∀ i, checked.psd.isHermitian.eigenvalues i = 0 ∨ ∃ d ∈ ({lower.val, upper.val} : Finset ℕ),
      checked.psd.isHermitian.eigenvalues i = (d : ℝ) * (ratioValue frame.spacing : ℝ)) ∧
    (both = true ↔ ∀ d ∈ ({lower.val, upper.val} : Finset ℕ),
      ∃ i, checked.psd.isHermitian.eigenvalues i = (d : ℝ) * (ratioValue frame.spacing : ℝ)) := by
  obtain ⟨cover, present⟩ := two_rate_degrees_of_cover ord run
  constructor
  · intro i
    obtain ⟨j, value⟩ := (checked.spectrum _).mp ⟨i, rfl⟩
    have classified := cover (Fin.cast checked.degree_shape.symm j)
    simp only [Fin.val_cast] at classified
    rcases classified with (zero | low | high)
    · exact Or.inl (by simpa [zero] using value.symm)
    · exact Or.inr ⟨lower.val, by simp, by simpa [low] using value.symm⟩
    · exact Or.inr ⟨upper.val, by simp, by simpa [high] using value.symm⟩
  · rw [present, ← checked.degree_occurs lower.val, ← checked.degree_occurs upper.val]
    constructor
    · rintro ⟨low, high⟩ d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact low
      · simpa only [Finset.mem_singleton.mp hd] using high
    · intro h
      exact ⟨h _ (by simp), h _ (by simp)⟩

/-- The grouped cover certifies every nonzero eigenvalue against a submitted tested degree. -/
theorem CheckedWindow.groupedCover {w : PackedWord} {k : Fin w.steps.val.length} {deadline : Ratio}
    {frame : SpectralFrame} {scales : Scales} (checked : CheckedWindow w k deadline frame scales)
    {tested : Slice U64} (run : grouped_cover frame.degrees tested = ok (.Ok ())) :
    ∀ i, checked.psd.isHermitian.eigenvalues i = 0 ∨ ∃ j : Fin tested.val.length,
      checked.psd.isHermitian.eigenvalues i = (degreeAt tested j.val : ℝ) * (ratioValue frame.spacing : ℝ) := by
  intro i
  obtain ⟨j, value⟩ := (checked.spectrum _).mp ⟨i, rfl⟩
  have classified := grouped_degrees_of_cover run (Fin.cast checked.degree_shape.symm j)
  simp only [Fin.val_cast] at classified
  rcases classified with zero | ⟨t, eq⟩
  · exact Or.inl (by simpa [zero] using value.symm)
  · exact Or.inr ⟨t, by simpa [eq] using value.symm⟩

private theorem passed_some {α β : Type} {stage : Result (Option α)}
    {next : Option α → Result (core.result.Result β window.Error)} {out : β} {error : window.Error}
    (run : (stage >>= next) = ok (.Ok out)) (absent : next none = ok (.Err error)) :
    ∃ value, stage = ok (some value) ∧ next (some value) = ok (.Ok out) := by
  obtain ⟨o, stageRun, rest⟩ := bind_ok_iff.mp run
  cases o with
  | none => rw [absent] at rest; cases rest
  | some value => exact ⟨value, stageRun, rest⟩

private theorem passed_false {β : Type} {test : Result Bool}
    {next : Result (core.result.Result β window.Error)} {out : β} {error : window.Error}
    (run : (do let b ← test; if b then ok (.Err error) else next) = ok (.Ok out)) :
    test = ok false ∧ next = ok (.Ok out) := by
  obtain ⟨b, testRun, rest⟩ := bind_ok_iff.mp run
  cases b with
  | false => exact ⟨testRun, rest⟩
  | true => cases rest

private theorem packed_block_of_range {a data : Slice I64} {start stop : Usize} {width k : ℕ}
    (hs : start.val = k * width) (he : stop.val = start.val + width)
    (run : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice I64) a
      {start, «end» := stop} = ok data) : data = packedBlock a width k := by
  rw [Slice.index_SliceIndexRangeUsizeSliceInst, core.slice.index.SliceIndexRangeUsizeSlice.index] at run
  split at run
  · cases run
    apply Subtype.ext
    simp [packedBlock, List.slice, hs, he]
  · cases run

/-- A passing window on a previously verified word uses exactly the selected packed step and generator. -/
theorem checkedWindow_of_check {w : PackedWord} {a : MaxBackwardEulerWordSource.euler_word.Admitted}
    (wordRun : MaxBackwardEulerWordSource.euler_word.verify w = ok (.Ok a))
    {index : Usize} {deadline : Ratio} {frame : SpectralFrame} {scales : Scales}
    (run : check_window ⟨windowAdmitted a, index, deadline, frame.spacing⟩ frame = ok (.Ok scales)) :
    ∃ k : Fin w.steps.val.length, k.val = index.val ∧ CheckedWindow w k deadline frame scales := by
  have source := Max.BackwardEulerWordCapture.checked_of_verify wordRun
  have wordEq : (windowAdmitted a).word = windowWord w := congrArg windowWord source.word
  simp only [check_window, Admitted.impl.word, bind_tc_ok, lift] at run
  rw [wordEq] at run
  obtain ⟨indexRun, run⟩ := passed_guard run
  have inBounds : index < (windowWord w).steps.len := lt_of_not_ge indexRun
  have inBounds' : index.val < w.steps.val.length := by
    change index.val < (windowWord w).steps.val.length at inBounds
    simpa only [windowWord, List.length_map] using inBounds
  let k : Fin w.steps.val.length := ⟨index.val, inBounds'⟩
  obtain ⟨header, headerRun, run⟩ := bind_ok_iff.mp run
  have headerFields : header.generator_denominator = (stepAt w k).generator.denominator ∧
      header.duration.numerator = (stepAt w k).duration.numerator ∧
      header.duration.denominator = (stepAt w k).duration.denominator := by
    have h := index_of_ok headerRun
    simp only [windowWord, List.getElem?_map, List.getElem?_eq_getElem inBounds', Option.map_some,
      Option.some.injEq] at h
    rw [← h]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨duration, durationRun, run⟩ := passed_some run rfl
  obtain ⟨time, timeRun, run⟩ := passed_some run rfl
  obtain ⟨durationNonzero, run⟩ := passed_false run
  obtain ⟨deadlineNonzero, run⟩ := passed_false run
  obtain ⟨spacing, spacingRun, run⟩ := passed_some run rfl
  obtain ⟨spacingNonzero, run⟩ := passed_false run
  let n := (windowWord w).initial.numerators.len
  obtain ⟨width, widthRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨degreeSizeRun, run⟩ := passed_guard run
  obtain ⟨vectorSizeRun, run⟩ := passed_guard run
  obtain ⟨start, startRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨stop, stopRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨data, dataRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨r, frameRun, run⟩ := bind_ok_iff.mp run
  cases r with
  | Err error => cases run
  | Ok _ =>
    obtain ⟨gamma, gammaRun, run⟩ := passed_some run rfl
    obtain ⟨span, spanRun, run⟩ := passed_some run rfl
    cases run
    have widthValue : width.val = dimension w * dimension w := usize_mul_of_ok widthRun
    have sizeDeg : frame.degrees.val.length = dimension w := by simpa [windowWord, windowState] using degreeSizeRun
    have sizeVec : frame.vectors.val.length = dimension w * dimension w := by simpa [widthValue] using vectorSizeRun
    have dataValue : data = (stepAt w k).generator.numerators :=
      packed_block_of_range (width := dimension w * dimension w)
        (by simpa only [widthValue] using usize_mul_of_ok startRun)
        (by simpa only [widthValue] using usize_add_of_ok stopRun) dataRun
    have checkedFrame : check_frame (windowGenerator (stepAt w k).generator) n frame spacing = ok (.Ok ()) := by
      rw [dataValue, headerFields.1] at frameRun
      exact frameRun
    have durationSpec := new_spec durationRun
    have timeSpec := new_spec timeRun
    have spacingSpec := new_spec spacingRun
    have gammaSpec := mul_spec durationSpec.1 spacingSpec.1 gammaRun
    have spanSpec := mul_spec timeSpec.1 spacingSpec.1 spanRun
    have durValue : (fractionValue duration : ℝ) = (stepDuration w k : ℝ) := by
      rw [durationSpec.2]
      simp [ratioValue, Max.BackwardEulerWordCapture.decodeDuration_coe, headerFields.2.1, headerFields.2.2]
    have timeValue : (fractionValue time : ℝ) = (deadlineTime deadline : ℝ) := by
      rw [timeSpec.2, deadlineTime_coe]
    have spacingPos : 0 < ratioValue frame.spacing :=
      spacingSpec.2 ▸ fractionValue_pos_of_is_zero_false spacingSpec.1 spacingNonzero
    have durPos : 0 < stepDuration w k := by
      change 0 < (stepDuration w k : ℝ)
      rw [← durValue]
      exact_mod_cast fractionValue_pos_of_is_zero_false durationSpec.1 durationNonzero
    have timePos : 0 < deadlineTime deadline := by
      change 0 < (deadlineTime deadline : ℝ)
      rw [← timeValue]
      exact_mod_cast fractionValue_pos_of_is_zero_false timeSpec.1 deadlineNonzero
    have integerFrame : CheckedIntegerFrame (windowGenerator (stepAt w k).generator)
        (dimension w) frame (ratioValue frame.spacing) :=
      spacingSpec.2 ▸ integer_frame_of_check spacingSpec.1 checkedFrame
    obtain ⟨psd, spectrum⟩ := spectrum_of_frame integerFrame spacingPos
    refine ⟨k, rfl, durPos, timePos, by exact_mod_cast spacingPos, gammaSpec.1, spanSpec.1,
      ?_, ?_, sizeDeg, sizeVec, integerFrame, psd, spectrum⟩
    · rw [gammaSpec.2, Rat.cast_mul, durValue, spacingSpec.2]
    · rw [spanSpec.2, Rat.cast_mul, timeValue, spacingSpec.2]

end

end Max.BackwardEulerWindowSpectrum
