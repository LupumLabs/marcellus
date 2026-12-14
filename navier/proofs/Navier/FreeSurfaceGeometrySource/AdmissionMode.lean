import Navier.FreeSurfaceGeometrySource.AdmissionWords
import Navier.FreeSurfaceGeometrySource.Arrays
import Navier.FreeSurfaceGeometrySource.Magnitude
import Navier.FreeSurfaceGeometrySource.Roots
import Navier.FreeSurfaceGeometrySource.Machine

/-! The actual mode admission bounds the coefficient pair's Euclidean
amplitude using the checked endpoint-square validator. It retains native
normalised phase coefficients, rather than treating them as wave amplitudes. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.AdmissionMode

open free_surface.geometry Arithmetic Flow Products
open Navier.FreeSurface.PhaseSource (arrayWord)

noncomputable def coefficient (words : GraphWords) (mode : Fin 3) (phase : Fin 2) : ℝ :=
  DecodeWords.wordValue (arrayWord (Arrays.at3 words.height mode) phase)

structure Admitted (words : GraphWords) (mode : Fin 3) (returned : AdmittedMode)
    (k : ℝ) : Prop where
  finite : ∀ phase, Words.exponent (arrayWord (Arrays.at3 words.height mode) phase) < 2047
  coefficients : ∀ phase, Contains (arrayWord returned.coefficients phase)
    (coefficient words mode phase)
  nonnegative : 0 ≤ returned.amplitude.val
  amplitude : Real.sqrt (2*((coefficient words mode 0)^2+(coefficient words mode 1)^2)) ≤
    (returned.amplitude.val : ℝ)/scale
  slope : (returned.amplitude.val : ℝ)*k*
    (((arrayWord (Arrays.at3 free_surface.response.WAVES mode) 0).val : ℝ)+
      ((arrayWord (Arrays.at3 free_surface.response.WAVES mode) 1).val : ℝ)) ≤ returned.slope.val

private theorem amplitude_bound {a b ma mb upper : ℝ}
    (maNonnegative : 0 ≤ ma) (mbNonnegative : 0 ≤ mb) (upperNonnegative : 0 ≤ upper)
    (aBound : |a| * scale ≤ ma) (bBound : |b| * scale ≤ mb)
    (squareBound : 2*(ma^2+mb^2) ≤ upper^2) :
    Real.sqrt (2*(a^2+b^2)) ≤ upper/scale := by
  have aSquare := mul_self_le_mul_self (mul_nonneg (abs_nonneg a) scale_pos.le) aBound
  have bSquare := mul_self_le_mul_self (mul_nonneg (abs_nonneg b) scale_pos.le) bBound
  have rootNonnegative := Real.sqrt_nonneg (2*(a^2+b^2))
  have rootSquare := Real.sq_sqrt (by positivity : 0 ≤ 2*(a^2+b^2))
  have maSquare := mul_self_le_mul_self maNonnegative (le_refl ma)
  have mbSquare := mul_self_le_mul_self mbNonnegative (le_refl mb)
  rw [le_div_iff₀ scale_pos]
  norm_num only [scale] at aBound bBound aSquare bSquare ⊢
  nlinarith [sq_abs a, sq_abs b]

private theorem checked_unsigned_add {first second returned : U128}
    (called : U128.checked_add first second = some returned) :
    returned.val = first.val+second.val := by
  have specification := U128.checked_add_bv_spec first second
  rw [called] at specification
  exact specification.2.1

theorem mode_admitted {words : GraphWords} {k0 : Interval} {k : ℝ}
    {mode : Fin 3} {nativeMode : Usize} {returned : AdmittedMode}
    (wordRead : Array.index_usize words.height nativeMode = ok (Arrays.at3 words.height mode))
    (waveRead : Array.index_usize free_surface.response.WAVES nativeMode =
      ok (Arrays.at3 free_surface.response.WAVES mode))
    (k0Inside : Contains k0 k)
    (called : admit_mode words k0 nativeMode = ok (.Ok returned)) :
    Admitted words mode returned k := by
  simp only [admit_mode, wordRead, bind_tc_ok, Arrays.read0] at called
  obtain ⟨a, aCall, tail⟩ := result_continued called (by
    intro failure
    refine ⟨failure, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Arrays.read1] at tail
  obtain ⟨b, bCall, tail⟩ := result_continued tail (by
    intro failure
    refine ⟨failure, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨ma, maCall, tail⟩ := result_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok, lift] at tail
  obtain ⟨mb, mbCall, tail⟩ := result_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨aa, aaCall, tail⟩ := result_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨bb, bbCall, tail⟩ := result_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨sum, sumCall, tail⟩ := result_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨twice, twiceCall, tail⟩ := result_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  simp only [bind_tc_ok] at tail
  obtain ⟨root, rootCall, tail⟩ := result_continued tail (by
    intro failure
    refine ⟨GeometryRefusal.Capacity, ?_⟩
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from])
  rcases root with ⟨lower, upper⟩
  simp only [bind_tc_ok] at tail
  change (if upper > IScalar.hcast .U128 core.num.I128.MAX then _ else _) =
    (ok (core.result.Result.Ok returned) : Result (core.result.Result AdmittedMode GeometryRefusal)) at tail
  split at tail
  · cases tail
  · simp only [waveRead, bind_tc_ok] at tail
    obtain ⟨modeSum, modeSumCall, tail⟩ := bind_success tail
    simp only [bind_tc_ok, scale_call] at tail
    obtain ⟨modeLength, modeLengthCall, tail⟩ := bind_success tail
    simp only [fixed.Enclosure.point, bind_tc_ok] at tail
    obtain ⟨common, commonCall, tail⟩ := result_continued tail (by
      intro failure
      refine ⟨GeometryRefusal.Capacity, ?_⟩
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        GeometryRefusal.Insts.CoreConvertFromCapacity.from])
    simp only [bind_tc_ok] at tail
    obtain ⟨slope, slopeCall, tail⟩ := result_continued tail (by
      intro failure
      refine ⟨GeometryRefusal.Capacity, ?_⟩
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        GeometryRefusal.Insts.CoreConvertFromCapacity.from])
    simp only [bind_tc_ok, Result.ok.injEq, core.result.Result.Ok.injEq] at tail
    cases tail
    have aData := AdmissionWords.bounded_word_decoded aCall
    have bData := AdmissionWords.bounded_word_decoded bCall
    have maData := Magnitude.magnitude_bounds aData.2 maCall
    have mbData := Magnitude.magnitude_bounds bData.2 mbCall
    have maCast := Roots.signed_to_unsigned ma maData.1
    have mbCast := Roots.signed_to_unsigned mb mbData.1
    have aaValue := Root.checked_mul_value (checked_success aaCall)
    have bbValue := Root.checked_mul_value (checked_success bbCall)
    have sumValue := checked_unsigned_add (checked_success sumCall)
    have twiceValue := Root.checked_mul_value (checked_success twiceCall)
    have rootData := Root.successful_encloses rootCall
    have rootCasts := Roots.root_to_signed rootCall
    have upperNonnegative : 0 ≤ (UScalar.hcast .I128 upper).val := by
      rw [rootCasts.2]
      positivity
    have squareBound : 2*((ma.val : ℝ)^2+(mb.val : ℝ)^2) ≤
        ((UScalar.hcast .I128 upper).val : ℝ)^2 := by
      have unsignedBound : 2*((IScalar.hcast .U128 ma).val^2+
          (IScalar.hcast .U128 mb).val^2) ≤ upper.val^2 := by
        have bound := rootData.2.1
        simp only [twiceValue, sumValue, aaValue, bbValue,
          show (2#u128).val = 2 from rfl] at bound
        nlinarith
      have integerBound := (show (2 : ℤ)*
          (((IScalar.hcast .U128 ma).val : ℤ)^2+((IScalar.hcast .U128 mb).val : ℤ)^2) ≤
          (upper.val : ℤ)^2 from by exact_mod_cast unsignedBound)
      rw [maCast, mbCast, ← rootCasts.2] at integerBound
      exact_mod_cast integerBound
    have modeSumValue := IScalar.add_equiv
      (arrayWord (Arrays.at3 free_surface.response.WAVES mode) 0)
      (arrayWord (Arrays.at3 free_surface.response.WAVES mode) 1)
    rw [modeSumCall] at modeSumValue
    obtain ⟨scaled, scaledCall, scaledValue⟩ := Machine.i32_scaled modeSum
    rw [modeLengthCall] at scaledCall
    cases scaledCall
    have lengthValue : (modeLength.val : ℝ)/scale =
        ((arrayWord (Arrays.at3 free_surface.response.WAVES mode) 0).val : ℝ)+
          ((arrayWord (Arrays.at3 free_surface.response.WAVES mode) 1).val : ℝ) := by
      rw [scaledValue, modeSumValue.2.1]
      push_cast
      norm_num [scale]
    have slopeInside := mul_encloses
      (mul_encloses (Arithmetic.point_encloses (UScalar.hcast .I128 upper)).2 k0Inside commonCall)
      (Arithmetic.point_encloses modeLength).2 slopeCall
    constructor
    · intro phase
      fin_cases phase
      · simpa using aData.1
      · simpa using bData.1
    · intro phase
      fin_cases phase
      · simpa [coefficient] using aData.2
      · simpa [coefficient] using bData.2
    · exact upperNonnegative
    · exact amplitude_bound (by exact_mod_cast maData.1) (by exact_mod_cast mbData.1)
        (by exact_mod_cast upperNonnegative) maData.2 mbData.2 squareBound
    · rw [lengthValue] at slopeInside
      dsimp only
      have bound := slopeInside.2
      convert bound using 1
      field_simp [ne_of_gt scale_pos]

#print axioms mode_admitted

end Navier.FreeSurfaceGeometrySource.AdmissionMode
