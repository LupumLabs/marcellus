import Navier.FreeSurfaceGeometrySource.Quality
import Navier.FreeSurfaceGeometrySource.Flow

/-! A Some result from the actual quality leaf requires the native existence
bit and every actual width/normal/chord call. None and checked errors grant no
First proposition. This is result soundness, separate from typed totality. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.QualifyLeaf

open free_surface.geometry Arithmetic SearchMeaning State Flow
open Navier.FreeSurface.PhaseSource (arrayWord)

theorem some_sound {query : Query} {state : search.Search} {gradient : Array Interval 2#usize}
    {established : Bool} {first : First} {returnedWidth : I128}
    (facts : Facts query) (invariant : Invariant query state)
    (existence : established = true → Exists query state.current.interval)
    (gradientInside : ∀ parameter, In state.current.interval parameter → ∀ axis,
      Contains (arrayWord gradient axis) (Calculus.slopeAlong query.graph query.words axis parameter))
    (called : search.qualify query { state.current with existence := established } gradient =
      ok (.Ok (some first, returnedWidth))) : Certificates.FirstSound query first := by
  simp only [search.qualify] at called
  obtain ⟨width, widthCall, tail⟩ := continued called (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Arrays.read0] at tail
  obtain ⟨gradientWidth0, gradientWidthCall0, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok, Arrays.read1] at tail
  obtain ⟨gradientWidth1, gradientWidthCall1, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok, lift] at tail
  obtain ⟨gradientChord, gradientChordCall, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  by_cases existsBit : established = true
  · rw [if_pos existsBit] at tail
    by_cases widthAdmitted : width <= query.requirements.«parameter»
    · rw [if_pos widthAdmitted] at tail
      by_cases gradientAdmitted : gradientChord <= query.requirements.normal
      · rw [if_pos gradientAdmitted] at tail
        obtain ⟨normal, normalCall, tail⟩ := continued tail (by
          intro failure
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
        simp only [bind_tc_ok, Arrays.read3_0] at tail
        obtain ⟨normalWidth0, normalWidthCall0, tail⟩ := continued tail (by
          intro failure
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
        simp only [bind_tc_ok, Arrays.read3_1] at tail
        obtain ⟨normalWidth1, normalWidthCall1, tail⟩ := continued tail (by
          intro failure
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
        simp only [bind_tc_ok, Arrays.read3_2] at tail
        obtain ⟨normalWidth2, normalWidthCall2, tail⟩ := continued tail (by
          intro failure
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
        simp only [bind_tc_ok] at tail
        obtain ⟨chord, chordCall, tail⟩ := continued tail (by
          intro failure
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
        simp only [bind_tc_ok] at tail
        by_cases chordAdmitted : chord <= query.requirements.normal
        · simp only [if_pos chordAdmitted, Result.ok.injEq, core.result.Result.Ok.injEq,
            Prod.mk.injEq, Option.some.injEq] at tail
          obtain ⟨sameFirst, sameWidth⟩ := tail
          rw [← sameFirst]
          exact Quality.qualified facts invariant (existence existsBit) gradientInside widthCall normalCall
            normalWidthCall0 normalWidthCall1 normalWidthCall2 chordCall (by scalar_tac) (by scalar_tac)
        · simp [chordAdmitted] at tail
      · simp [gradientAdmitted] at tail
    · simp [widthAdmitted] at tail
  · simp [existsBit] at tail

#print axioms some_sound

end Navier.FreeSurfaceGeometrySource.QualifyLeaf
