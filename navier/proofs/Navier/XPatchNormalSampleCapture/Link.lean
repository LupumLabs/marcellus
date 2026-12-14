import Navier.XPatchNormalSampleCapture.Funs
import Navier.XPatchNormalSampleCapture.Observation

open Aeneas Aeneas.Std Result WP
open NavierArithmeticSource.reference.triple (Row Term evaluate)
open NavierRadauEndpointTermsCapture.cartesian.stokes3.radau (PreparedRadauTransport3)
open NavierXPatchNormalSampleCapture.cartesian.stokes3.stress.patch (PatchTraction3)
open Navier.RadauEndpointTermsCapture
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)
open Navier.Grid3 FaceTable
open Navier.Grid3Source

set_option autoImplicit false
set_option exponentiation.threshold 8192

namespace Navier.XPatchNormalSampleCapture

open NavierXPatchNormalSampleCapture.cartesian.stokes3.stress.patch
open NavierXPatchNormalSampleCapture.cartesian.grid3
open NavierXPatchNormalSampleCapture.cartesian.grid3.stress

noncomputable section

private theorem get_vec_some {T : Type} (vec : alloc.vec.Vec T) (index : Usize)
    (inside : index.val < vec.val.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) (alloc.vec.Vec.deref vec) index =
      ok (some (vec.val[index.val]'inside)) := by
  change ok vec.val[index.val]? = _
  rw [List.getElem?_eq_getElem inside]

private theorem get_vec_none {T : Type} (vec : alloc.vec.Vec T) (index : Usize)
    (outside : vec.val.length ≤ index.val) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) (alloc.vec.Vec.deref vec) index =
      ok none := by
  change ok vec.val[index.val]? = _
  rw [List.getElem?_eq_none_iff.mpr outside]

private theorem array_zero {T : Type} (values : Array T 3#usize) :
    Array.index_usize values 0#usize = ok (values.val[0]'(by simp)) := by
  obtain ⟨_, called, same⟩ := spec_imp_exists (Array.index_usize_spec values 0#usize (by scalar_tac))
  have zero : (0#usize).val = 0 := by scalar_tac
  simpa only [same, zero] using called

private theorem axis_ne_x (axis : Axis3) :
    core.cmp.PartialEq.ne.trait_default Axis3.Insts.CoreCmpPartialEqAxis3 axis Axis3.X =
      ok (match axis with | .X => false | .Y => true | .Z => true) := by
  cases axis <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    NavierGrid3Source.cartesian.grid3.Axis3.Insts.CoreCmpPartialEqAxis3.eq,
    NavierGrid3Source.cartesian.grid3.Axis3.read_discriminant]

private theorem one_word :
    normal_sample.ONE = NavierArithmeticSource.reference.momentum.ONE := by
  rw [Navier.SourceProofs.Arithmetic.MomentumAssembly.one_bits]
  unfold normal_sample.ONE
  rfl

theorem terms_match (words : XPatchNormalSample.Words) :
    normal_sample.terms words.sample words.pressure words.viscosity words.inverse
      words.positiveVelocity words.negativeVelocity = ok (XPatchNormalSample.terms words) := by
  unfold normal_sample.terms
  rw [one_word]
  rfl

theorem wrong_axis_returns_none (obs : PatchTraction3) (cell : Usize)
    (axis : obs.patch.axis ≠ Axis3.X) :
    normal_sample.select_terms obs cell = ok none := by
  cases direction : obs.patch.axis
  · exact False.elim (axis direction)
  · simp only [normal_sample.select_terms,
      NavierXPatchNormalSampleCapture.cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.axis,
      direction, bind_tc_ok, axis_ne_x, if_true]
  · simp only [normal_sample.select_terms,
      NavierXPatchNormalSampleCapture.cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.axis,
      direction, bind_tc_ok, axis_ne_x, if_true]

theorem missing_sample_returns_none (obs : PatchTraction3) (cell : Usize)
    (outside : obs.samples.val.length ≤ cell.val) :
    normal_sample.select_terms obs cell = ok none := by
  by_cases axis : obs.patch.axis = Axis3.X
  · simp only [normal_sample.select_terms,
      NavierXPatchNormalSampleCapture.cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.axis,
      axis, bind_tc_ok, axis_ne_x, Bool.false_eq_true, if_false, get_vec_none _ _ outside,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  · exact wrong_axis_returns_none obs cell axis

theorem selected_terms (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (obs : PatchTraction3) (fits : ObservationFits p obs) (cell : Cells (sourceLayout p)) :
    normal_sample.select_terms obs (wordOfFin (sourceLayout p).cells cell) =
      ok (some (XPatchNormalSample.terms
        (XPatchNormalSample.preparedWords p inputs cell (sampleWords p obs fits cell)))) := by
  let grid := sourceLayout p
  let index := wordOfFin grid.cells cell
  let pair := StressIncidence.pair grid inputs.admitted cell 0 0 false
  have sample := get_vec_some obs.samples index (by
    rw [wordOfFin_val, fits.samples]
    exact cell.isLt)
  have pressure := get_vec_some p.candidate.pressure.values index (by
    rw [wordOfFin_val, show p.candidate.pressure.values.val.length = grid.cells.val from
      inputs.pressureLength 1]
    exact cell.isLt)
  have positive := get_vec_some p.candidate.velocity.values pair.positive (by
    rw [inputs.velocity.endpoint]
    exact (StressIncidence.positiveIndex grid inputs.admitted cell 0 0 false).isLt)
  have negative := get_vec_some p.candidate.velocity.values pair.negative (by
    rw [inputs.velocity.endpoint]
    exact (StressIncidence.negativeIndex grid inputs.admitted cell 0 0 false).isLt)
  have pairCall :
      Grid3.stress_velocity_pair p.candidate.velocity.operator.grid index Axis3.X Axis3.X false =
        ok (some pair) :=
    XPatchNormalSample.prepared_pair p inputs cell
  let words := XPatchNormalSample.preparedWords p inputs cell (sampleWords p obs fits cell)
  have matched := terms_match words
  dsimp only [index, grid, pair] at sample pressure positive negative pairCall
  simp only [normal_sample.select_terms,
    NavierXPatchNormalSampleCapture.cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.axis,
    fits.axis, bind_tc_ok, axis_ne_x, Bool.false_eq_true, if_false,
    sample, core.option.Option.Insts.CoreOpsTry_traitTry.branch, fits.frame, pairCall,
    pressure, NavierXPatchNormalSampleCapture.core.f64.F64.to_bits,
    NavierSource.core.f64.F64.to_bits,
    NavierGrid3Source.cartesian.grid3.stress.StressDifference3.impl.positive, positive,
    NavierGrid3Source.cartesian.grid3.stress.StressDifference3.impl.negative, negative,
    NavierGrid3Source.cartesian.grid3.Axis3.index, array_zero, wordOfFin_val]
  change (do
    let selected ← normal_sample.terms words.sample words.pressure words.viscosity words.inverse
      words.positiveVelocity words.negativeVelocity
    ok (some selected)) = _
  simp only [matched, bind_tc_ok]
  rfl

private theorem clone_returns (value : NavierArithmeticSource.reference.Register 99#usize) :
    NavierArithmeticSource.reference.Register.Insts.CoreCloneClone.clone value = ok value := by
  obtain ⟨limbs, called, same⟩ := spec_imp_exists
    (core.array.CloneArray.clone_spec core.clone.CloneU64 value.limbs (by intros; rfl))
  rw [NavierArithmeticSource.reference.Register.Insts.CoreCloneClone.clone, called]
  simp only [bind_tc_ok, ← same]

theorem evaluates_selected (obs : PatchTraction3) (cell : Usize)
    (terms : Array Term 6#usize) (row : Row)
    (selected : normal_sample.select_terms obs cell = ok (some terms))
    (called : evaluate terms.to_slice = ok (.Ok row)) :
    normal_sample.evaluate obs cell = ok (.Ok (some (row.negative, row.numerator))) := by
  simp only [normal_sample.evaluate, selected, bind_tc_ok, lift, called,
    core.result.Result.Insts.CoreOpsTry.branch,
    NavierArithmeticSource.reference.triple.Row.impl.negative,
    NavierArithmeticSource.reference.triple.Row.impl.numerator, clone_returns]

theorem evaluates_none (obs : PatchTraction3) (cell : Usize)
    (selected : normal_sample.select_terms obs cell = ok none) :
    normal_sample.evaluate obs cell = ok (.Ok none) := by
  simp only [normal_sample.evaluate, selected, bind_tc_ok]

theorem evaluates_error (obs : PatchTraction3) (cell : Usize)
    (terms : Array Term 6#usize) (error : NavierArithmeticSource.reference.triple.Error)
    (selected : normal_sample.select_terms obs cell = ok (some terms))
    (called : evaluate terms.to_slice = ok (.Err error)) :
    normal_sample.evaluate obs cell = ok (.Err error) := by
  simp only [normal_sample.evaluate, selected, bind_tc_ok, lift, called,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

private theorem returned_units (row : Row) :
    MomentumMeaning.returnedReal row = (signedUnits row.negative row.numerator : ℝ) / 2 ^ 3222 := by
  simp only [MomentumMeaning.returnedReal, signedUnits, Rat.cast_div, Rat.cast_pow,
    Rat.cast_ofNat, apply_ite, Rat.cast_neg, Rat.cast_natCast, Int.cast_neg, Int.cast_natCast]

/-- The emitted wrapper returns the actual signed sample discrepancy of the
same endpoint's exact X normal shifted by the retained native sample. -/
theorem emitted_defect (p : PreparedRadauTransport3) (inputs : PressureInputs p)
    (obs : PatchTraction3) (fits : ObservationFits p obs) (cell : Cells (sourceLayout p))
    (finite : XPatchNormalSample.FiniteWords
      (XPatchNormalSample.preparedWords p inputs cell (sampleWords p obs fits cell))) :
    ∃ negative numerator,
      normal_sample.evaluate obs (wordOfFin (sourceLayout p).cells cell) =
        ok (.Ok (some (negative, numerator))) ∧
      (signedUnits negative numerator : ℝ) / 2 ^ 3222 =
        (rationalWord (sampleWords p obs fits cell) : ℝ) -
          (XPatchNormalSample.viscousX p inputs cell - pressureValues p inputs 1 cell) := by
  obtain ⟨row, called, _⟩ := XPatchNormalSample.evaluate_returns _ finite
  refine ⟨row.negative, row.numerator,
    evaluates_selected _ _ _ row (selected_terms p inputs obs fits cell) called, ?_⟩
  rw [← returned_units row]
  exact XPatchNormalSample.prepared_sample_eq p inputs cell (sampleWords p obs fits) _ rfl row called

end
end Navier.XPatchNormalSampleCapture

/-- info: 'Navier.XPatchNormalSampleCapture.selected_terms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchNormalSampleCapture.selected_terms

/-- info: 'Navier.XPatchNormalSampleCapture.evaluates_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchNormalSampleCapture.evaluates_none

/-- info: 'Navier.XPatchNormalSampleCapture.evaluates_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchNormalSampleCapture.evaluates_error

/-- info: 'Navier.XPatchNormalSampleCapture.emitted_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchNormalSampleCapture.emitted_defect
