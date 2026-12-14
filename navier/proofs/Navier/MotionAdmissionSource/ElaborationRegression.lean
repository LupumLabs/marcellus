-- The scan always checks types and values; native runs also retain its report.
import Lean
import Navier.Verification.MotionAdmissionAudit

namespace MotionDependencyCheck

open Lean Elab Command

private partial def reachable (env : Environment) (pending : List Name)
    (seen : NameSet := {}) : NameSet :=
  match pending with
  | [] => seen
  | constantName :: rest =>
    if seen.contains constantName then reachable env rest seen
    else
      let dependencies := match env.find? constantName with
        | some info => info.getUsedConstantsAsSet.toList
        | none => []
      reachable env (dependencies ++ rest) (seen.insert constantName)

syntax "#check_motion_dependencies " "[" ident,* "]" : command

elab_rules : command
  | `(#check_motion_dependencies [$roots:ident,*]) => do
    let env ← getEnv
    let selected := `NavierMotionAdmissionSource.core.option.Option.expect
    let constructor := `NavierMotionAdmissionSource.reference.history.CircleMotion.new
    let library := `Aeneas.Std.core.option.Option.expect
    let foreign := `NavierMotionAdmissionSource.core.option.expect_failed
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    match env.find? selected with
    | some (.defnInfo _) => pure ()
    | _ => throwError "actual source expect is not a definition"
    let some constructorInfo := env.find? constructor |
      throwError "actual constructor is missing"
    unless constructorInfo.getUsedConstantsAsSet.contains selected do
      throwError "actual constructor does not directly call actual expect"
    let mut union : NameSet := {}
    let mut rows : Array Json := #[]
    for root in roots.getElems do
      let constantName := root.getId
      let some info := env.find? constantName | throwError "missing audited root {constantName}"
      let all := reachable env [constantName]
      for constant in all.toList do
        union := union.insert constant
      if all.contains library then throwError "library expect reachable from {constantName}"
      if all.contains foreign then throwError "foreign expect_failed reachable from {constantName}"
      let axioms := all.toList.filter fun constant => match env.find? constant with
        | some (.axiomInfo _) => true
        | _ => false
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "unexpected reachable axiom {axiomName} from {constantName}"
      if constantName == selected then
        unless axioms.length == 1 && axioms.contains ``propext do
          throwError "actual expect axiom closure changed"
      if constantName == constructor then
        unless axioms.length == 3 && allowed.all axioms.contains do
          throwError "actual constructor axiom closure changed"
      rows := rows.push <| Json.mkObj [
        ("root", toJson constantName.toString),
        ("direct_constants", toJson (info.getUsedConstantsAsSet.toList.map Name.toString)),
        ("reachable_constant_count", toJson all.size),
        ("axioms", toJson (axioms.map Name.toString)),
        ("actual_expect_reachable", toJson (all.contains selected)),
        ("library_expect_reachable", toJson (all.contains library)),
        ("foreign_expect_failed_reachable", toJson (all.contains foreign))]
    let result := Json.mkObj [
      ("status", toJson "strict-motion-type-and-value-dependencies"),
      ("checks_type_and_value_dependencies", toJson true),
      ("actual_constructor_direct_expect", toJson true),
      ("joined_foreign_declared", toJson (env.find? foreign).isSome),
      ("raw_foreign_template_inventoried_separately", toJson true),
      ("roots", Json.arr rows),
      ("union_transitive_type_and_value_constants", toJson (union.toList.map Name.toString))]
    if let some outputPath ← liftIO <| IO.getEnv "NAVIER_MOTION_DEPENDENCY_REPORT" then
      liftIO <| IO.FS.writeFile outputPath (result.pretty ++ "\n")

end MotionDependencyCheck

#check_motion_dependencies [
  NavierMotionAdmissionSource.core.option.Option.expect,
  NavierMotionAdmissionSource.core.option.Option.ok_or,
  NavierMotionAdmissionSource.reference.history.CircleMotion.new,
  Navier.Verification.MotionAdmission.WordsAdmitted,
  Navier.Verification.MotionAdmission.refusal,
  Navier.Verification.MotionAdmission.refusal_none_iff,
  Navier.Verification.MotionAdmission.refusal_nonfinite_length,
  Navier.Verification.MotionAdmission.refusal_negative_length,
  Navier.Verification.MotionAdmission.refusal_zero_length,
  Navier.Verification.MotionAdmission.refusal_nonfinite_velocity,
  Navier.Verification.MotionAdmission.Encoding,
  Navier.Verification.MotionAdmission.ResultSpec,
  Navier.Verification.MotionAdmission.encoding_motion_inputs,
  Navier.Verification.MotionAdmission.encoding_half_period_positive,
  Navier.Verification.MotionAdmission.encoding_modulus_twice_half_period,
  Navier.Verification.MotionAdmission.decoded33_capacity,
  Navier.Verification.MotionAdmission.decoded33_success,
  Navier.Verification.MotionAdmission.shifted66_capacity,
  Navier.Verification.MotionAdmission.modulus_placement_success,
  Navier.Verification.MotionAdmission.half_period_placement_success,
  Navier.Verification.MotionAdmission.placements_nonzero,
  Navier.Verification.MotionAdmission.circumference_decoder_spec,
  Navier.Verification.MotionAdmission.circumference_decoder_admitted,
  Navier.Verification.MotionAdmission.circumference_decoding_success,
  Navier.Verification.MotionAdmission.velocity_decoder_admitted,
  Navier.Verification.MotionAdmission.actual_new,
  Navier.Verification.MotionAdmission.actual_expect_some,
  Navier.Verification.MotionAdmission.actual_expect_none,
  Navier.Verification.MotionAdmission.actual_new_spec,
  Navier.Verification.MotionAdmission.actual_new_total,
  Navier.Verification.MotionAdmission.actual_new_ne_fail,
  Navier.Verification.MotionAdmission.actual_new_no_capacity,
  Navier.Verification.MotionAdmission.actual_expect_after_placement,
  Navier.Verification.MotionAdmission.actual_new_error_iff,
  Navier.Verification.MotionAdmission.actual_new_success_iff,
  Navier.Verification.MotionAdmission.actual_new_encoding,
  Navier.Verification.MotionAdmission.actual_new_exact_fields,
  Navier.Verification.MotionAdmission.actual_new_admitted,
  Navier.Verification.MotionAdmission.actual_new_motion_inputs,
  Navier.Verification.MotionAdmission.actual_new_defect_total,
  Navier.Verification.MotionAdmission.actual_new_after_delay_total,
  Navier.Verification.MotionAdmissionRegressions.positive_zero_length_priority,
  Navier.Verification.MotionAdmissionRegressions.negative_zero_length_priority,
  Navier.Verification.MotionAdmissionRegressions.zero_before_invalid_velocity,
  Navier.Verification.MotionAdmissionRegressions.negative_finite_length_priority,
  Navier.Verification.MotionAdmissionRegressions.negative_infinity_length_priority,
  Navier.Verification.MotionAdmissionRegressions.nan_length_priority,
  Navier.Verification.MotionAdmissionRegressions.positive_length_invalid_velocity,
  Navier.Verification.MotionAdmissionRegressions.positive_zero_velocity_decoder,
  Navier.Verification.MotionAdmissionRegressions.negative_zero_velocity_decoder,
  Navier.Verification.MotionAdmissionRegressions.negative_velocity_decoder,
  Navier.Verification.MotionAdmissionRegressions.minimum_subnormal_words_admitted,
  Navier.Verification.MotionAdmissionRegressions.maximum_finite_words_admitted,
  Navier.Verification.MotionAdmissionRegressions.minimum_subnormal_decoding,
  Navier.Verification.MotionAdmissionRegressions.maximum_finite_decoding,
  Navier.Verification.MotionAdmissionRegressions.minimum_subnormal_scaling,
  Navier.Verification.MotionAdmissionRegressions.actual_positive_zero_length_priority,
  Navier.Verification.MotionAdmissionRegressions.actual_negative_zero_length_priority,
  Navier.Verification.MotionAdmissionRegressions.actual_zero_before_invalid_velocity,
  Navier.Verification.MotionAdmissionRegressions.actual_negative_zero_before_invalid_velocity,
  Navier.Verification.MotionAdmissionRegressions.actual_negative_finite_length_priority,
  Navier.Verification.MotionAdmissionRegressions.actual_negative_before_invalid_velocity,
  Navier.Verification.MotionAdmissionRegressions.actual_negative_infinity_length_priority,
  Navier.Verification.MotionAdmissionRegressions.actual_nan_length_priority,
  Navier.Verification.MotionAdmissionRegressions.actual_positive_length_invalid_velocity,
  Navier.Verification.MotionAdmissionRegressions.actual_positive_length_nan_velocity,
  Navier.Verification.MotionAdmissionRegressions.actual_positive_zero_velocity,
  Navier.Verification.MotionAdmissionRegressions.actual_negative_zero_velocity,
  Navier.Verification.MotionAdmissionRegressions.actual_negative_velocity,
  Navier.Verification.MotionAdmissionRegressions.actual_minimum_subnormal,
  Navier.Verification.MotionAdmissionRegressions.actual_maximum_finite,
  Navier.Verification.MotionAdmissionRegressions.actual_all_raw_capacity_branches_unreachable
]
