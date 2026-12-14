import Lean
import Navier.FreeSurface.ResidualArithmeticRegressions

/-! Complete type/value closure of the emitted graph and arithmetic foundation.
This development audit supplies no whole-evaluator successful-result theorem. -/

namespace Navier.FreeSurface.ResidualArithmeticAudit

open Lean Elab Command

set_option maxHeartbeats 24000000

private def references (info : ConstantInfo) : NameSet :=
  info.type.getUsedConstantsAsSet ++ match info.value? (allowOpaque := true) with
    | some body => body.getUsedConstantsAsSet
    | none => {}

private def closure (env : Environment) (fuel : Nat) (pending : List Name)
    (seen : NameSet := {}) : Except String NameSet :=
  match pending with
  | [] => .ok seen
  | constantName :: rest =>
    match fuel with
    | 0 => .error "residual arithmetic audit exhausted its traversal bound"
    | fuel + 1 =>
      if seen.contains constantName then closure env fuel rest seen
      else match env.find? constantName with
        | none => .error s!"missing residual arithmetic dependency {constantName}"
        | some info => closure env fuel ((references info).toList ++ rest) (seen.insert constantName)

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

syntax "#audit_residual_arithmetic" : command

elab_rules : command
  | `(#audit_residual_arithmetic) => do
    let env ← getEnv
    let modules := ["Navier.FreeSurfaceResidualSource.Types", "Navier.FreeSurfaceResidualSource.Funs",
      "Navier.FreeSurface.ResidualArithmetic", "Navier.FreeSurface.ResidualArithmeticRegressions"]
    let owned := (env.constants.toList.filterMap fun (constantName, _) => do
      let index ← env.getModuleIdxFor? constantName
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some constantName else none).mergeSort
        (fun a b => a.toString ≤ b.toString)
    unless !owned.isEmpty do throwError "empty residual arithmetic inventory"
    for moduleName in modules do
      unless owned.any (fun constantName => match env.getModuleIdxFor? constantName with
        | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "missing owned residual arithmetic module {moduleName}"
    let all ← match closure env 6000000 owned with
      | .ok names => pure names
      | .error error => throwError error
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    let mut axioms : List String := []
    let mut opaques : List String := []
    for constantName in all.toList do
      let some info := env.find? constantName | throwError "missing dependency {constantName}"
      if info.isUnsafe || info.isPartial then throwError "unsafe or partial arithmetic dependency {constantName}"
      match info with
      | .axiomInfo _ =>
        unless allowed.contains constantName do throwError "nonstandard arithmetic axiom {constantName}"
        axioms := constantName.toString :: axioms
      | .opaqueInfo _ =>
        unless (info.value? (allowOpaque := true)).isSome do throwError "unavailable opaque body {constantName}"
        opaques := constantName.toString :: opaques
      | _ => pure ()
    let mut rows : Array Json := #[]
    for constantName in owned do
      let some info := env.find? constantName | throwError "missing owned declaration {constantName}"
      let value := info.value? (allowOpaque := true)
      match info with
      | .axiomInfo _ => throwError "owned arithmetic axiom {constantName}"
      | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
        unless value.isSome do throwError "unavailable owned body {constantName}"
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throwError "unexpected owned declaration kind {constantName}"
      let some index := env.getModuleIdxFor? constantName | throwError "missing owner {constantName}"
      let statement ← liftTermElabM <| withOptions (fun options =>
        ((options.setBool `pp.fullNames true).setBool `pp.universes true).setBool `pp.proofs true)
        (Meta.ppExpr info.type)
      rows := rows.push (Json.mkObj [
        ("name", toJson constantName.toString), ("module", toJson env.header.moduleNames[index.toNat]!.toString),
        ("kind", toJson (kind info)), ("statement", toJson statement.pretty),
        ("is_unsafe", toJson info.isUnsafe), ("is_partial", toJson info.isPartial),
        ("value_available", toJson value.isSome),
        ("type_constants", toJson (info.type.getUsedConstantsAsSet.toList.map Name.toString)),
        ("value_constants", toJson (match value with
          | some body => body.getUsedConstantsAsSet.toList.map Name.toString
          | none => []))])
    let contacts : List (Name × List Name) := [
      (``ResidualArithmetic.natural_spec, [``NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.natural]),
      (``ResidualArithmetic.compare_spec, [``NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.compare,
        ``ResidualArithmetic.compare_body_eq]),
      (``ResidualArithmetic.add_spec, [``NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.add]),
      (``ResidualArithmetic.subtract_spec, [``NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.subtract,
        ``ResidualArithmetic.subtract_loop_spec]),
      (``ResidualArithmetic.mul_word_spec, [``NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.mul_word]),
      (``ResidualArithmetic.multiply_spec, [``NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.multiply,
        ``ResidualArithmetic.multiply_inner_spec, ``ResidualArithmetic.multiply_outer_spec,
        ``ResidualArithmetic.multiply_narrow_spec,
        ``NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.multiply_loop0_loop0.body,
        ``NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.multiply_loop0.body,
        ``NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.multiply_loop1.body]),
      (``ResidualArithmetic.positive_spec, [``NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.positive]),
      (``ResidualArithmetic.from_word_spec, [``NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.from_word]),
      (``ResidualArithmetic.magnitude_spec, [``NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.impl.magnitude]),
      (``ResidualArithmetic.is_negative_spec, [``NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.is_negative]),
      (``ResidualArithmetic.negate_spec, [``NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.negate]),
      (``ResidualArithmetic.signed_add_spec, [``NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.add]),
      (``ResidualArithmetic.signed_subtract_spec, [``NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.subtract]),
      (``ResidualArithmetic.signed_scale_word_spec, [``NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.scale_word]),
      (``ResidualArithmetic.signed_scale_spec, [``NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.scale,
        ``ResidualArithmetic.multiply_spec]),
      (``ResidualArithmetic.signed_multiply_spec, [``NavierFreeSurfaceResidualSource.free_surface.residual.arithmetic.Signed.multiply,
        ``ResidualArithmetic.multiply_spec]),
      (``ResidualArithmetic.multiply_refusal_iff, [``ResidualArithmetic.multiply_spec, ``ResidualArithmetic.natValue_bound]),
      (``ResidualArithmetic.signed_scale_refusal_iff, [``ResidualArithmetic.signed_scale_spec, ``ResidualArithmetic.signedValue_abs])]
    let mut checkedContacts : Array Json := #[]
    for (root, required) in contacts do
      unless owned.contains root do throwError "arithmetic contract outside owned inventory {root}"
      let reached ← match closure env 6000000 [root] with
        | .ok names => pure names
        | .error error => throwError error
      for dependency in required do
        unless reached.contains dependency do throwError "arithmetic contract {root} misses {dependency}"
      checkedContacts := checkedContacts.push (Json.mkObj [
        ("root", toJson root.toString), ("required", toJson (required.map Name.toString)),
        ("reachable_count", toJson reached.size)])
    let report := Json.mkObj [
      ("status", toJson "pass"), ("scope", toJson "emitted graph and arithmetic foundation; development evidence"),
      ("whole_evaluator_successful_result_proved", toJson false),
      ("checks_type_and_value_dependencies", toJson true), ("owned_modules", toJson modules),
      ("owned_count", toJson owned.length), ("owned_declarations", Json.arr rows),
      ("closure_count", toJson all.size), ("dependencies", toJson (all.toList.map Name.toString)),
      ("allowed_axioms", toJson (allowed.map Name.toString)), ("actual_axioms", toJson axioms),
      ("opaque_bodies_available", toJson opaques), ("source_contacts", Json.arr checkedContacts),
      ("actual_import_modules", toJson (env.header.moduleNames.toList.map Name.toString |>.mergeSort (· ≤ ·)))]
    if let some destination ← liftIO (IO.getEnv "NAVIER_RESIDUAL_ARITHMETIC_REPORT") then
      let file := System.FilePath.mk destination
      unless file.isAbsolute do throwError "residual arithmetic report path must be absolute"
      if ← liftIO file.pathExists then throwError "residual arithmetic report already exists"
      liftIO (IO.FS.writeFile file (report.pretty ++ "\n"))

#audit_residual_arithmetic

end Navier.FreeSurface.ResidualArithmeticAudit
