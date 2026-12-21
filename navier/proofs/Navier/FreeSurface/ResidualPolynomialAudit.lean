import Lean
import Navier.FreeSurface.ResidualPolynomialRegressions

/-! Type and value closure of the source polynomial helper contracts. -/

namespace Navier.FreeSurface.ResidualPolynomialAudit

open Lean Elab Command

set_option maxHeartbeats 10000000

private def references (c : ConstantInfo) : NameSet :=
  c.type.getUsedConstantsAsSet ++ match c.value? (allowOpaque := true) with
    | some body => body.getUsedConstantsAsSet
    | none => {}

private def closure (env : Environment) (fuel : Nat) (pending : List Name)
    (seen : NameSet := {}) : Except String NameSet :=
  match pending with
  | [] => .ok seen
  | n :: rest =>
    match fuel with
    | 0 => .error "polynomial dependency audit exhausted its finite traversal bound"
    | fuel + 1 =>
      if seen.contains n then closure env fuel rest seen
      else match env.find? n with
        | none => .error s!"missing polynomial dependency: {n}"
        | some c => closure env fuel ((references c).toList ++ rest) (seen.insert n)

syntax "#audit_residual_polynomial" : command

elab_rules : command
  | `(#audit_residual_polynomial) => do
    let env ← getEnv
    let modules := ["Navier.FreeSurface.ResidualPolynomial",
      "Navier.FreeSurface.ResidualPolynomialRegressions"]
    let owned := env.constants.toList.filterMap fun (n, _) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some n else none
    unless !owned.isEmpty do throwError "empty polynomial source inventory"
    for moduleName in modules do
      unless owned.any (fun n => match env.getModuleIdxFor? n with
        | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "missing polynomial source module: {moduleName}"
    let dependencies ← match closure env 6000000 owned with
      | .ok names => pure names
      | .error error => throwError error
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    let mut axioms : List String := []
    let mut opaqueBodies : List String := []
    let mut rows : Array Json := #[]
    for n in dependencies.toList do
      let some c := env.find? n | throwError "polynomial dependency disappeared: {n}"
      if c.isUnsafe || c.isPartial then throwError "unsafe or partial polynomial dependency: {n}"
      match c with
      | .axiomInfo _ =>
        unless allowed.contains n do throwError "unapproved polynomial axiom: {n}"
        axioms := n.toString :: axioms
      | .opaqueInfo _ =>
        unless (c.value? (allowOpaque := true)).isSome do
          throwError "unavailable polynomial dependency body: {n}"
        opaqueBodies := n.toString :: opaqueBodies
      | _ => pure ()
    for n in owned do
      let some c := env.find? n | throwError "polynomial declaration disappeared: {n}"
      let statement ← liftTermElabM <| withOptions (fun options =>
        ((options.setBool `pp.fullNames true).setBool `pp.universes true).setBool `pp.proofs true)
        (Meta.ppExpr c.type)
      rows := rows.push (Json.mkObj [
        ("name", toJson n.toString), ("statement", toJson statement.pretty),
        ("type_constants", toJson (c.type.getUsedConstantsAsSet.toList.map Name.toString)),
        ("value_constants", toJson (match c.value? (allowOpaque := true) with
          | some body => body.getUsedConstantsAsSet.toList.map Name.toString
          | none => []))])
    let contacts := ([
      "Navier.FreeSurface.ResidualPolynomial.zero_spec",
      "Navier.FreeSurface.ResidualPolynomial.clone_spec",
      "Navier.FreeSurface.ResidualPolynomial.auxiliary_body_spec",
      "Navier.FreeSurface.ResidualPolynomial.auxiliary_loop_spec",
      "Navier.FreeSurface.ResidualPolynomial.auxiliary_spec",
      "Navier.FreeSurface.ResidualPolynomial.primitive_body_spec",
      "Navier.FreeSurface.ResidualPolynomial.primitive_loop_spec",
      "Navier.FreeSurface.ResidualPolynomial.primitive_spec",
      "Navier.FreeSurface.ResidualPolynomial.add_scaled_body_spec",
      "Navier.FreeSurface.ResidualPolynomial.add_scaled_loop_spec",
      "Navier.FreeSurface.ResidualPolynomial.add_scaled_spec",
      "Navier.FreeSurface.ResidualPolynomial.add_scaled_rational_success",
      "Navier.FreeSurface.ResidualPolynomial.subtract_spec",
      "Navier.FreeSurface.ResidualPolynomial.subtract_rational_success",
      "Navier.FreeSurface.ResidualPolynomial.primitive_forward_rational",
      "Navier.FreeSurface.ResidualPolynomial.primitive_backward_rational",
      "Navier.FreeSurface.ResidualPolynomial.primitive_lcm_divisible",
      "Navier.FreeSurface.ResidualPolynomial.refusal_prefix_suffix",
      "Navier.FreeSurface.ResidualPolynomialRegressions.i64_min_auxiliary_source",
      "Navier.FreeSurface.ResidualPolynomialRegressions.all_zero_auxiliary_source",
      "Navier.FreeSurface.ResidualPolynomialRegressions.signed_cancellation_source",
      "Navier.FreeSurface.ResidualPolynomialRegressions.nonconstant_forward_backward_source",
      "Navier.FreeSurface.ResidualPolynomialRegressions.degree_ten_to_eleven_source",
      "Navier.FreeSurface.ResidualPolynomialRegressions.omitted_top_degree_source_refusal",
      "Navier.FreeSurface.ResidualPolynomialRegressions.degree_seven_to_eleven_after_four_source",
      "Navier.FreeSurface.ResidualPolynomialRegressions.exact_lcm_factors",
      "Navier.FreeSurface.ResidualPolynomialRegressions.exact_lcm_source_factors",
      "Navier.FreeSurface.ResidualPolynomialRegressions.add_scaled_success",
      "Navier.FreeSurface.ResidualPolynomialRegressions.add_scaled_nonempty_prefix_refusal"
      ] : List String).map String.toName
    for n in contacts do
      unless dependencies.contains n do throwError "missing polynomial source contact: {n}"
    let report := Json.mkObj [
      ("status", toJson "pass"), ("modules", toJson modules),
      ("owned_count", toJson owned.length), ("owned", Json.arr rows),
      ("closure_count", toJson dependencies.size),
      ("dependencies", toJson (dependencies.toList.map Name.toString)),
      ("axioms", toJson axioms), ("opaque_bodies", toJson opaqueBodies),
      ("contacts", toJson (contacts.map Name.toString)),
      ("scope", toJson "All five emitted polynomial helpers and generated loops; native authority and whole-evaluator soundness remain open.")]
    if let some path ← liftIO (IO.getEnv "NAVIER_RESIDUAL_POLYNOMIAL_AUDIT") then
      unless path.startsWith "/Volumes/helio/" do throwError "polynomial audit output must be on Helio"
      liftIO <| IO.FS.writeFile path report.pretty

#audit_residual_polynomial

end Navier.FreeSurface.ResidualPolynomialAudit
