import Lean
import Navier.FreeSurface.PiecewisePolynomialRegressions

/-! Transitive type/value audit of the mathematical packet model and controls.
This is not an audit of a Rust translation or of native returned arithmetic.
-/

namespace Navier.FreeSurface.PiecewisePolynomialAudit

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
    | 0 => .error "piecewise polynomial dependency traversal exhausted its bound"
    | fuel + 1 =>
      if seen.contains n then closure env fuel rest seen
      else match env.find? n with
        | none => .error s!"missing piecewise polynomial dependency: {n}"
        | some c => closure env fuel ((references c).toList ++ rest) (seen.insert n)

syntax "#audit_piecewise_polynomial" : command

elab_rules : command
  | `(#audit_piecewise_polynomial) => do
    let env ← getEnv
    let modules := ["Navier.FreeSurface.PiecewisePolynomial",
      "Navier.FreeSurface.PiecewisePolynomialIntegral",
      "Navier.FreeSurface.PiecewisePolynomialRegressions"]
    let owned := env.constants.toList.filterMap fun (n, _) => do
      let index ← env.getModuleIdxFor? n
      if modules.contains env.header.moduleNames[index.toNat]!.toString then some n else none
    for moduleName in modules do
      unless owned.any (fun n => match env.getModuleIdxFor? n with
        | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
        | none => false) do throwError "missing piecewise polynomial module: {moduleName}"
    let dependencies ← match closure env 6000000 owned with
      | .ok names => pure names
      | .error error => throwError error
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    let mut axioms : List String := []
    for n in dependencies.toList do
      let some c := env.find? n | throwError "piecewise dependency disappeared: {n}"
      if c.isUnsafe || c.isPartial then throwError "unsafe or partial piecewise dependency: {n}"
      match c with
      | .axiomInfo _ =>
        unless allowed.contains n do throwError "unapproved piecewise axiom: {n}"
        axioms := n.toString :: axioms
      | .opaqueInfo _ =>
        unless (c.value? (allowOpaque := true)).isSome do
          throwError "unavailable piecewise dependency body: {n}"
      | _ => pure ()
    let roots := [
      ``PiecewisePolynomial.local_expansion,
      ``PiecewisePolynomial.local_moment,
      ``PiecewisePolynomial.dense_weighted_moment,
      ``PiecewisePolynomial.dense_product_moment,
      ``PiecewisePolynomial.primitive_derivative,
      ``PiecewisePolynomial.prefix_step,
      ``PiecewisePolynomial.Field.integrated_derivative_join,
      ``PiecewisePolynomial.integral_dense_product,
      ``PiecewisePolynomial.jet_hasDerivAt,
      ``PiecewisePolynomial.Field.integrated_join_contDiff,
      ``PiecewisePolynomialRegressions.signed_square_moment,
      ``PiecewisePolynomialRegressions.independent_constant_breaks_join,
      ``PiecewisePolynomialRegressions.one_element_old_trace_free_cubic,
      ``PiecewisePolynomialRegressions.original_width_controls_jet]
    for n in roots do
      unless dependencies.contains n do throwError "missing piecewise mathematical root: {n}"
    let report := Json.mkObj [
      ("status", toJson "pass"), ("modules", toJson modules),
      ("owned_count", toJson owned.length), ("closure_count", toJson dependencies.size),
      ("axioms", toJson axioms), ("roots", toJson (roots.map Name.toString)),
      ("owned", toJson (owned.map Name.toString)),
      ("dependencies", toJson (dependencies.toList.map Name.toString)),
      ("scope", toJson "Rational Q32 mesh/shared-node bubble denotation, exact local integrals and primitives, normalized-depth jets, adjacent C1 gluing. No native-return/source-translation or continuum residual theorem.")]
    if let some path ← liftIO (IO.getEnv "NAVIER_PIECEWISE_POLYNOMIAL_AUDIT") then
      unless path.startsWith "/private/tmp/" || path.startsWith "/Volumes/helio/rs-tgt/" do
        throwError "piecewise audit output must be in the permitted scratch scope"
      liftIO <| IO.FS.writeFile path report.pretty
    logInfo m!"PIECEWISE_POLYNOMIAL_AUDIT_PASS owned={owned.length} closure={dependencies.size} axioms={axioms}"

#audit_piecewise_polynomial

end Navier.FreeSurface.PiecewisePolynomialAudit
