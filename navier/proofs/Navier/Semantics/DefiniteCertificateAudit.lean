import Lean.Util.CollectAxioms
import Navier.Semantics.DefiniteCertificate

/-! Exact owned declaration, body, safety and axiom census for the
definiteness certificate of an interval Hermitian matrix. Generated structure
machinery (recursors, `noConfusion`, injectivity and size lemmas) is census
checked but kept out of the public inventory. -/

namespace Navier.Semantics.DefiniteCertificateAudit

open Lean Elab Command

set_option autoImplicit false

run_cmd do
  let env ← getEnv
  let moduleName := `Navier.Semantics.DefiniteCertificate
  let owned := env.constants.toList.filterMap fun (declName, constInfo) => do
    let index ← env.getModuleIdxFor? declName
    if env.header.moduleNames[index.toNat]! == moduleName then some (declName, constInfo) else none
  if owned.isEmpty then throwError "definite certificate module absent"
  let expected := ["Navier.Semantics.DefiniteCertificate.cross_re_ge",
    "Navier.Semantics.DefiniteCertificate.diagonal_re",
    "Navier.Semantics.DefiniteCertificate.hermitian_nonneg_of_dominant",
    "Navier.Semantics.DefiniteCertificate.crossRe",
    "Navier.Semantics.DefiniteCertificate.crossIm",
    "Navier.Semantics.DefiniteCertificate.gram",
    "Navier.Semantics.DefiniteCertificate.spread",
    "Navier.Semantics.DefiniteCertificate.abs_sub_le_spread",
    "Navier.Semantics.DefiniteCertificate.Certificate",
    "Navier.Semantics.DefiniteCertificate.Certificate.mk",
    "Navier.Semantics.DefiniteCertificate.Certificate.floor",
    "Navier.Semantics.DefiniteCertificate.Certificate.reLo",
    "Navier.Semantics.DefiniteCertificate.Certificate.reHi",
    "Navier.Semantics.DefiniteCertificate.Certificate.imLo",
    "Navier.Semantics.DefiniteCertificate.Certificate.imHi",
    "Navier.Semantics.DefiniteCertificate.Certificate.Lr",
    "Navier.Semantics.DefiniteCertificate.Certificate.Li",
    "Navier.Semantics.DefiniteCertificate.Certificate.D",
    "Navier.Semantics.DefiniteCertificate.Certificate.off",
    "Navier.Semantics.DefiniteCertificate.Certificate.demand",
    "Navier.Semantics.DefiniteCertificate.Certificate.residualFloor",
    "Navier.Semantics.DefiniteCertificate.Certificate.Checks",
    "Navier.Semantics.DefiniteCertificate.Certificate.Encloses",
    "Navier.Semantics.DefiniteCertificate.Certificate.multiplier",
    "Navier.Semantics.DefiniteCertificate.Certificate.unit",
    "Navier.Semantics.DefiniteCertificate.Certificate.factor",
    "Navier.Semantics.DefiniteCertificate.Certificate.product",
    "Navier.Semantics.DefiniteCertificate.Certificate.product_apply",
    "Navier.Semantics.DefiniteCertificate.Certificate.sum_range_of_vanish",
    "Navier.Semantics.DefiniteCertificate.Certificate.unit_vanish",
    "Navier.Semantics.DefiniteCertificate.Certificate.product_lower",
    "Navier.Semantics.DefiniteCertificate.Certificate.product_diagonal",
    "Navier.Semantics.DefiniteCertificate.Certificate.product_posSemidef",
    "Navier.Semantics.DefiniteCertificate.Certificate.residual_lower_le",
    "Navier.Semantics.DefiniteCertificate.Certificate.demand_eq",
    "Navier.Semantics.DefiniteCertificate.Certificate.certificate_nonneg",
    "Navier.Semantics.DefiniteCertificate.Certificate.certificate_posSemidef",
    "Navier.Semantics.DefiniteCertificate.Certificate.pencil_le_of_certificate"]
  let generated (declName : Name) (constInfo : ConstantInfo) : Bool :=
    let last := declName.getString!
    declName.isInternal || constInfo matches .recInfo _ || isAuxRecursor env declName ||
      isNoConfusion env declName || last == "noConfusionType" || last == "injEq" ||
      last == "inj" || last == "ctorIdx" || last == "sizeOf_spec" || last == "eq_def" || last.startsWith "eq_"
  let publicNames := owned.filterMap fun (declName, constInfo) =>
    if !generated declName constInfo && moduleName.isPrefixOf declName then
      some declName.toString
    else none
  let extra := publicNames.filter fun name => !expected.contains name
  let missing := expected.filter fun name => !publicNames.contains name
  unless extra.isEmpty && missing.isEmpty do
    throwError "definite certificate public inventory changed: extra {extra}, missing {missing}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut rows : Array Json := #[]
  for (declName, constInfo) in owned do
    if constInfo.isUnsafe || constInfo.isPartial then
      throwError "unsafe or partial definite certificate declaration: {declName}"
    match constInfo with
    | .axiomInfo _ => throwError "new axiom in definite certificate module: {declName}"
    | _ => pure ()
    unless (constInfo.value? (allowOpaque := true)).isSome || constInfo matches .inductInfo _ ||
        constInfo matches .ctorInfo _ || constInfo matches .recInfo _ do
      throwError "body unavailable: {declName}"
    let axioms ← Lean.collectAxioms declName
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "unapproved axiom {axiomName} reachable from {declName}"
    let statement ← liftTermElabM <| withOptions (fun options =>
      ((options.setBool `pp.fullNames true).setBool `pp.universes true).setBool `pp.proofs false)
      (Meta.ppExpr constInfo.type)
    rows := rows.push (Json.mkObj [
      ("name", toJson declName.toString), ("statement", toJson statement.pretty),
      ("is_unsafe", toJson constInfo.isUnsafe), ("is_partial", toJson constInfo.isPartial),
      ("axioms", toJson (axioms.toList.map Name.toString))])
  let report := Json.mkObj [
    ("status", toJson "pass"), ("scope", toJson "definite certificate module only"),
    ("module", toJson moduleName.toString), ("owned_count", toJson owned.length),
    ("public_names", toJson publicNames), ("owned", Json.arr rows),
    ("allowed_axioms", toJson (allowed.map Name.toString))]
  if let some destination ← liftIO (IO.getEnv "NAVIER_DEFINITE_CERTIFICATE_AUDIT") then
    let file := System.FilePath.mk destination
    unless file.isAbsolute do throwError "definite certificate audit path must be absolute"
    if ← liftIO file.pathExists then throwError "definite certificate audit path already exists"
    liftIO (IO.FS.writeFile file (report.pretty ++ "\n"))

/-- info: 'Navier.Semantics.DefiniteCertificate.hermitian_nonneg_of_dominant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DefiniteCertificate.hermitian_nonneg_of_dominant

/-- info: 'Navier.Semantics.DefiniteCertificate.cross_re_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DefiniteCertificate.cross_re_ge

/-- info: 'Navier.Semantics.DefiniteCertificate.diagonal_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DefiniteCertificate.diagonal_re

/-- info: 'Navier.Semantics.DefiniteCertificate.abs_sub_le_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DefiniteCertificate.abs_sub_le_spread

/-- info: 'Navier.Semantics.DefiniteCertificate.Certificate.product_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DefiniteCertificate.Certificate.product_apply

/-- info: 'Navier.Semantics.DefiniteCertificate.Certificate.sum_range_of_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DefiniteCertificate.Certificate.sum_range_of_vanish

/-- info: 'Navier.Semantics.DefiniteCertificate.Certificate.unit_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DefiniteCertificate.Certificate.unit_vanish

/-- info: 'Navier.Semantics.DefiniteCertificate.Certificate.product_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DefiniteCertificate.Certificate.product_lower

/-- info: 'Navier.Semantics.DefiniteCertificate.Certificate.product_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DefiniteCertificate.Certificate.product_diagonal

/-- info: 'Navier.Semantics.DefiniteCertificate.Certificate.product_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DefiniteCertificate.Certificate.product_posSemidef

/-- info: 'Navier.Semantics.DefiniteCertificate.Certificate.residual_lower_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DefiniteCertificate.Certificate.residual_lower_le

/-- info: 'Navier.Semantics.DefiniteCertificate.Certificate.demand_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DefiniteCertificate.Certificate.demand_eq

/-- info: 'Navier.Semantics.DefiniteCertificate.Certificate.certificate_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DefiniteCertificate.Certificate.certificate_nonneg

/-- info: 'Navier.Semantics.DefiniteCertificate.Certificate.certificate_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DefiniteCertificate.Certificate.certificate_posSemidef

/-- info: 'Navier.Semantics.DefiniteCertificate.Certificate.pencil_le_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DefiniteCertificate.Certificate.pencil_le_of_certificate

end Navier.Semantics.DefiniteCertificateAudit
