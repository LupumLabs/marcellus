import Lean.Util.CollectAxioms
import Navier.Semantics.DriftRelaxation

/-! Exact owned declaration, body, safety and axiom census for the nodal interpolant split of
the drift relaxation. -/

namespace Navier.Semantics.DriftRelaxationAudit

open Lean Elab Command

set_option autoImplicit false

run_cmd do
  let env ← getEnv
  let moduleName := `Navier.Semantics.DriftRelaxation
  let owned := env.constants.toList.filterMap fun (declName, constInfo) => do
    let index ← env.getModuleIdxFor? declName
    if env.header.moduleNames[index.toNat]! == moduleName then some (declName, constInfo) else none
  if owned.isEmpty then throwError "drift relaxation module absent"
  let expected := ["Navier.Semantics.DriftRelaxation.width",
    "Navier.Semantics.DriftRelaxation.node",
    "Navier.Semantics.DriftRelaxation.hat",
    "Navier.Semantics.DriftRelaxation.nodal",
    "Navier.Semantics.DriftRelaxation.interpolant",
    "Navier.Semantics.DriftRelaxation.width_pos",
    "Navier.Semantics.DriftRelaxation.node_zero",
    "Navier.Semantics.DriftRelaxation.node_last",
    "Navier.Semantics.DriftRelaxation.node_succ",
    "Navier.Semantics.DriftRelaxation.node_mono",
    "Navier.Semantics.DriftRelaxation.node_mem",
    "Navier.Semantics.DriftRelaxation.continuous_hat",
    "Navier.Semantics.DriftRelaxation.continuous_interpolant",
    "Navier.Semantics.DriftRelaxation.interpolant_element",
    "Navier.Semantics.DriftRelaxation.integral_chord_sq",
    "Navier.Semantics.DriftRelaxation.integral_bubble",
    "Navier.Semantics.DriftRelaxation.integral_sq_le",
    "Navier.Semantics.DriftRelaxation.element_split",
    "Navier.Semantics.DriftRelaxation.stiffnessForm",
    "Navier.Semantics.DriftRelaxation.massForm",
    "Navier.Semantics.DriftRelaxation.slopeDefect",
    "Navier.Semantics.DriftRelaxation.integral_elements",
    "Navier.Semantics.DriftRelaxation.fe_interpolant_split",
    "Navier.Semantics.DriftRelaxation.mass_interpolant",
    "Navier.Semantics.DriftRelaxation.massForm_const"]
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
    throwError "drift relaxation public inventory changed: extra {extra}, missing {missing}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut rows : Array Json := #[]
  for (declName, constInfo) in owned do
    if constInfo.isUnsafe || constInfo.isPartial then
      throwError "unsafe or partial drift relaxation declaration: {declName}"
    match constInfo with
    | .axiomInfo _ => throwError "new axiom in drift relaxation module: {declName}"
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
    ("status", toJson "pass"), ("scope", toJson "drift relaxation module only"),
    ("module", toJson moduleName.toString), ("owned_count", toJson owned.length),
    ("public_names", toJson publicNames), ("owned", Json.arr rows),
    ("allowed_axioms", toJson (allowed.map Name.toString))]
  if let some destination ← liftIO (IO.getEnv "NAVIER_DRIFT_RELAXATION_AUDIT") then
    let file := System.FilePath.mk destination
    unless file.isAbsolute do throwError "drift relaxation audit path must be absolute"
    if ← liftIO file.pathExists then throwError "drift relaxation audit path already exists"
    liftIO (IO.FS.writeFile file (report.pretty ++ "\n"))

/-- info: 'Navier.Semantics.DriftRelaxation.element_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRelaxation.element_split

/-- info: 'Navier.Semantics.DriftRelaxation.fe_interpolant_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRelaxation.fe_interpolant_split

/-- info: 'Navier.Semantics.DriftRelaxation.mass_interpolant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRelaxation.mass_interpolant

/-- info: 'Navier.Semantics.DriftRelaxation.interpolant_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRelaxation.interpolant_element

/-- info: 'Navier.Semantics.DriftRelaxation.integral_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRelaxation.integral_sq_le

/-- info: 'Navier.Semantics.DriftRelaxation.integral_chord_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRelaxation.integral_chord_sq

/-- info: 'Navier.Semantics.DriftRelaxation.integral_bubble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRelaxation.integral_bubble

/-- info: 'Navier.Semantics.DriftRelaxation.integral_elements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRelaxation.integral_elements

/-- info: 'Navier.Semantics.DriftRelaxation.massForm_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRelaxation.massForm_const

end Navier.Semantics.DriftRelaxationAudit
