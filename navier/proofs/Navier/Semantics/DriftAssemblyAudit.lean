import Lean.Util.CollectAxioms
import Navier.Semantics.DriftAssembly

/-! Exact owned declaration, body, safety and axiom census for the assembly of the sharp drift
pencil from moment words and kernel rows. Imported providers keep their own audits. Generated
structure machinery is census checked but kept out of the public inventory. -/

namespace Navier.Semantics.DriftAssemblyAudit

open Lean Elab Command

set_option autoImplicit false

run_cmd do
  let env ← getEnv
  let moduleName := `Navier.Semantics.DriftAssembly
  let owned := env.constants.toList.filterMap fun (declName, constInfo) => do
    let index ← env.getModuleIdxFor? declName
    if env.header.moduleNames[index.toNat]! == moduleName then some (declName, constInfo) else none
  if owned.isEmpty then throwError "drift assembly module absent"
  let expected := ["Navier.Semantics.DriftAssembly.moment",
    "Navier.Semantics.DriftAssembly.increment",
    "Navier.Semantics.DriftAssembly.antisymmetric",
    "Navier.Semantics.DriftAssembly.nodePrimitive",
    "Navier.Semantics.DriftAssembly.kronecker",
    "Navier.Semantics.DriftAssembly.hat_element",
    "Navier.Semantics.DriftAssembly.hatPrimitive_node",
    "Navier.Semantics.DriftAssembly.hatPrimitive_element",
    "Navier.Semantics.DriftAssembly.shear_skew",
    "Navier.Semantics.DriftAssembly.interior",
    "Navier.Semantics.DriftAssembly.farWeight",
    "Navier.Semantics.DriftAssembly.antisymmetric_near",
    "Navier.Semantics.DriftAssembly.antisymmetric_far",
    "Navier.Semantics.DriftAssembly.MomentForm",
    "Navier.Semantics.DriftAssembly.MomentForm.mk",
    "Navier.Semantics.DriftAssembly.MomentForm.base",
    "Navier.Semantics.DriftAssembly.MomentForm.coefficients",
    "Navier.Semantics.DriftAssembly.MomentForm.zero",
    "Navier.Semantics.DriftAssembly.MomentForm.difference",
    "Navier.Semantics.DriftAssembly.MomentForm.left",
    "Navier.Semantics.DriftAssembly.MomentForm.right",
    "Navier.Semantics.DriftAssembly.MomentForm.near",
    "Navier.Semantics.DriftAssembly.MomentForm.far",
    "Navier.Semantics.DriftAssembly.MomentForm.value",
    "Navier.Semantics.DriftAssembly.MomentForm.lowerTerm",
    "Navier.Semantics.DriftAssembly.MomentForm.upperTerm",
    "Navier.Semantics.DriftAssembly.MomentForm.lower",
    "Navier.Semantics.DriftAssembly.MomentForm.upper",
    "Navier.Semantics.DriftAssembly.MomentForm.value_mem",
    "Navier.Semantics.DriftAssembly.MomentForm.base_zero",
    "Navier.Semantics.DriftAssembly.MomentForm.base_difference",
    "Navier.Semantics.DriftAssembly.MomentForm.base_left",
    "Navier.Semantics.DriftAssembly.MomentForm.value_near",
    "Navier.Semantics.DriftAssembly.MomentForm.value_far",
    "Navier.Semantics.DriftAssembly.MomentForm.near_support",
    "Navier.Semantics.DriftAssembly.MomentForm.far_support",
    "Navier.Semantics.DriftAssembly.nodalMoments",
    "Navier.Semantics.DriftAssembly.width_kernel",
    "Navier.Semantics.DriftAssembly.value_near_eq",
    "Navier.Semantics.DriftAssembly.value_far_eq",
    "Navier.Semantics.DriftAssembly.massRow",
    "Navier.Semantics.DriftAssembly.stiffnessRow",
    "Navier.Semantics.DriftAssembly.MomentPremise",
    "Navier.Semantics.DriftAssembly.EnclosureRows",
    "Navier.Semantics.DriftAssembly.EnclosureRows.mk",
    "Navier.Semantics.DriftAssembly.EnclosureRows.floor",
    "Navier.Semantics.DriftAssembly.EnclosureRows.band",
    "Navier.Semantics.DriftAssembly.EnclosureRows.zero",
    "Navier.Semantics.DriftAssembly.EnclosureRows.near",
    "Navier.Semantics.DriftAssembly.EnclosureRows.far",
    "Navier.Semantics.DriftAssembly.encloses_of_rows",
    "Navier.Semantics.DriftAssembly.pencilBound_of_rows",
    "Navier.Semantics.DriftAssembly.scalar_relaxation_of_rows"]
  let generated (declName : Name) (constInfo : ConstantInfo) : Bool :=
    let last := declName.getString!
    declName.isInternal || constInfo matches .recInfo _ || isAuxRecursor env declName ||
      isNoConfusion env declName || last == "noConfusionType" || last == "injEq" ||
      last == "inj" || last == "ctorIdx" || last == "sizeOf_spec" || last == "eq_def" ||
      last.startsWith "eq_" || last == "congr_simp"
  let publicNames := owned.filterMap fun (declName, constInfo) =>
    if !generated declName constInfo && moduleName.isPrefixOf declName then
      some declName.toString
    else none
  let extra := publicNames.filter fun name => !expected.contains name
  let missing := expected.filter fun name => !publicNames.contains name
  unless extra.isEmpty && missing.isEmpty do
    throwError "drift assembly public inventory changed: extra {extra}, missing {missing}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut rows : Array Json := #[]
  for (declName, constInfo) in owned do
    if constInfo.isUnsafe || constInfo.isPartial then
      throwError "unsafe or partial drift assembly declaration: {declName}"
    match constInfo with
    | .axiomInfo _ => throwError "new axiom in drift assembly module: {declName}"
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
    ("status", toJson "pass"), ("scope", toJson "drift assembly module only"),
    ("module", toJson moduleName.toString), ("owned_count", toJson owned.length),
    ("public_names", toJson publicNames), ("owned", Json.arr rows),
    ("allowed_axioms", toJson (allowed.map Name.toString))]
  if let some destination ← liftIO (IO.getEnv "NAVIER_DRIFT_ASSEMBLY_AUDIT") then
    let file := System.FilePath.mk destination
    unless file.isAbsolute do throwError "drift assembly audit path must be absolute"
    if ← liftIO file.pathExists then throwError "drift assembly audit path already exists"
    liftIO (IO.FS.writeFile file (report.pretty ++ "\n"))

/-- info: 'Navier.Semantics.DriftAssembly.shear_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAssembly.shear_skew

/-- info: 'Navier.Semantics.DriftAssembly.antisymmetric_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAssembly.antisymmetric_near

/-- info: 'Navier.Semantics.DriftAssembly.antisymmetric_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAssembly.antisymmetric_far

/-- info: 'Navier.Semantics.DriftAssembly.MomentForm.value_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAssembly.MomentForm.value_mem

/-- info: 'Navier.Semantics.DriftAssembly.value_near_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAssembly.value_near_eq

/-- info: 'Navier.Semantics.DriftAssembly.value_far_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAssembly.value_far_eq

/-- info: 'Navier.Semantics.DriftAssembly.encloses_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAssembly.encloses_of_rows

/-- info: 'Navier.Semantics.DriftAssembly.pencilBound_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAssembly.pencilBound_of_rows

/-- info: 'Navier.Semantics.DriftAssembly.scalar_relaxation_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAssembly.scalar_relaxation_of_rows

end Navier.Semantics.DriftAssemblyAudit
