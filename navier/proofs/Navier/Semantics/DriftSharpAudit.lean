import Lean.Util.CollectAxioms
import Navier.Semantics.DriftSharpNative

/-! Exact owned declaration, body, safety and axiom census for the Galerkin matrices, the scalar
relaxation and the sharp drift shear bound. Imported providers keep their own audits. Generated
structure machinery is census checked but kept out of the public inventory. -/

namespace Navier.Semantics.DriftSharpAudit

open Lean Elab Command

set_option autoImplicit false

run_cmd do
  let env ← getEnv
  let modules : List Name := [`Navier.Semantics.DriftGalerkin, `Navier.Semantics.DriftSharp,
    `Navier.Semantics.DriftSharpNative]
  let owned := env.constants.toList.filterMap fun (declName, constInfo) => do
    let index ← env.getModuleIdxFor? declName
    if modules.contains env.header.moduleNames[index.toNat]! then some (declName, constInfo) else none
  for moduleName in modules do
    unless owned.any (fun (declName, _) => match env.getModuleIdxFor? declName with
      | some index => env.header.moduleNames[index.toNat]! == moduleName
      | none => false) do throwError "drift sharp module absent: {moduleName}"
  let expected := ["Navier.Semantics.DriftGalerkin.hatPrimitive",
    "Navier.Semantics.DriftGalerkin.continuous_hatPrimitive",
    "Navier.Semantics.DriftGalerkin.tridiagonal",
    "Navier.Semantics.DriftGalerkin.massEntry",
    "Navier.Semantics.DriftGalerkin.stiffnessEntry",
    "Navier.Semantics.DriftGalerkin.shearEntry",
    "Navier.Semantics.DriftGalerkin.ofEntries",
    "Navier.Semantics.DriftGalerkin.massMatrix",
    "Navier.Semantics.DriftGalerkin.stiffnessMatrix",
    "Navier.Semantics.DriftGalerkin.shearMatrix",
    "Navier.Semantics.DriftGalerkin.phasor",
    "Navier.Semantics.DriftGalerkin.shearSum",
    "Navier.Semantics.DriftGalerkin.tridiagonal_symm",
    "Navier.Semantics.DriftGalerkin.tridiagonal_form",
    "Navier.Semantics.DriftGalerkin.massEntry_form",
    "Navier.Semantics.DriftGalerkin.stiffnessEntry_form",
    "Navier.Semantics.DriftGalerkin.ofEntries_re",
    "Navier.Semantics.DriftGalerkin.massMatrix_re",
    "Navier.Semantics.DriftGalerkin.stiffnessMatrix_re",
    "Navier.Semantics.DriftGalerkin.shearMatrix_re",
    "Navier.Semantics.DriftGalerkin.ofEntries_isHermitian",
    "Navier.Semantics.DriftGalerkin.massMatrix_isHermitian",
    "Navier.Semantics.DriftGalerkin.stiffnessMatrix_isHermitian",
    "Navier.Semantics.DriftGalerkin.shearMatrix_isHermitian",
    "Navier.Semantics.DriftGalerkin.integrable_sum",
    "Navier.Semantics.DriftGalerkin.interpolant_primitive",
    "Navier.Semantics.DriftGalerkin.shear_interpolant",
    "Navier.Semantics.DriftSharp.surfacePrimitive",
    "Navier.Semantics.DriftSharp.shearPair",
    "Navier.Semantics.DriftSharp.phaseNorm",
    "Navier.Semantics.DriftSharp.phaseInner",
    "Navier.Semantics.DriftSharp.phaseSwap",
    "Navier.Semantics.DriftSharp.combine",
    "Navier.Semantics.DriftSharp.shear_form_le",
    "Navier.Semantics.DriftSharp.shearPair_swap",
    "Navier.Semantics.DriftSharp.phaseNorm_swap",
    "Navier.Semantics.DriftSharp.phaseNorm_nonneg",
    "Navier.Semantics.DriftSharp.shear_expand",
    "Navier.Semantics.DriftSharp.phaseNorm_expand",
    "Navier.Semantics.DriftSharp.phaseInner_sq_le",
    "Navier.Semantics.DriftSharp.shear_abs_le",
    "Navier.Semantics.DriftSharp.shear_cross_sq_le",
    "Navier.Semantics.DriftSharp.LayerProfile",
    "Navier.Semantics.DriftSharp.LayerProfile.mk",
    "Navier.Semantics.DriftSharp.LayerProfile.value",
    "Navier.Semantics.DriftSharp.LayerProfile.slope",
    "Navier.Semantics.DriftSharp.LayerProfile.primitive",
    "Navier.Semantics.DriftSharp.LayerProfile.slope_integrable",
    "Navier.Semantics.DriftSharp.LayerProfile.slope_sq_integrable",
    "Navier.Semantics.DriftSharp.LayerProfile.continuousOn",
    "Navier.Semantics.DriftSharp.LayerProfile.swap",
    "Navier.Semantics.DriftSharp.PencilBound",
    "Navier.Semantics.DriftSharp.TailRow",
    "Navier.Semantics.DriftSharp.TailRow.mk",
    "Navier.Semantics.DriftSharp.TailRow.gap",
    "Navier.Semantics.DriftSharp.TailRow.schur",
    "Navier.Semantics.DriftSharp.pencilBound_of_certificate",
    "Navier.Semantics.DriftSharp.PencilBound.lam_nonneg",
    "Navier.Semantics.DriftSharp.TailRow.lam_le",
    "Navier.Semantics.DriftSharp.tail_close",
    "Navier.Semantics.DriftSharp.scalar_relaxation_of_fe",
    "Navier.Semantics.DriftSharp.scalar_relaxation_of_certificate",
    "Navier.Semantics.DriftSharpNative.layerOf",
    "Navier.Semantics.DriftSharpNative.sharp_main_le"]
  let generated (declName : Name) (constInfo : ConstantInfo) : Bool :=
    let last := declName.getString!
    declName.isInternal || constInfo matches .recInfo _ || isAuxRecursor env declName ||
      isNoConfusion env declName || last == "noConfusionType" || last == "injEq" ||
      last == "inj" || last == "ctorIdx" || last == "sizeOf_spec" || last == "eq_def" ||
      last.startsWith "eq_" || last == "congr_simp"
  let publicNames := owned.filterMap fun (declName, constInfo) =>
    if !generated declName constInfo && modules.any (·.isPrefixOf declName) then
      some declName.toString
    else none
  let extra := publicNames.filter fun name => !expected.contains name
  let missing := expected.filter fun name => !publicNames.contains name
  unless extra.isEmpty && missing.isEmpty do
    throwError "drift sharp public inventory changed: extra {extra}, missing {missing}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut rows : Array Json := #[]
  for (declName, constInfo) in owned do
    if constInfo.isUnsafe || constInfo.isPartial then
      throwError "unsafe or partial drift sharp declaration: {declName}"
    match constInfo with
    | .axiomInfo _ => throwError "new axiom in drift sharp modules: {declName}"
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
    ("status", toJson "pass"), ("scope", toJson "drift Galerkin, relaxation and sharp modules only"),
    ("modules", toJson (modules.map Name.toString)), ("owned_count", toJson owned.length),
    ("public_names", toJson publicNames), ("owned", Json.arr rows),
    ("allowed_axioms", toJson (allowed.map Name.toString))]
  if let some destination ← liftIO (IO.getEnv "NAVIER_DRIFT_SHARP_AUDIT") then
    let file := System.FilePath.mk destination
    unless file.isAbsolute do throwError "drift sharp audit path must be absolute"
    if ← liftIO file.pathExists then throwError "drift sharp audit path already exists"
    liftIO (IO.FS.writeFile file (report.pretty ++ "\n"))

/-- info: 'Navier.Semantics.DriftGalerkin.shear_interpolant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftGalerkin.shear_interpolant

/-- info: 'Navier.Semantics.DriftGalerkin.shearMatrix_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftGalerkin.shearMatrix_re

/-- info: 'Navier.Semantics.DriftGalerkin.massMatrix_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftGalerkin.massMatrix_re

/-- info: 'Navier.Semantics.DriftGalerkin.stiffnessMatrix_re' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftGalerkin.stiffnessMatrix_re

/-- info: 'Navier.Semantics.DriftGalerkin.tridiagonal_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftGalerkin.tridiagonal_form

/-- info: 'Navier.Semantics.DriftGalerkin.shearMatrix_isHermitian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftGalerkin.shearMatrix_isHermitian

/-- info: 'Navier.Semantics.DriftSharp.shear_form_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharp.shear_form_le

/-- info: 'Navier.Semantics.DriftSharp.shear_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharp.shear_abs_le

/-- info: 'Navier.Semantics.DriftSharp.shear_cross_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharp.shear_cross_sq_le

/-- info: 'Navier.Semantics.DriftSharp.tail_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharp.tail_close

/-- info: 'Navier.Semantics.DriftSharp.pencilBound_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharp.pencilBound_of_certificate

/-- info: 'Navier.Semantics.DriftSharp.scalar_relaxation_of_fe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharp.scalar_relaxation_of_fe

/-- info: 'Navier.Semantics.DriftSharp.scalar_relaxation_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharp.scalar_relaxation_of_certificate

/-- info: 'Navier.Semantics.DriftSharpNative.sharp_main_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftSharpNative.sharp_main_le

end Navier.Semantics.DriftSharpAudit
