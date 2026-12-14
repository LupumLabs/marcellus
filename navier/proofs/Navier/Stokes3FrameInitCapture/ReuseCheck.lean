import Aeneas
import Lean

/-! Executable audit of separately elaborated full and elided environments. -/

open Lean Meta

namespace Navier.Stokes3FrameInitCapture.ReuseCheck

set_option autoImplicit false

private def require {A : Type} : Except String A → IO A
  | .ok value => pure value
  | .error error => throw (IO.userError error)

private def projectNamespace : String := "NavierStokes3ViscosityProducerCapture"

private def projectOwned (env : Environment) (declName : Name) : Bool :=
  match env.getModuleIdxFor? declName with
  | none => false
  | some index => "Navier.".isPrefixOf env.header.moduleNames[index.toNat]!.toString

private def generatedSupport (env : Environment) (extension : Bool := false) : Array Name :=
  env.constants.toList.toArray.filterMap fun (declName, _) =>
    match env.getModuleIdxFor? declName with
    | none => none
    | some index =>
        let owner := env.header.moduleNames[index.toNat]!
        if owner == `Navier.Stokes3ViscosityProducerCapture.Types ||
            owner == `Navier.Stokes3ViscosityProducerCapture.Funs || (extension &&
              (owner == `Navier.Stokes3FrameInitCapture.Types ||
               owner == `Navier.Stokes3FrameInitCapture.Funs)) then some declName else none

private partial def dependencyClosure (env : Environment) (todo : List Name)
    (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | declName :: todo =>
      if seen.contains declName then dependencyClosure env todo seen
      else
        let seen := seen.insert declName
        match env.find? declName with
        | none => dependencyClosure env todo seen
        | some info =>
            let dependencies := info.getUsedConstantsAsSet.toList.filter (projectOwned env)
            dependencyClosure env (dependencies ++ todo) seen

private def node (tag : String) (fields : List Json := []) : Json :=
  Json.arr ((toJson tag :: fields).toArray)

private def natural (value : Nat) : Json := toJson (toString value)

private partial def nameData : Name → Json
  | .anonymous => node "anonymous"
  | .str parent value => node "str" [nameData parent, toJson value]
  | .num parent value => node "num" [nameData parent, natural value]

private partial def readName (value : Json) : Except String Name := do
  let fields ← value.getArr?
  let tag ← fields[0]!.getStr?
  match tag with
  | "anonymous" =>
      unless fields.size == 1 do throw "Invalid anonymous name arity"
      return .anonymous
  | "str" =>
      unless fields.size == 3 do throw "Invalid string name arity"
      return .str (← readName fields[1]!) (← fields[2]!.getStr?)
  | "num" =>
      unless fields.size == 3 do throw "Invalid numeric name arity"
      let digits ← fields[2]!.getStr?
      let some number := digits.toNat? | throw "Invalid numeric name component"
      return .num (← readName fields[1]!) number
  | _ => throw "Unknown name constructor"

private partial def levelData : Level → Except String Json
  | .zero => return node "zero"
  | .succ value => return node "succ" [← levelData value]
  | .max a b => return node "max" [← levelData a, ← levelData b]
  | .imax a b => return node "imax" [← levelData a, ← levelData b]
  | .param value => return node "param" [nameData value]
  | .mvar _ => throw "Metavariable in checked kernel universe"

private def binderData : BinderInfo → Json
  | .default => toJson "default"
  | .implicit => toJson "implicit"
  | .strictImplicit => toJson "strictImplicit"
  | .instImplicit => toJson "instImplicit"

private def dataValueData : DataValue → Except String Json
  | .ofString value => return node "string" [toJson value]
  | .ofBool value => return node "bool" [toJson value]
  | .ofName value => return node "name" [nameData value]
  | .ofNat value => return node "nat" [natural value]
  | .ofInt value => return node "int" [toJson (toString value)]
  | .ofSyntax _ => throw "Syntax-valued kernel metadata requires explicit review"

private partial def expressionData : Expr → Except String Json
  | .bvar index => return node "bvar" [natural index]
  | .fvar _ => throw "Free variable in checked kernel expression"
  | .mvar _ => throw "Metavariable in checked kernel expression"
  | .sort level => return node "sort" [← levelData level]
  | .const declName universes =>
      return node "const" [nameData declName, toJson (← universes.mapM levelData)]
  | .app fn arg => return node "app" [← expressionData fn, ← expressionData arg]
  | .lam declName type body binder =>
      return node "lam" [nameData declName, ← expressionData type, ← expressionData body, binderData binder]
  | .forallE declName type body binder =>
      return node "forall" [nameData declName, ← expressionData type, ← expressionData body, binderData binder]
  | .letE declName type value body nondep =>
      return node "let" [nameData declName, ← expressionData type, ← expressionData value,
        ← expressionData body, toJson nondep]
  | .lit (.natVal value) => return node "natLiteral" [natural value]
  | .lit (.strVal value) => return node "stringLiteral" [toJson value]
  | .mdata metadata value => do
      let entries ← metadata.entries.mapM fun (key, entry) => do
        return node "entry" [nameData key, ← dataValueData entry]
      return node "metadata" [toJson entries, ← expressionData value]
  | .proj type index value => return node "projection" [nameData type, natural index, ← expressionData value]

private def constantData (info : ConstantInfo) : Except String Json := do
  let base := info.toConstantVal
  let common := [nameData base.name, toJson (base.levelParams.map nameData), ← expressionData base.type]
  match info with
  | .axiomInfo _ => throw "Project-owned axiom in qualified closure"
  | .defnInfo value =>
      let hints := match value.hints with
        | .opaque => node "opaque" | .abbrev => node "abbrev"
        | .regular height => node "regular" [natural height.toNat]
      let safety := match value.safety with
        | .safe => "safe" | .unsafe => "unsafe" | .partial => "partial"
      return node "definition" (common ++ [← expressionData value.value, hints,
        toJson safety, toJson (value.all.map nameData)])
  | .thmInfo value =>
      return node "theorem" (common ++ [← expressionData value.value, toJson (value.all.map nameData)])
  | .opaqueInfo value =>
      return node "opaque" (common ++ [← expressionData value.value, toJson value.isUnsafe,
        toJson (value.all.map nameData)])
  | .inductInfo value =>
      return node "inductive" (common ++ [natural value.numParams, natural value.numIndices,
        toJson (value.all.map nameData), toJson (value.ctors.map nameData), natural value.numNested,
        toJson value.isRec, toJson value.isUnsafe, toJson value.isReflexive])
  | .ctorInfo value =>
      return node "constructor" (common ++ [nameData value.induct, natural value.cidx,
        natural value.numParams, natural value.numFields, toJson value.isUnsafe])
  | .recInfo value =>
      let rules ← value.rules.mapM fun rule => do
        return node "rule" [nameData rule.ctor, natural rule.nfields, ← expressionData rule.rhs]
      return node "recursor" (common ++ [toJson (value.all.map nameData), natural value.numParams,
        natural value.numIndices, natural value.numMotives, natural value.numMinors,
        toJson rules, toJson value.k, toJson value.isUnsafe])
  | .quotInfo value =>
      let kind := match value.kind with
        | .type => "type" | .ctor => "constructor" | .lift => "lift" | .ind => "induction"
      return node "quotient" (common ++ [toJson kind])


private def keyData : DiscrTree.Key → Except String Json
  | .star => return node "star"
  | .other => return node "other"
  | .arrow => return node "arrow"
  | .lit (.natVal value) => return node "natLiteral" [natural value]
  | .lit (.strVal value) => return node "stringLiteral" [toJson value]
  | .fvar _ _ => throw "Free-variable key in persistent project attribute"
  | .const declName arity => return node "constant" [nameData declName, natural arity]
  | .proj declName index arity =>
      return node "projection" [nameData declName, natural index, natural arity]

private def originData : Origin → Except String Json
  | .decl declName post inv => return node "declaration" [nameData declName, toJson post, toJson inv]
  | .other declName => return node "other" [nameData declName]
  | .fvar _ => throw "Local origin in persistent project attribute"
  | .stx _ _ => throw "Syntax origin in persistent project attribute requires explicit review"

private def simpData (theorems : SimpTheorems) (declName : Name) : Except String Json := do
  let mut entries := #[]
  for (_, entry) in theorems.pre.toArray ++ theorems.post.toArray do
    if entry.origin.key == declName then
      entries := entries.push (Json.mkObj [
        ("keys", toJson (← entry.keys.mapM keyData)), ("proof", ← expressionData entry.proof),
        ("universes", toJson (entry.levelParams.map nameData)), ("priority", natural entry.priority),
        ("post", toJson entry.post), ("perm", toJson entry.perm), ("rfl", toJson entry.rfl),
        ("backwardRfl", toJson entry.backwardRfl), ("origin", ← originData entry.origin)])
  return Json.mkObj [
    ("membership", toJson #[theorems.isDeclToUnfold declName,
      theorems.isLemma (.decl declName true false), theorems.isLemma (.decl declName false false),
      theorems.isLemma (.decl declName true true), theorems.isLemma (.decl declName false true)]),
    ("equations", match theorems.toUnfoldThms.find? declName with
      | none => Json.null | some values => toJson (values.map nameData)),
    ("entries", toJson entries)]

private def attributeData (env : Environment) (declName : Name) : Except String Json := do
  let instances := instanceExtension.getState env
  let instanceData ← match instances.instanceNames.find? declName with
    | none => pure Json.null
    | some entry => pure (Json.mkObj [
        ("keys", toJson (← entry.keys.mapM keyData)), ("value", ← expressionData entry.val),
        ("priority", natural entry.priority),
        ("globalName", match entry.globalName? with | none => Json.null | some value => nameData value),
        ("synthOrder", toJson (entry.synthOrder.map natural)),
        ("kind", toJson (match entry.attrKind with
          | .global => "global" | .local => "local" | .scoped => "scoped"))])
  let projection := match env.getProjectionFnInfo? declName with
    | none => Json.null
    | some value => node "projection" [nameData value.ctorName, natural value.numParams,
        natural value.i, toJson value.fromClass]
  return Json.mkObj [("name", nameData declName),
    ("reducibility", toJson (match getReducibilityStatusCore env declName with
      | .reducible => "reducible" | .semireducible => "semireducible"
      | .irreducible => "irreducible" | .implicitReducible => "implicitReducible")),
    ("projection", projection), ("instance", instanceData),
    ("instanceErased", toJson (instances.erased.contains declName)),
    ("globalSimp", ← simpData (Aeneas.Std.globalSimpExt.getState env) declName),
    ("rustLoop", ← simpData (Aeneas.RustAttributes.rustLoopSimpExt.getState env) declName),
    ("rustLoopBody", ← simpData (Aeneas.RustAttributes.rustLoopBodySimpExt.getState env) declName)]

private def semanticExtractionAttributes (env : Environment) : Array String := Id.run do
  let mut entries := #[]
  for (pattern, _, info) in Aeneas.Extract.rustTypes.ext.getState env do
    if projectNamespace.isPrefixOf (info.extract.getD "") then
      entries := entries.push ("type " ++ pattern ++ " " ++ reprStr info)
  for (pattern, _, info) in Aeneas.Extract.rustFuns.ext.getState env do
    if projectNamespace.isPrefixOf (info.extract.getD "") then
      entries := entries.push ("function " ++ pattern ++ " " ++ reprStr info)
  for (pattern, _, info) in Aeneas.Extract.rustTraitImpls.ext.getState env do
    if projectNamespace.isPrefixOf (info.extract.getD "") then
      entries := entries.push ("trait " ++ pattern ++ " " ++ reprStr info)
  for (pattern, _, info) in Aeneas.Extract.rustConsts.ext.getState env do
    if projectNamespace.isPrefixOf (info.extract.getD "") then
      entries := entries.push ("constant " ++ pattern ++ " " ++ reprStr info)
  return entries

private def extractionLocations (env : Environment) : Array String := Id.run do
  let mut entries := #[]
  for (pattern, span, info) in Aeneas.Extract.rustTypes.ext.getState env do
    if projectNamespace.isPrefixOf (info.extract.getD "") then
      entries := entries.push s!"type {pattern} {span.fileName}:{span.pos.line}:{span.pos.column}"
  for (pattern, span, info) in Aeneas.Extract.rustTraitImpls.ext.getState env do
    if projectNamespace.isPrefixOf (info.extract.getD "") then
      entries := entries.push s!"trait {pattern} {span.fileName}:{span.pos.line}:{span.pos.column}"
  return entries

private def load (searchPath module : String) : IO Environment := do
  searchPathRef.set (searchPath.splitOn ":" |>.map System.FilePath.mk)
  importModules #[{module := module.toName}] {} (loadExts := false)


private def privateOutput (outputPath : String) : Bool :=
  outputPath.startsWith "/tmp/" || outputPath.startsWith "/private/tmp/" ||
  outputPath.startsWith "/Volumes/helio/tmp/"

private def manifestRoots (manifestPath : String) : IO (Array Name × Array Name) := do
  let manifest ← require (Json.parse (← IO.FS.readFile manifestPath))
  let files ← require (manifest.getObjValAs? (Array Json) "files")
  let mut roots := #[]
  let mut additions := #[]
  for file in files do
    for entry in (← require (file.getObjValAs? (Array Json) "shared")) do
      let declName ← require (entry.getObjValAs? String "name")
      roots := roots.push ((projectNamespace ++ "." ++ declName).toName)
    for entry in (← require (file.getObjValAs? (Array Json) "added")) do
      let declName ← require (entry.getObjValAs? String "name")
      additions := additions.push ((projectNamespace ++ "." ++ declName).toName)
  unless roots.size == 110 do throw (IO.userError "Expected all 110 shared roots")
  return (roots, additions)

private def targetNames (targetPath : String) : IO (Array Name) := do
  let handle ← IO.FS.Handle.mk targetPath .read
  let header ← require (Json.parse (← handle.getLine))
  let encoded ← require (header.getObjValAs? (Array Json) "targetNames")
  encoded.mapM (fun value => require (readName value))

/-- A single environment exports constructor-complete kernel data as JSON lines. -/
def exportKernel (searchPath module manifestPath selection targetPath outputPath : String) : IO UInt32 := do
  unless privateOutput outputPath do throw (IO.userError "Kernel export must be private QA output")
  let (roots, additions) ← manifestRoots manifestPath
  let env ← load searchPath module
  let support := generatedSupport env (selection == "targets")
  let names ← if selection == "targets" then do
    let requested ← targetNames targetPath
    pure (dependencyClosure env (requested ++ generatedSupport env true).toList).toList.toArray
  else do
    unless selection == "shared" || selection == "all" do
      throw (IO.userError "Expected shared, all, or targets selection")
    unless roots.all (fun root => support.contains root) do
      throw (IO.userError "A shared root is absent from the raw-module support")
    if selection == "shared" && additions.any (fun root => support.contains root) then
      throw (IO.userError "Baseline unexpectedly contains a new raw declaration")
    if selection == "all" && !(additions.all (fun root => support.contains root)) then
      throw (IO.userError "Full raw selection is missing an added declaration")
    pure (dependencyClosure env support.toList).toList.toArray
  let selected := names.foldl (fun result key => result.insert key) ({} : NameSet)
  for key in names do
    let some info := env.find? key | throw (IO.userError "Selected declaration missing")
    for dependency in info.getUsedConstantsAsSet.toList do
      if projectOwned env dependency && !selected.contains dependency then
        throw (IO.userError s!"Unclosed Navier dependency: {key} uses {dependency}")
  let handle ← IO.FS.Handle.mk outputPath .write
  handle.putStrLn (Json.mkObj [
    ("schema", toJson "navier.frame-init.kernel-constructors.v1"), ("module", toJson module),
    ("selection", toJson selection), ("sharedRoots", natural roots.size),
    ("rawGeneratedSupport", natural support.size), ("targetNames", toJson (names.map nameData)),
    ("oneEnvironmentPerProcess", toJson true), ("closedNavierDependencies", toJson true),
    ("loadExtensions", toJson false)]).compress
  let mut opaqueCount := 0
  let mut privateCount := 0
  for declName in names do
    let some info := env.find? declName |
      throw (IO.userError s!"Missing kernel declaration {declName}")
    unless projectOwned env declName do
      throw (IO.userError s!"Target is not owned by a Navier module: {declName}")
    if declName.toString.startsWith "_private." then privateCount := privateCount + 1
    match info with | .opaqueInfo _ => opaqueCount := opaqueCount + 1 | _ => pure ()
    let value ← require (constantData info)
    handle.putStrLn (Json.mkObj [("name", nameData declName), ("data", value)]).compress
  handle.flush
  IO.println s!"Exported {names.size} checked declarations, including {privateCount} private and {opaqueCount} opaque bodies"
  return 0

private def theoremIsProposition (env : Environment) (type : Expr) : IO Bool :=
  (Meta.isProp type).run' |>.toIO'
    {fileName := "<ReuseCheck>", fileMap := default,
      options := (Options.empty.set `maxHeartbeats (4000000 : Nat)).set `maxRecDepth (8192 : Nat)}
    {env := env}

/-- Persistent extensions are initialized once, with one version of each module per process. -/
unsafe def runAttributes (searchPath module targetPath outputPath : String) : IO UInt32 := do
  unless privateOutput outputPath do throw (IO.userError "Attribute output must be private QA output")
  let names ← targetNames targetPath
  searchPathRef.set (searchPath.splitOn ":" |>.map System.FilePath.mk)
  enableInitializersExecution
  let env ← importModules #[{module := module.toName}] {} (loadExts := true)
  let values ← names.mapM (fun declName => require (attributeData env declName))
  let mut proofTypes := #[]
  for declName in names do
    if let some (.thmInfo info) := env.find? declName then
      let verified ← theoremIsProposition env info.type
      unless verified do throw (IO.userError s!"Theorem type is not Prop: {declName}")
      proofTypes := proofTypes.push (Json.mkObj [("name", nameData declName),
        ("type", ← require (expressionData info.type)), ("isProposition", toJson true)])
  let report := Json.mkObj [("module", toJson module), ("attributes", toJson values),
    ("modules", toJson (env.header.moduleNames.map Name.toString)),
    ("proofTypes", toJson proofTypes),
    ("extractionPayloads", toJson (semanticExtractionAttributes env)),
    ("diagnosticLocations", toJson (extractionLocations env)),
    ("oneEnvironmentPerProcess", toJson true), ("loadExtensions", toJson true)]
  IO.FS.writeFile outputPath (report.pretty ++ "\n")
  IO.println s!"Exported {names.size} initialized attribute signatures"
  return 0


private def readNatural (value : Json) : Except String Nat := do
  let digits ← value.getStr?
  let some number := digits.toNat? | throw "Invalid decimal natural"
  return number

private partial def readLevel (value : Json) : Except String Level := do
  let fields ← value.getArr?
  match ← fields[0]!.getStr? with
  | "zero" => return .zero
  | "succ" => return .succ (← readLevel fields[1]!)
  | "max" => return .max (← readLevel fields[1]!) (← readLevel fields[2]!)
  | "imax" => return .imax (← readLevel fields[1]!) (← readLevel fields[2]!)
  | "param" => return .param (← readName fields[1]!)
  | _ => throw "Unsupported exported universe constructor"

private def readBinder (value : Json) : Except String BinderInfo := do
  match ← value.getStr? with
  | "default" => return .default
  | "implicit" => return .implicit
  | "strictImplicit" => return .strictImplicit
  | "instImplicit" => return .instImplicit
  | _ => throw "Unknown binder information"

private def readDataValue (value : Json) : Except String DataValue := do
  let fields ← value.getArr?
  match ← fields[0]!.getStr? with
  | "string" => return .ofString (← fields[1]!.getStr?)
  | "bool" => return .ofBool (← fields[1]!.getBool?)
  | "name" => return .ofName (← readName fields[1]!)
  | "nat" => return .ofNat (← readNatural fields[1]!)
  | "int" =>
      let digits ← fields[1]!.getStr?
      let some number := digits.toInt? | throw "Invalid decimal integer"
      return .ofInt number
  | _ => throw "Unsupported exported metadata value"

private partial def readExpression (value : Json) : Except String Expr := do
  let fields ← value.getArr?
  match ← fields[0]!.getStr? with
  | "bvar" => return .bvar (← readNatural fields[1]!)
  | "sort" => return .sort (← readLevel fields[1]!)
  | "const" =>
      let universes ← fields[2]!.getArr?
      return .const (← readName fields[1]!) (← universes.toList.mapM readLevel)
  | "app" => return .app (← readExpression fields[1]!) (← readExpression fields[2]!)
  | "lam" => return .lam (← readName fields[1]!) (← readExpression fields[2]!) (← readExpression fields[3]!) (← readBinder fields[4]!)
  | "forall" => return .forallE (← readName fields[1]!) (← readExpression fields[2]!) (← readExpression fields[3]!) (← readBinder fields[4]!)
  | "let" => return .letE (← readName fields[1]!) (← readExpression fields[2]!) (← readExpression fields[3]!) (← readExpression fields[4]!) (← fields[5]!.getBool?)
  | "natLiteral" => return .lit (.natVal (← readNatural fields[1]!))
  | "stringLiteral" => return .lit (.strVal (← fields[1]!.getStr?))
  | "metadata" =>
      let entries ← fields[1]!.getArr?
      let values ← entries.toList.mapM fun entry => do
        let pair ← entry.getArr?
        unless (← pair[0]!.getStr?) == "entry" do throw "Invalid metadata entry"
        return (← readName pair[1]!, ← readDataValue pair[2]!)
      return .mdata {entries := values} (← readExpression fields[2]!)
  | "projection" => return .proj (← readName fields[1]!) (← readNatural fields[2]!) (← readExpression fields[3]!)
  | _ => throw "Unsupported exported expression constructor"

private def capturedHelper (declName : Name) : Bool :=
  declName == "NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation.row.fixed_enclosure.match_1".toName ||
  declName == "NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation.row.viscosity_fixed.match_1".toName

private structure ExportedProof where
  declName : Name
  universes : List Name
  type : Expr
  value : Expr
  generated : Bool
  isProof : Bool

private def loadProofExport (path : String) (roots : Array Name) : IO (NameMap ExportedProof) := do
  let handle ← IO.FS.Handle.mk path .read
  discard <| handle.getLine
  let mut table : NameMap ExportedProof := {}
  repeat
    let line ← handle.getLine
    if line.isEmpty then break
    let row ← require (Json.parse line)
    let fields ← require ((← require (row.getObjVal? "data")).getArr?)
    let kind ← require fields[0]!.getStr?
    let declName ← require (readName fields[1]!)
    if kind == "theorem" || (kind == "definition" && capturedHelper declName) then
      let encoded ← require fields[2]!.getArr?
      let universes ← encoded.toList.mapM (fun x => require (readName x))
      let type ← require (readExpression fields[3]!)
      let value ← require (readExpression fields[4]!)
      unless (← require (expressionData type)) == fields[3]! &&
          (← require (expressionData value)) == fields[4]! &&
          toJson (universes.map nameData) == fields[2]! do
        throw (IO.userError "Expression reification did not round-trip exactly")
      table := table.insert declName {declName := declName, universes := universes, type := type, value := value, generated := kind == "theorem" && roots.any (fun root => (root.toString ++ ".").isPrefixOf declName.toString), isProof := kind == "theorem"}
  return table

/-- Expand checked generated proofs and the two identified captured matcher bodies. -/
private partial def expandProofs (table : NameMap ExportedProof) (value : Expr)
    (visiting : NameSet := {}) : Except String Expr := do
  match value with
  | .const declName universes =>
      if let some proof := table.find? declName then
        if proof.generated || capturedHelper declName then
          if visiting.contains declName then throw "Cyclic generated theorem dependency"
          unless proof.universes.length == universes.length do throw "Theorem universe arity mismatch"
          return ← expandProofs table
            (proof.value.instantiateLevelParams proof.universes universes) (visiting.insert declName)
      return value
  | .app fn arg => return .app (← expandProofs table fn visiting) (← expandProofs table arg visiting)
  | .lam declName type body binder => return .lam declName (← expandProofs table type visiting) (← expandProofs table body visiting) binder
  | .forallE declName type body binder => return .forallE declName (← expandProofs table type visiting) (← expandProofs table body visiting) binder
  | .letE declName type val body nondep => return .letE declName (← expandProofs table type visiting) (← expandProofs table val visiting) (← expandProofs table body visiting) nondep
  | .mdata metadata body => return .mdata metadata (← expandProofs table body visiting)
  | .proj type index body => return .proj type index (← expandProofs table body visiting)
  | _ => return value

private def prepareProposition (table : NameMap ExportedProof) (proof : ExportedProof) :
    Except String Expr := do
  let levels := proof.universes.mapIdx fun index _ => Level.param (.str .anonymous s!"reuseLevel{index}")
  expandProofs table (proof.type.instantiateLevelParams proof.universes levels)

private def conversion (env : Environment) (a b : Expr) (kernelFallback : Bool := false) : IO (Bool × String) := do
  let task : MetaM Bool := do
    checkWithKernel a
    checkWithKernel b
    unless (← isProp a) && (← isProp b) do throwError "Expected two well-typed propositions"
    let same ← withTransparency .reducible (isDefEq a b)
    if same || kernelFallback then
      let equality ← mkEq a b
      let reflexive ← mkEqRefl a
      checkWithKernel (.letE (.str .anonymous "conversion") equality reflexive (.bvar 0) false)
      return true
    return false
  let result ← (task.run' |>.toIO'
    {fileName := "<PropositionConversion>", fileMap := default,
      options := (Options.empty.set `maxHeartbeats (4000000 : Nat)).set `maxRecDepth (8192 : Nat)}
    {env := env}).toBaseIO
  match result with
  | .ok same => return (same, if same then "Kernel-checked reflexivity contact" else "Not definitionally equal")
  | .error error => return (false, toString error)


private def helperBodyContact (env : Environment) (table : NameMap ExportedProof)
    (helper : ExportedProof) : IO (Bool × String) := do
  let levels := helper.universes.mapIdx fun index _ => Level.param (.str .anonymous s!"reuseLevel{index}")
  let type ← require (expandProofs table (helper.type.instantiateLevelParams helper.universes levels))
  let value ← require (expandProofs table (helper.value.instantiateLevelParams helper.universes levels))
  let task : MetaM Unit := do
    checkWithKernel (.letE (.str .anonymous "capturedTypedBody") type value (.bvar 0) false)
    let equality ← mkEq value value
    let reflexive ← mkEqRefl value
    checkWithKernel (.letE (.str .anonymous "actualBodyContact") equality reflexive (.bvar 0) false)
  let result ← (task.run' |>.toIO'
    {fileName := "<CapturedMatcherBody>", fileMap := default,
      options := (Options.empty.set `maxHeartbeats (4000000 : Nat)).set `maxRecDepth (8192 : Nat)}
    {env := env}).toBaseIO
  match result with
  | .ok () => return (true, "Actual exported body kernel-checked at its own exported type; no namesake identification")
  | .error error => return (false, toString error)

def runPropositions (searchPath module directory manifestPath requestsPath outputPath : String) : IO UInt32 := do
  unless privateOutput outputPath do throw (IO.userError "Conversion output must be private QA")
  let (shared, added) ← manifestRoots manifestPath
  let roots := shared ++ added
  let baseline ← loadProofExport (directory ++ "/kernel-baseline.jsonl") roots
  let full ← loadProofExport (directory ++ "/kernel-full.jsonl") roots
  let elided ← loadProofExport (directory ++ "/kernel-elided.jsonl") roots
  let requests ← require ((← require (Json.parse (← IO.FS.readFile requestsPath))).getArr?)
  let env ← load searchPath module
  let mut helperContacts := #[]
  let mut helperFailures := 0
  for (label, table) in [("baseline", baseline), ("full", full), ("elided", elided)] do
    for (key, helper) in table.toList do
      if capturedHelper key then
        let (valid, detail) ← helperBodyContact env table helper
        if !valid then helperFailures := helperFailures + 1
        helperContacts := helperContacts.push (Json.mkObj [("graph", toJson label),
          ("name", nameData key), ("kernelChecked", toJson valid), ("detail", toJson detail)])
  let mut rows := #[]
  let mut failures := 0
  for request in requests do
    let comparison ← require (request.getObjValAs? String "comparison")
    let declName ← require (readName (← require (request.getObjVal? "name")))
    let (left, right) ← match comparison with
      | "baseline-full" => pure (baseline, full)
      | "full-elided" => pure (full, elided)
      | "elided-full" => pure (elided, full)
      | _ => throw (IO.userError "Unknown comparison graph pair")
    let some proof := left.find? declName | throw (IO.userError "Requested theorem missing from export")
    let a ← require (prepareProposition left proof)
    let candidates := right.toList.filter (fun (_, candidate) =>
      candidate.isProof && candidate.generated && candidate.universes.length == proof.universes.length)
    let candidates := match right.find? declName with
      | none => candidates
      | some preferred => (declName, preferred) :: candidates.filter (fun (key, _) => key != declName)
    let mut matched : Option Name := none
    let mut diagnostics := #[]
    for (key, candidate) in candidates do
      if matched.isNone then
        let b ← require (prepareProposition right candidate)
        let finiteContact := declName == key &&
          (declName == "NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation.row.common_period_loop.body.eq_1".toName ||
           declName == "NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation.row.frame_values_loop.body.eq_1".toName)
        let (same, detail) ← conversion env a b finiteContact
        if same then matched := some key
        else if key == declName || detail != "Not definitionally equal" then
          diagnostics := diagnostics.push (Json.mkObj [("candidate", nameData key), ("detail", toJson detail)])
    if matched.isNone then failures := failures + 1
    rows := rows.push (Json.mkObj [("comparison", toJson comparison), ("name", nameData declName),
      ("matched", match matched with | none => Json.null | some key => nameData key),
      ("kernelChecked", toJson matched.isSome), ("diagnostics", toJson diagnostics)])
  let (different, differentDetail) ← conversion env (mkConst ``True) (mkConst ``False) true
  let literalTask : MetaM (Expr × Expr) := do
    return (← mkEq (mkNatLit 0) (mkNatLit 0), ← mkEq (mkNatLit 1) (mkNatLit 0))
  let (literalA, literalB) ← literalTask.run' |>.toIO'
    {fileName := "<NegativeControls>", fileMap := default} {env := env}
  let (changedLiteral, literalDetail) ← conversion env literalA literalB true
  let dataConstant := mkConst ``Nat.zero
  let preserved ← require (expandProofs full dataConstant)
  let controls := Json.mkObj [("distinctPropositionsRefused", toJson (!different)),
    ("distinctPropositionsDetail", toJson differentDetail), ("literalChangeRefused", toJson (!changedLiteral)),
    ("literalChangeDetail", toJson literalDetail), ("dataConstantPreserved", toJson (preserved == dataConstant))]
  let pass := helperFailures == 0 && failures == 0 && !different && !changedLiteral && preserved == dataConstant
  let report := Json.mkObj [("pass", toJson pass), ("rows", toJson rows),
    ("unmatched", natural failures), ("helperContacts", toJson helperContacts), ("negativeControls", controls),
    ("method", toJson "One admitted environment; faithful Expr/Level reification; only checked generated theorem values and the two identified actual matcher bodies expanded; universe instantiation; kernel checks of both Prop types and reflexivity conversion contacts. No data definition is unfolded by the expander.")]
  IO.FS.writeFile outputPath (report.pretty ++ "\n")
  IO.println s!"Proposition conversion: {requests.size - failures}/{requests.size}; negative controls refused"
  return if pass then 0 else 1

end Navier.Stokes3FrameInitCapture.ReuseCheck

unsafe def main (args : List String) : IO UInt32 :=
  match args with
  | ["propositions", searchPath, module, directory, manifestPath, requestsPath, outputPath] =>
      Navier.Stokes3FrameInitCapture.ReuseCheck.runPropositions searchPath module directory manifestPath requestsPath outputPath
  | ["attributes", searchPath, module, targetPath, outputPath] =>
      Navier.Stokes3FrameInitCapture.ReuseCheck.runAttributes searchPath module targetPath outputPath
  | ["kernel", searchPath, module, manifestPath, selection, targetPath, outputPath] =>
      Navier.Stokes3FrameInitCapture.ReuseCheck.exportKernel searchPath module manifestPath selection targetPath outputPath
  | _ => throw (IO.userError "Expected one-environment kernel or attributes export invocation")
