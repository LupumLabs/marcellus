import Lean.Util.CollectAxioms
import Navier.InitialPressure3Source.RationalCalls
import Navier.InitialPressure3Source.RationalRefinement

/-! Audit every declaration of the six qualified supplier modules and the
two accepted reusable refinement modules, including transitive type/value
dependencies. This is not a fixture, patch, or continuum theorem.
-/

namespace NavierInitialPressure3RefinementAudit

open Lean Elab Command

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private def typeValue (info : ConstantInfo) : NameSet :=
  info.type.getUsedConstantsAsSet ++ match info.value? (allowOpaque := true) with
    | some value => value.getUsedConstantsAsSet
    | none => {}

/-- Bounded total traversal, used by the audit mechanism only. -/
private def dependencyClosure (env : Environment) :
    Nat → List Name → NameSet → Except String NameSet
  | 0, _, _ => .error "dependency traversal cap"
  | _ + 1, [], seen => .ok seen
  | fuel + 1, constantName :: rest, seen =>
    if seen.contains constantName then dependencyClosure env fuel rest seen
    else match env.find? constantName with
      | none => .error s!"missing dependency {constantName}"
      | some info => dependencyClosure env fuel ((typeValue info).toList ++ rest)
          (seen.insert constantName)

private abbrev DependencyPath := List (Name × String)

private def typedEdges (info : ConstantInfo) : List (Name × String) :=
  let fromType := info.type.getUsedConstantsAsSet.toList.map (fun declarationName => (declarationName,"type"))
  let fromValue := match info.value? (allowOpaque := true) with
    | none => []
    | some value => value.getUsedConstantsAsSet.toList.map (fun declarationName => (declarationName,"value"))
  (fromType ++ fromValue).mergeSort (fun first second =>
    if first.1 == second.1 then first.2 ≤ second.2
    else first.1.toString ≤ second.1.toString)

private def findPath (env : Environment) (fuel : Nat)
    (pending : List DependencyPath) (seen : NameSet) (target : Name) :
    Except String (Option DependencyPath) :=
  let run : List DependencyPath → NameSet → Except String (Option DependencyPath) :=
    Nat.rec
      (motive := fun _ => List DependencyPath → NameSet → Except String (Option DependencyPath))
      (fun _ _ => .error "path traversal cap; absence not established")
      (fun _ next pending seen =>
        match pending with
        | [] => .ok none
        | currentPath :: remaining =>
          match currentPath with
          | [] => .error "empty diagnostic path"
          | (constantName,_) :: _ =>
            if constantName == target then .ok (some currentPath.reverse)
            else if seen.contains constantName then next remaining seen
            else match env.find? constantName with
              | none => .error s!"missing diagnostic declaration {constantName}"
              | some info => next ((typedEdges info).map (· :: currentPath) ++ remaining)
                  (seen.insert constantName))
      fuel
  run pending seen

private def violation (allowed : List Name) (constantName : Name)
    (info : ConstantInfo) : Option String :=
  if info.isUnsafe then some "unsafe"
  else if info.isPartial then some "partial"
  else match info with
    | .axiomInfo _ => if allowed.contains constantName then none else some "nonstandard axiom"
    | .opaqueInfo _ => if (info.value? (allowOpaque := true)).isSome then none else some "opaque body unavailable"
    | _ => none

private def pathJSON (path : Option DependencyPath) : Json :=
  match path with
  | none => Json.null
  | some path => Json.arr (path.toArray.map fun (declarationName,edgeKind) =>
      Json.mkObj [("name",toJson declarationName.toString),("incoming_edge",toJson edgeKind)])

run_cmd do
  let env ← getEnv
  let namespacePrefix := "Navier.InitialPressure3Source."
  let modules := ["Types","FunsExternal","Funs","Library","Gcd","RationalCalls","Euclid","RationalRefinement"].map (namespacePrefix ++ ·)
  let moduleNames := env.header.moduleNames
  let imported := (moduleNames.toList.map Name.toString).filter (·.startsWith namespacePrefix)
  unless imported.mergeSort (· ≤ ·) == modules.mergeSort (· ≤ ·) do
    throwError "supplier module census mismatch: {imported}"
  let owned := (env.constants.toList.filterMap fun (constantName,info) => do
    let index ← env.getModuleIdxFor? constantName
    if modules.contains moduleNames[index.toNat]!.toString then some (constantName,info) else none).mergeSort
      (fun left right => left.1.toString ≤ right.1.toString)
  unless !owned.isEmpty do throwError "empty owned inventory"
  let allowed : List Name := [``Classical.choice,``Quot.sound,``propext]
  let reached ← match dependencyClosure env 500000 (owned.map Prod.fst) {} with
    | .ok names => pure names
    | .error error => throwError error

  -- Report evidence before rejecting. The census still includes every owned
  -- declaration, even a compiler helper not reached from any named proof.
  let offending := (reached.toList.mergeSort (·.toString ≤ ·.toString)).findSome? fun declarationName => do
    let info ← env.find? declarationName
    let violationKind ← violation allowed declarationName info
    pure (declarationName,violationKind)
  if let some (offender,violationKind) := offending then
    let censusPath ← match findPath env 500000
        (owned.map fun entry => [(entry.1,"root")]) {} offender with
      | .ok (some path) => pure (some path)
      | .ok none => throwError "census closure/path inconsistency"
      | .error error => throwError error
    let namedRoots : List Name := [
      ``NavierInitialPressure3Source.cartesian.stokes3.stress.patch.initial_pressure.initial_pressure3,
      ``NavierInitialPressure3Source.cartesian.stokes3.stress.patch.initial_pressure.InitialPressure3.traction,
      ``Navier.InitialPressure3Source.Library.loop_of_unroll_ok,
      ``Navier.InitialPressure3Source.Library.loop_eq_unroll_of_ok,
      ``Navier.InitialPressure3Source.Gcd.signed_contact,
      ``Navier.InitialPressure3Source.Gcd.unsigned_contact,
      ``Navier.InitialPressure3Source.RationalCalls.scalar_div_positive,
      ``Navier.InitialPressure3Source.RationalCalls.multiply_control,
      ``Navier.InitialPressure3Source.Euclid.gcd_spec,
      ``Navier.InitialPressure3Source.RationalRefinement.new_successful]
    let mut namedPaths : Array Json := #[]
    for root in namedRoots do
      let path ← match findPath env 500000 [[(root,"root")]] {} offender with
        | .ok path => pure path
        | .error error => throwError error
      namedPaths := namedPaths.push (Json.mkObj [
        ("root",toJson root.toString),("traversal_complete",toJson true),
        ("reachable",toJson path.isSome),("path",pathJSON path)])
    logInfo m!"INITIAL_PRESSURE_AUDIT_REFUSAL {(Json.mkObj [
      ("offender",toJson offender.toString),("kind",toJson violationKind),
      ("direct_census_root",toJson (owned.any (fun entry => entry.1 == offender))),
      ("census_path",pathJSON censusPath),("named_paths",Json.arr namedPaths),
      ("graph",toJson "constant type/value expressions; compiler implementation metadata is separate"),
      ("owned_count",toJson owned.length),("reached_count",toJson reached.size)]).compress}"
    throwError "closed supplier audit refused: {offender}: {violationKind}"

  for constantName in reached.toList do
    let some info := env.find? constantName | throwError "missing reached declaration {constantName}"
    unless !info.isUnsafe && !info.isPartial do throwError "unsafe/partial dependency: {constantName}"
    match info with
    | .axiomInfo _ => unless allowed.contains constantName do throwError "nonstandard axiom: {constantName}"
    | .opaqueInfo _ => unless (info.value? (allowOpaque := true)).isSome do throwError "opaque body unavailable: {constantName}"
    | _ => pure ()
  let roots : List Name := [
    ``NavierInitialPressure3Source.cartesian.stokes3.stress.patch.initial_pressure.initial_pressure3,
    ``NavierInitialPressure3Source.cartesian.stokes3.stress.patch.initial_pressure.InitialPressure3.traction,
    ``Navier.InitialPressure3Source.Euclid.gcd_spec,
    ``Navier.InitialPressure3Source.RationalRefinement.new_successful]
  for root in roots do
    unless owned.any (fun entry => entry.1 == root) do throwError "actual emitted root absent: {root}"
  let mut inventory : Array Json := #[]
  for (constantName,info) in owned do
    match info with
    | .axiomInfo _ => throwError "owned axiom: {constantName}"
    | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
      unless (info.value? (allowOpaque := true)).isSome do throwError "owned body unavailable: {constantName}"
    | _ => pure ()
    let axioms := (← collectAxioms constantName).toList.mergeSort (·.toString ≤ ·.toString)
    unless axioms.all allowed.contains do throwError "nonstandard owned axiom closure: {constantName}: {axioms}"
    inventory := inventory.push (Json.mkObj [("name",toJson constantName.toString),("axioms",toJson (axioms.map Name.toString))])
  logInfo m!"INITIAL_PRESSURE_REFINEMENT_AUDIT {(Json.mkObj [
    ("status",toJson "PASS"),("scope",toJson "closed six-module supplier plus total signed Euclid and reusable successful constructor refinement; fixture/patch/PDE theorem pending"),
    ("modules",toJson modules),("owned_count",toJson owned.length),("reached_count",toJson reached.size),
    ("roots",toJson (roots.map Name.toString)),("inventory",Json.arr inventory)]).compress}"

end NavierInitialPressure3RefinementAudit
