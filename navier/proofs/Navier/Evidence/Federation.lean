import Navier.Evidence.Obligations

/-!
# Cross-inventory checks

Concatenating the reviewed rows before inspection enforces the same
proposition schema for each shared label across collections. An explicit
reduction checks the statement after omitting one premise. A proof
reference alone would not establish this.
-/

namespace Navier.Evidence.Obligations

open Lean Meta
set_option autoImplicit false

structure Collection where
  name : Name
  claims : List Claim
  definitions : List Name

structure Reduction where
  original : Name
  binder : Name
  reduced : Name

private def findClaim (claims : List Claim) (name : Name) : MetaM Claim := do
  let some row := claims.find? (·.result == name) | throwError "unlisted claim {name}"
  return row

/-- Reject a change of conclusion, retained premises or their classifications.
The reduced theorem must invoke the original theorem directly. -/
private def checkReduction (claims : List Claim) (checked : Review) (r : Reduction) :
    MetaM Unit := do
  let source ← findClaim claims r.original
  let target ← findClaim claims r.reduced
  let kept := source.inputs.filter (·.binder != r.binder)
  unless kept.length + 1 == source.inputs.length do
    throwError "expected one proof premise {r.original}.{r.binder}"
  unless kept == target.inputs do
    throwError "changed classifications in {r.reduced}"
  unless ((checked.uses.find? r.reduced).getD #[]).contains r.original do
    throwError "{r.reduced} does not reference {r.original}"
  let original ← getConstInfo r.original
  let reduced ← getConstInfo r.reduced
  unless original.levelParams.length == reduced.levelParams.length do
    throwError "changed universe arity in {r.reduced}"
  let targetType := reduced.type.instantiateLevelParams reduced.levelParams
    (original.levelParams.map Level.param)
  forallTelescope original.type fun xs body => do
    let remaining ← xs.filterM fun x => do
      let d ← x.fvarId!.getDecl
      return d.userName != r.binder || !(← isProp d.type)
    let expected ← mkForallFVars remaining body
    if expected.hasFVar then throwError "dependent premise {r.original}.{r.binder}"
    unless ← isDefEq expected targetType do
      throwError "changed residual statement in {r.reduced}"

private def inputJson (i : Input) : Json :=
  Json.mkObj [("binder", toJson i.binder), ("kind", toJson (describe i.kind)),
    ("label", toJson i.label)]

private def reductionJson (r : Reduction) : Json :=
  Json.mkObj [("original", toJson r.original), ("binder", toJson r.binder),
    ("reduced", toJson r.reduced)]

structure Catalogue where
  summary : String
  graph : Json

/-- Count distinct consumers separately from repeated uses in one theorem.
The graph records the reviewed inputs, never a transitive union of assumptions. -/
def catalogue (collections : List Collection) (reductions : List Reduction := []) :
    MetaM Catalogue := do
  let names := collections.map (·.name)
  unless names.eraseDups.length == names.length do throwError "duplicate collection"
  let claims := collections.flatMap (·.claims)
  let checked ← review claims
  for r in reductions do checkReduction claims checked r
  let mut rows := #[]
  let mut groups := #[]
  let mut users : NameMap NameSet := {}
  let mut owners : NameMap NameSet := {}
  let mut counts : NameMap Nat := {}
  let mut shared := #[]
  let mut occurrences := 0
  for group in collections do
    let mut nodes := #[]
    for c in group.claims do
      for i in c.inputs do
        let key := i.label
        users := users.insert key (((users.find? key).getD {}).insert c.result)
        owners := owners.insert key (((owners.find? key).getD {}).insert group.name)
        counts := counts.insert key ((counts.find? key).getD 0 + 1)
        occurrences := occurrences + 1
      let info ← getConstInfo c.result
      nodes := nodes.push (Json.mkObj [("result", toJson c.result),
        ("typeHash", toJson (toString info.type.hash)), ("inputs", toJson (c.inputs.map inputJson)),
        ("uses", toJson ((checked.uses.find? c.result).getD #[]))])
    let defs ← group.definitions.mapM fun n => do
      let .defnInfo info ← getConstInfo n | throwError "{n} is not a definition"
      auditAxioms n
      return Json.mkObj [("name", toJson n), ("valueHash", toJson (toString info.value.hash))]
    groups := groups.push (Json.mkObj [("name", toJson group.name),
      ("claims", toJson nodes), ("definitions", toJson defs)])
    rows := rows.push s!"{group.name}: {nodes.size} claims, {defs.length} definitions"
  for (key, refs) in users.toList.mergeSort (fun a b => Name.lt a.1 b.1) do
    let n := (counts.find? key).getD 0
    let domains := ((owners.find? key).getD {}).toList
    if domains.length > 1 then
      rows := rows.push s!"{key}: {refs.toList.length} claims, {n} occurrences across {domains.length} collections"
    shared := shared.push (Json.mkObj [("label", toJson key), ("occurrences", toJson n),
      ("consumers", toJson (refs.toList.mergeSort Name.lt))])
  for r in reductions do
    rows := rows.push s!"{r.reduced} omits {r.original}.{r.binder}"
  rows := rows.push s!"Total: {claims.length} claims, {occurrences} occurrences, {users.toList.length} labels"
  return ⟨"\n".intercalate rows.toList, Json.mkObj [("collections", toJson groups),
    ("obligations", toJson shared), ("reductions", toJson (reductions.map reductionJson))]⟩

end Navier.Evidence.Obligations
