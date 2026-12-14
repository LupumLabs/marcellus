import Navier.Evidence.Audit

/-!
# Reviewed inputs to mathematical claims

Lean supplies the actual telescope, dependency references and axiom closure.
The author classifies each proof binder. A shared label denotes the same
proposition schema over its used parameters, possibly at different instances.
It does not establish that any particular instance has been supplied.
-/

namespace Navier.Evidence.Obligations

open Lean Meta
set_option autoImplicit false

/-- A domain restriction, analytic estimate, witness or successful computation. -/
inductive Kind where
  | domain | bound | witness | replay
  deriving BEq

structure Input where
  binder : Name
  kind : Kind
  label : Name
  deriving BEq

structure Claim where
  result : Name
  inputs : List Input

private structure Entry where
  kind : Kind
  schema : Expr
  users : Array String

def describe : Kind → String
  | .domain => "domain"
  | .bound => "bound"
  | .witness => "witness"
  | .replay => "replay"

private def register (entries : NameMap Entry) (input : Input) (schema : Expr)
    (owner : Name) : MetaM (NameMap Entry) := do
  let user := s!"{owner}.{input.binder}"
  let key := input.label
  let some old := entries.find? key
    | return entries.insert key ⟨input.kind, schema, #[user]⟩
  unless old.kind == input.kind && old.schema == schema do
    throwError "inconsistent obligation {key} at {user}"
  return entries.insert key { old with users := old.users.push user }

structure Review where
  text : String
  uses : NameMap (Array Name)

/-- Only direct references between listed proofs are reported. The type and
constructor fingerprints come from the same inspection used by capture audits. -/
def review (claims : List Claim) : MetaM Review := do
  let mut names : NameSet := {}
  for claim in claims do
    if names.contains claim.result then throwError "duplicate claim"
    names := names.insert claim.result
  let mut entries : NameMap Entry := {}
  let mut rows := #[]
  let mut uses := {}
  for claim in claims do
    let n := claim.result
    let row ← inspect n
    let .thmInfo thm ← getConstInfo n | throwError "{n} is not a theorem"
    let dependencies := (thm.value.getUsedConstants.filter names.contains).qsort Name.lt
    uses := uses.insert n dependencies
    let (updated, params) ← forallTelescope thm.type fun xs _ => do
      let mut remaining := claim.inputs
      let mut table := entries
      let mut data := #[]
      let mut context := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        if ← isProp d.type then
          let input :: rest := remaining | throwError "unclassified premise {n}.{d.userName}"
          unless input.binder == d.userName do
            throwError "expected {n}.{input.binder}, found {d.userName}"
          let schema ← mkForallFVars context d.type (usedOnly := true)
          table ← register table input schema n
          remaining := rest
        else
          data := data.push (binderSummary (← getEnv) d)
        context := context.push x
      unless remaining.isEmpty do throwError "extra premise classification for {n}"
      return (table, data)
    entries := updated
    rows := rows.push row
    unless params.isEmpty do rows := rows.push ("  parameters " ++ ", ".intercalate params.toList)
    unless dependencies.isEmpty do
      rows := rows.push ("  uses " ++ ", ".intercalate (dependencies.toList.map toString))
  rows := rows.push "Obligations by consumer"
  for (key, item) in entries.toList.mergeSort (fun a b => Name.lt a.1 b.1) do
    rows := rows.push s!"{describe item.kind} {key} ({item.users.size}) {", ".intercalate item.users.toList}"
  return ⟨"\n".intercalate rows.toList, uses⟩

def inventory (claims : List Claim) : MetaM String := do
  return (← review claims).text

end Navier.Evidence.Obligations
