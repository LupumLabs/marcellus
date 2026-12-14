import Lean

/-!
# Auditing a curated certificate interface

The roles are review decisions. Check the corresponding statement shapes against the named
function and constructors, then snapshot the actual theorem types and premises with
`#guard_msgs`. A fingerprint is the toolchain's expression hash, useful for noticing edits.
It does not attest to the definitions of constants mentioned in the expression.

The summary lists top-level proof arguments, including implicit ones. A separate count
flags conditional conclusions under lets and conjunctions. Neither scan unfolds definitions
or lists data parameters. No premise count is a claim of logical independence.
For a structure premise we also pin its constructor type, since changing its fields need
not change the theorem type. Axiom closure is checked independently of the snapshot.
-/

namespace Navier.Evidence

open Lean Meta

set_option autoImplicit false

/-- The result constructor and the status that means acceptance. -/
structure Outcome where
  ok : Name
  accepted : Name

/-- How a theorem relates to the extracted function. -/
inductive Role where
  | status
  | acceptanceIff
  | forward
  | meaning
  | valueIff
  | valueMeaning
  deriving BEq

instance : ToString Role where
  toString
    | .status => "status"
    | .acceptanceIff => "acceptanceIff"
    | .forward => "forward"
    | .meaning => "meaning"
    | .valueIff => "valueIff"
    | .valueMeaning => "valueMeaning"

/-- One extracted function with reviewed arithmetic and mathematical claims. -/
structure Subject where
  root : Name
  claims : List (Role × Name)

private def result? (o : Outcome) (root : Name) (e : Expr) : Option Expr := do
  let (_, lhs, rhs) ← e.eq?
  guard (lhs.isAppOf root && rhs.isAppOfArity o.ok 2)
  return rhs.appArg!

private def accepts (o : Outcome) (root : Name) (e : Expr) : Bool :=
  (result? o root e).any (·.isConstOf o.accepted)

/-- Recognize a returned witness `∃ b, f … = ok b ∧ ...`. -/
private def witness? (o : Outcome) (root : Name) (e : Expr) : Option Expr := do
  let (_, .lam _ _ body _) ← e.app2? ``Exists | none
  let (eq, spec) ← body.and?
  guard ((← result? o root eq) == .bvar 0)
  return spec

private def matchesRole (o : Outcome) (root : Name) (role : Role) (runs : Nat)
    (premises : Array String) (body : Expr) : Bool :=
  match role with
  | .status => premises.isEmpty && runs == 0 && (result? o root body).any (·.isIte)
  | .acceptanceIff => premises.isEmpty && runs == 0 && body.iff?.any (accepts o root ·.1)
  | .forward => premises.isEmpty && runs == 1
  | .meaning => runs > 0
  | .valueIff => premises.isEmpty && runs == 0 && (witness? o root body).any fun spec =>
      spec.isForall && spec.bindingBody!.iff?.isSome
  | .valueMeaning => runs == 0 && (witness? o root body).isSome

/-- Refuse unapproved axioms even if someone updates a snapshot. -/
def auditAxioms (n : Name) : CoreM Unit := do
  discard <| getConstInfo n
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in ← collectAxioms n do
    unless allowed.contains ax do throwError "{n} depends on unapproved axiom {ax}"

def binderLabel (name : Name) : String :=
  if name.hasMacroScopes || name.isAnonymous then "_" else toString name

def binderSummary (env : Environment) (d : LocalDecl) : String := Id.run do
  let binder := binderLabel d.userName
  let some head := d.type.getAppFn.constName? | return binder
  let some s := getStructureInfo? env head | return binder
  let fields := ", ".intercalate (s.fieldNames.toList.map toString)
  return s!"{binder} : {head}({fields}) #{(getStructureCtor env head).type.hash}"

/-- Top-level proof arguments, distinguished from hypotheses in a conclusion. -/
structure Premises where
  acceptances : Nat
  other : Array String
  branches : Array (Array String)

private partial def conjuncts (e : Expr) : Array Expr :=
  match e with
  | .mdata _ body => conjuncts body
  | .letE _ _ v body _ => conjuncts (body.instantiate1 v)
  | _ => match e.and? with
    | some (left, right) => conjuncts left ++ conjuncts right
    | none => #[e]

private partial def nested (e : Expr) : MetaM (Array String) := do
  if let .mdata _ body := e then return ← nested body
  if e.isLet then
    return ← lambdaLetTelescope e fun _ body => nested body
  if let some (left, right) := e.and? then
    return (← nested left) ++ (← nested right)
  if e.isForall then
    return ← forallTelescope e fun xs body => do
      let mut names := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        if ← isProp d.type then names := names.push (binderLabel d.userName)
      return names ++ (← nested body)
  return #[]

/-- Count only an exact successful run as acceptance. A rejected run, an implication
mentioning the checker, or an implicit proof argument still needs an account. -/
def premises (xs : Array Expr) (body : Expr) (subject : Option (Outcome × Name)) :
    MetaM Premises := do
  let mut other := #[]
  let mut runs := 0
  for x in xs do
    let d ← x.fvarId!.getDecl
    unless ← isProp d.type do continue
    if let some (o, root) := subject then
      if accepts o root d.type then
        runs := runs + 1
        continue
    other := other.push (binderSummary (← getEnv) d)
  return ⟨runs, other, ← (conjuncts body).mapM nested⟩

/-- The same premise summary drives discovery and promotion. -/
def Premises.summary (ps : Premises) : String :=
  let args := match ps.acceptances with
    | 0 => ps.other
    | 1 => #["acceptance"] ++ ps.other
    | n => #[s!"{n} acceptances"] ++ ps.other
  if args.isEmpty then "none" else ", ".intercalate args.toList

/-- Also watch selected definitions whose names alone appear in theorem types. -/
def definitionRow (n : Name) : CoreM String := do
  let .defnInfo f ← getConstInfo n | throwError "{n} is not a definition"
  auditAxioms n
  return s!"{n} #{f.value.hash}"

/-- Inspect a theorem, optionally checking its relationship to a captured function. -/
def inspect (n : Name) (claim : Option (Outcome × Name × Role) := none) : MetaM String := do
  let .thmInfo thm ← getConstInfo n | throwError "{n} is not a theorem"
  auditAxioms n
  forallTelescope thm.type fun xs body => do
    let ps ← premises xs body (claim.map fun (o, k, _) => (o, k))
    if let some (o, root, role) := claim then
      unless matchesRole o root role ps.acceptances ps.other body do
        throwError "{n} does not match {toString role} for {root}"
    let nested := ps.branches.foldl (fun n branch => n + branch.size) 0
    let note := if nested == 0 then "" else s!" (nested proof binders: {nested})"
    return s!"{n} #{thm.type.hash} requires {ps.summary}{note}"

/-- Check each reviewed subject has both arithmetic and meaning. -/
def audit (o : Outcome) (subjects : List Subject) : MetaM String := do
  let mut seen : NameSet := {}
  let mut rows : NameSet := {}
  let mut lines := #[]
  for ⟨root, claims⟩ in subjects do
    if seen.contains root then throwError "duplicate subject {root}"
    seen := seen.insert root
    lines := lines.push (← definitionRow root)
    let meaning := fun (r : Role) => r == .meaning || r == .valueMeaning
    unless claims.any (meaning ·.1) && claims.any (!meaning ·.1) do
      throwError "{root} needs both arithmetic and meaning"
    for (role, n) in claims do
      if rows.contains n then throwError "duplicate claim {n}"
      rows := rows.insert n
      let row ← inspect n (some (o, root, role))
      lines := lines.push s!"  {role} {row}"
  return "\n".intercalate lines.toList

-- Ask for the dependencies of an existing opaque declaration without invoking it.
/-- error: Lean.reduceBool depends on unapproved axiom Lean.trustCompiler -/
#guard_msgs in
run_cmd Lean.Elab.Command.liftCoreM (auditAxioms `Lean.reduceBool)

-- An implicit constraint and a failed call both survive beside an accepted call.
private def probe (b : Bool) := some b

private theorem mixed (x y : Bool) {hidden : x ≠ y}
    (failed : probe x = some false) (passed : probe y = some true) :
    probe x = some false ∧ probe y = some true ∧ (x = y → False) :=
  ⟨failed, passed, hidden⟩

run_cmd Lean.Elab.Command.liftTermElabM do
  let type := (← getConstInfo ``mixed).type
  forallTelescope type fun xs body => do
    let ps ← premises xs body (some (⟨``Option.some, ``Bool.true⟩, ``probe))
    unless ps.summary == "acceptance, hidden, failed" && ps.branches == #[#[], #[], #["_"]] do
      throwError "lost proof obligations: {ps.summary}, {ps.branches}"

end Navier.Evidence
