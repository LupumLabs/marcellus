import Navier.Evidence.Federation

namespace Navier.Evidence.Obligations.Regression

theorem hidden {n : Nat} {p : n < 2} : n < 2 := p
theorem stronger {n : Nat} (p : n < 1) : n < 1 := p
theorem other {k : Nat} (h : k < 2) : k < 2 := h
theorem bundled (p : True) : True ∧ (False → False) := ⟨p, id⟩

open Lean Elab Command

/-- error: unclassified premise Navier.Evidence.Obligations.Regression.hidden.p -/
#guard_msgs in
run_cmd liftTermElabM do
  discard <| inventory [⟨``hidden, []⟩]

/-- error: extra premise classification for Navier.Evidence.Obligations.Regression.hidden -/
#guard_msgs in
run_cmd liftTermElabM do
  discard <| inventory [⟨``hidden, [⟨`p, .domain, `small⟩, ⟨`q, .domain, `extra⟩]⟩]

/-- error: inconsistent obligation small at Navier.Evidence.Obligations.Regression.stronger.p -/
#guard_msgs in
run_cmd liftTermElabM do
  discard <| inventory [⟨``hidden, [⟨`p, .domain, `small⟩]⟩, ⟨``stronger, [⟨`p, .domain, `small⟩]⟩]

/-- error: expected Navier.Evidence.Obligations.Regression.hidden.q, found p -/
#guard_msgs in
run_cmd liftTermElabM do
  discard <| inventory [⟨``hidden, [⟨`q, .domain, `small⟩]⟩]

/-- error: inconsistent obligation small at Navier.Evidence.Obligations.Regression.other.h -/
#guard_msgs in
run_cmd liftTermElabM do
  discard <| inventory [⟨``hidden, [⟨`p, .domain, `small⟩]⟩, ⟨``other, [⟨`h, .bound, `small⟩]⟩]

/-- error: duplicate claim -/
#guard_msgs in
run_cmd liftTermElabM do
  discard <| inventory [⟨``hidden, []⟩, ⟨``hidden, []⟩]

run_cmd liftTermElabM do
  let result ← inventory [⟨``hidden, [⟨`p, .domain, `small⟩]⟩, ⟨``other, [⟨`h, .domain, `small⟩]⟩,
    ⟨``bundled, [⟨`p, .domain, `given⟩]⟩]
  unless result.contains "domain small (2)" && result.contains "nested proof binders: 1" do
    throwError "lost shared or nested obligations"

theorem pair (p q : True) : True := (And.intro p q).1
theorem single (p : True) : True := pair p trivial
theorem weakened (p : True) : True ∨ False := Or.inl (pair p trivial)
theorem independent (p : True) : True := p

private def first : Collection :=
  ⟨`first, [⟨``pair, [⟨`p, .domain, `given⟩, ⟨`q, .domain, `given⟩]⟩], []⟩

private def second (result : Name) (label : Name := `given) : Collection :=
  ⟨`second, [⟨result, [⟨`p, .domain, label⟩]⟩], []⟩

private def omitSecond (result : Name) : Reduction := ⟨``pair, `q, result⟩

run_cmd liftTermElabM do
  let checked ← catalogue [first, second ``single] [omitSecond ``single]
  unless checked.summary.contains "given: 2 claims, 3 occurrences across 2 collections" do
    throwError "repeated inputs must not inflate distinct consumer counts"

/-- error: duplicate collection -/
#guard_msgs in
run_cmd liftTermElabM do
  discard <| catalogue [first, first]

/-- error: inconsistent obligation given at Navier.Evidence.Obligations.Regression.stronger.p -/
#guard_msgs in
run_cmd liftTermElabM do
  discard <| catalogue [first, second ``stronger]

/-- error: changed classifications in Navier.Evidence.Obligations.Regression.single -/
#guard_msgs in
run_cmd liftTermElabM do
  discard <| catalogue [first, second ``single `other] [omitSecond ``single]

/-- error: changed residual statement in Navier.Evidence.Obligations.Regression.weakened -/
#guard_msgs in
run_cmd liftTermElabM do
  discard <| catalogue [first, second ``weakened] [omitSecond ``weakened]

/-- error: Navier.Evidence.Obligations.Regression.independent does not reference
Navier.Evidence.Obligations.Regression.pair -/
#guard_msgs (whitespace := lax) in
run_cmd liftTermElabM do
  discard <| catalogue [first, second ``independent] [omitSecond ``independent]

end Navier.Evidence.Obligations.Regression
