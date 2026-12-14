import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.DeriveFintype

/-!
# Refusal precedence by constructor order

A refusal enum lists its reasons in the order in which the checks run. `FirstByRank rank fails r`
says that the check of reason `r` fails and the check of every reason of smaller rank passes.
With `rank` the constructor index `ctorIdx` that Lean derives for every inductive type, the
declaration order of the enum is the precedence, and a refusal precedence theorem stated with
`FirstByRank` needs no separate list of the order.

`RT0Repair.Precedence` and `RT0Episode.Precedence` state such theorems for the extracted RT₀
entry points. The controls below show what the statement depends on. `model_first_by_rank` holds
for a two-check chain whose enum lists its reasons in check order, and `swapped_not_first_by_rank`
shows that the same chain fails the statement when only the enum's order is swapped. The pair
`checkMajor_crossed` and `leafMajor_crossed` shows that two loops over the same checks and leaves,
nested the two ways, name different refusals on one input, so a precedence statement for a
looped kernel fixes the nesting as well as the enum.
-/

namespace Navier.HangingFaceFluxSource.Precedence

/-- The check of `r` fails and the check of every reason of smaller rank passes. -/
def FirstByRank {E : Type} (rank : E → ℕ) (fails : E → Prop) (r : E) : Prop :=
  fails r ∧ ∀ s, rank s < rank r → ¬ fails s

instance {E : Type} [Fintype E] (rank : E → ℕ) (fails : E → Prop) [DecidablePred fails] :
    DecidablePred (FirstByRank rank fails) := fun r => by
  unfold FirstByRank
  infer_instance

/-- Two reasons in check order. -/
inductive ModelReason
  | first
  | second
  deriving DecidableEq, Fintype

/-- The check of each `ModelReason`: the first check fails on `a`, the second on `b`. -/
def modelFails (a b : Bool) : ModelReason → Prop
  | .first => a = true
  | .second => b = true

instance (a b : Bool) : DecidablePred (modelFails a b) := fun r => by
  cases r <;> unfold modelFails <;> infer_instance

/-- A chain that runs the first check, then the second. -/
def modelCheck (a b : Bool) : Option ModelReason :=
  if a then some .first else if b then some .second else none

/-- The chain refuses with `r` exactly when `r` is first by constructor index. -/
theorem model_first_by_rank :
    ∀ a b r, modelCheck a b = some r ↔ FirstByRank ModelReason.ctorIdx (modelFails a b) r := by
  decide

/-- The same two reasons with the constructors declared in the other order. -/
inductive SwappedReason
  | second
  | first
  deriving DecidableEq, Fintype

/-- The check of each `SwappedReason`, as for `ModelReason`. -/
def swappedFails (a b : Bool) : SwappedReason → Prop
  | .first => a = true
  | .second => b = true

instance (a b : Bool) : DecidablePred (swappedFails a b) := fun r => by
  cases r <;> unfold swappedFails <;> infer_instance

/-- The same chain over `SwappedReason`: the first check still runs first. -/
def swappedCheck (a b : Bool) : Option SwappedReason :=
  if a then some .first else if b then some .second else none

/-- With only the enum's order swapped the statement fails: when both checks fail, the chain
refuses with `first`, while `second` has the smaller constructor index and fails too. -/
theorem swapped_not_first_by_rank :
    ¬ ∀ a b r, swappedCheck a b = some r ↔
      FirstByRank SwappedReason.ctorIdx (swappedFails a b) r := by
  decide

/-- Two reasons that are both first by rank are equal, when two failing reasons of one rank are
equal. -/
theorem FirstByRank.unique {E : Type} {rank : E → ℕ} {fails : E → Prop} {r s : E}
    (hr : FirstByRank rank fails r) (hs : FirstByRank rank fails s)
    (inj : ∀ a b, rank a = rank b → fails a → fails b → a = b) : r = s := by
  rcases lt_trichotomy (rank r) (rank s) with h | h | h
  · exact absurd hr.1 (hs.2 r h)
  · exact inj r s h hr.1 hs.1
  · exact absurd hs.1 (hr.2 s h)

/-! ## Nesting of a looped check -/

/-- The first failure over checks `c` and leaves `k`, checks outermost. -/
def checkMajor (bad : Fin 2 → Fin 2 → Bool) : Option (Fin 2 × Fin 2) :=
  (List.finRange 2).findSome? fun c =>
    ((List.finRange 2).find? fun k => bad c k).map fun k => (c, k)

/-- The first failure over checks `c` and leaves `k`, leaves outermost. -/
def leafMajor (bad : Fin 2 → Fin 2 → Bool) : Option (Fin 2 × Fin 2) :=
  (List.finRange 2).findSome? fun k =>
    ((List.finRange 2).find? fun c => bad c k).map fun c => (c, k)

/-- Leaf `0` fails check `1` and leaf `1` fails check `0`. -/
def crossed (c k : Fin 2) : Bool := (c.val, k.val) == (1, 0) || (c.val, k.val) == (0, 1)

/-- Checks outermost: check `0` at leaf `1`. -/
theorem checkMajor_crossed : checkMajor crossed = some (0, 1) := by decide

/-- Leaves outermost: check `1` at leaf `0`. -/
theorem leafMajor_crossed : leafMajor crossed = some (1, 0) := by decide

end Navier.HangingFaceFluxSource.Precedence
