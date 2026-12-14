import Max.Fracture.CollectiveFractureCappedEnergy
import Mathlib.Data.Rat.BigOperators

/-! Postorder replay of current spring forests with prescribed displacements. -/

namespace Max.CollectiveFracture.Postorder

open scoped BigOperators

set_option autoImplicit false

/-- A current spring belongs to its child row. Its other endpoint is a later vertex. -/
structure ParentSpring (n : ℕ) where
  vertex : Fin n
  stiffness : ℚ
  charge : ℚ
  stiffness_pos : 0 < stiffness
  charge_pos : 0 < charge

structure Vertex (n : ℕ) where
  anchor : Option ℚ
  parent : Option (ParentSpring n)

/-- All positions in the input are vertices. A root row has no current spring ID. -/
structure Forest (n : ℕ) where
  row : Fin n → Vertex n
  parent_later : ∀ i spring, (row i).parent = some spring → i < spring.vertex

variable {n : ℕ}

namespace Forest

/-- At a root the unused edge slot has equal endpoints and positive dummy data.
Only slots with a physical parent spring occur in the current set. -/
def toInstance (forest : Forest n) : Instance (Fin n) (Fin n) where
  source i := i
  target i := ((forest.row i).parent.map ParentSpring.vertex).getD i
  stiffness i := ((forest.row i).parent.map ParentSpring.stiffness).getD 1
  cost i := ((forest.row i).parent.map ParentSpring.charge).getD 1
  stiffness_pos i := by
    cases (forest.row i).parent with
    | none => simp
    | some spring => simpa using spring.stiffness_pos
  cost_pos i := by
    cases (forest.row i).parent with
    | none => simp
    | some spring => simpa using spring.charge_pos
  current := Finset.univ.filter (fun i => (forest.row i).parent.isSome)
  anchor i := (forest.row i).anchor

@[simp] theorem mem_current (forest : Forest n) (i : Fin n) :
    i ∈ forest.toInstance.current ↔ (forest.row i).parent.isSome := by
  simp [toInstance]

/-- Incoming messages are indexed by the actual current springs ending at this row. -/
def children (forest : Forest n) (v : Fin n) : Finset (Fin n) :=
  forest.toInstance.current.filter (fun i => forest.toInstance.target i = v)

theorem mem_children (forest : Forest n) (v i : Fin n) :
    i ∈ forest.children v ↔ ∃ spring, (forest.row i).parent = some spring ∧ spring.vertex = v := by
  cases h : (forest.row i).parent <;> simp [children, toInstance, h]

theorem child_lt (forest : Forest n) {v i : Fin n} (child : i ∈ forest.children v) : i < v := by
  obtain ⟨spring, parent, rfl⟩ := (forest.mem_children v i).mp child
  exact forest.parent_later i spring parent

def incoming {F : Type*} [Field F] [CharZero F] [LinearOrder F] (forest : Forest n)
    (message : Fin n → Envelope) (v : Fin n) (x : F) : F :=
  ∑ i ∈ forest.children v, (message i).eval x

@[simp] theorem coe_incoming (forest : Forest n) (message : Fin n → Envelope) (v : Fin n)
    (x : ℚ) : ((forest.incoming message v x : ℚ) : ℝ) = forest.incoming message v (x : ℝ) := by
  simp only [incoming, Rat.cast_sum, Envelope.coe_eval]

def rootContribution (forest : Forest n) (rootValue : Fin n → ℚ) (i : Fin n) : ℚ :=
  if (forest.row i).parent.isNone then rootValue i else 0

def rootTotal (forest : Forest n) (rootValue : Fin n → ℚ) : ℚ :=
  ∑ i, forest.rootContribution rootValue i

end Forest

/-- Exact substitution at a prescribed vertex leaves one quadratic and one constant. -/
def anchoredMessage (coordinate cost : ℚ) (spring : ParentSpring n) : Envelope :=
  (Envelope.singleton (.quadratic spring.stiffness coordinate cost spring.stiffness_pos)).union
    (Envelope.singleton (.constant (cost + spring.charge)))

theorem anchoredMessage_eval (coordinate cost : ℚ) (spring : ParentSpring n) (x : ℝ) :
    (anchoredMessage coordinate cost spring).eval x =
      (cost : ℝ) + min ((spring.stiffness : ℝ) * (x - (coordinate : ℝ)) ^ 2 / 2)
        (spring.charge : ℝ) := by
  simp only [anchoredMessage, Envelope.eval_union, Envelope.eval_singleton,
    Response.eval_quadratic, Response.eval_constant, Rat.cast_add, add_min]
  rw [add_comm ((spring.stiffness : ℝ) * (x - ↑coordinate) ^ 2 / 2)]

/-- A free vertex uses the minimum of its entire aggregate for the rupture reset. -/
def outgoingFor (anchor : Option ℚ) (aggregate : Envelope) (anchoredCost : ℚ)
    (spring : ParentSpring n) : Envelope :=
  match anchor with
  | none => aggregate.advance spring.stiffness spring.stiffness_pos spring.charge
  | some a => anchoredMessage a anchoredCost spring

def rootFor (anchor : Option ℚ) (aggregate : Envelope) (anchoredCost : ℚ) : ℚ :=
  match anchor with
  | none => aggregate.minimum
  | some _ => anchoredCost

namespace Forest

/-- Sum arbitrary lower messages received along the physical children of a vertex. -/
noncomputable def incomingValue (forest : Forest n) (send : Fin n → ℝ → ℝ) (v : Fin n) (x : ℝ) : ℝ :=
  ∑ i ∈ forest.children v, send i x

private theorem sum_incoming (forest : Forest n) (send : Fin n → ℝ → ℝ)
    (u : Fin n → ℝ) : ∑ v, forest.incomingValue send v (u v) =
    ∑ i ∈ forest.toInstance.current, send i (u (forest.toInstance.target i)) := by
  calc
    _ = ∑ v, ∑ i ∈ forest.children v, send i (u (forest.toInstance.target i)) := by
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro i member
      rw [(Finset.mem_filter.mp member).2]
    _ = _ := Finset.sum_fiberwise forest.toInstance.current forest.toInstance.target _

/-- The sum of the root bounds is valid when each physical spring pays for its
child's outgoing message and every root bound is paid for by its incoming messages. -/
theorem lowerBound_of_functions (forest : Forest n) (send : Fin n → ℝ → ℝ)
    (rootValue : Fin n → ℚ)
    (root_le : ∀ (u : Fin n → ℝ), forest.toInstance.Feasible u → ∀ v,
      (forest.row v).parent = none → (rootValue v : ℝ) ≤ forest.incomingValue send v (u v))
    (send_le : ∀ (u : Fin n → ℝ), forest.toInstance.Feasible u → ∀ v spring,
      (forest.row v).parent = some spring → send v (u spring.vertex) ≤
        forest.incomingValue send v (u v) +
          min ((spring.stiffness : ℝ) * (u spring.vertex - u v)^2/2) (spring.charge : ℝ)) :
    forest.toInstance.LowerBound Context.root (forest.rootTotal rootValue : ℝ) := by
  apply (forest.toInstance.lowerBound_root_iff_cappedEnergy _).mpr
  intro u feasible
  let sent (i : Fin n) := send i (u (forest.toInstance.target i))
  let energy (i : Fin n) := min ((forest.toInstance.stiffness i : ℝ) *
    forest.toInstance.drop u i ^ 2 / 2) (forest.toInstance.cost i : ℝ)
  have step (v : Fin n) :
      (forest.rootContribution rootValue v : ℝ) +
        (if v ∈ forest.toInstance.current then sent v else 0) ≤
        forest.incomingValue send v (u v) + (if v ∈ forest.toInstance.current then energy v else 0) := by
    cases parent : (forest.row v).parent with
    | none =>
      simpa [rootContribution, parent] using root_le u feasible v parent
    | some spring =>
      simpa [rootContribution, sent, energy, Instance.drop, toInstance, parent,
        sub_sq_comm (u v) (u spring.vertex)] using send_le u feasible v spring parent
  have total := Finset.sum_le_sum (s := Finset.univ) (fun v _ => step v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, forest.sum_incoming send u,
    ← Finset.sum_filter, ← Finset.sum_filter] at total
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at total
  change (∑ v, (forest.rootContribution rootValue v : ℝ)) + ∑ i ∈ forest.toInstance.current, sent i ≤
    (∑ i ∈ forest.toInstance.current, sent i) + ∑ i ∈ forest.toInstance.current, energy i at total
  rw [add_comm (∑ i ∈ forest.toInstance.current, sent i)] at total
  simpa only [rootTotal, Rat.cast_sum, Instance.cappedEnergy, energy, sent] using
    (le_of_add_le_add_right total)

/-- Specialization of the forest bound to whole-line response envelopes. -/
theorem lowerBound_of_local (forest : Forest n) (message : Fin n → Envelope)
    (rootValue : Fin n → ℚ)
    (root_le : ∀ (u : Fin n → ℝ), forest.toInstance.Feasible u → ∀ v,
      (forest.row v).parent = none → (rootValue v : ℝ) ≤ forest.incoming message v (u v))
    (send_le : ∀ (u : Fin n → ℝ), forest.toInstance.Feasible u → ∀ v spring,
      (forest.row v).parent = some spring → (message v).eval (u spring.vertex) ≤
        forest.incoming message v (u v) +
          min ((spring.stiffness : ℝ) * (u spring.vertex - u v)^2/2) (spring.charge : ℝ)) :
    forest.toInstance.LowerBound Context.root (forest.rootTotal rootValue : ℝ) :=
  forest.lowerBound_of_functions (fun i => (message i).eval) rootValue root_le send_le

/-- Each free aggregate covers every child message on the full line. An anchored
row only needs their exact sum at the prescribed displacement. The outgoing and
root comparisons use the same row, aggregate, and current spring. -/
theorem lowerBound_of_stages (forest : Forest n) (aggregate message : Fin n → Envelope)
    (anchoredCost rootValue : Fin n → ℚ)
    (aggregated : ∀ v, (forest.row v).anchor = none → ∀ x : ℝ,
      (aggregate v).eval x = forest.incoming message v x)
    (conditioned : ∀ v a, (forest.row v).anchor = some a →
      anchoredCost v = forest.incoming message v a)
    (outgoing : ∀ v spring, (forest.row v).parent = some spring → ∀ x : ℝ,
      (message v).eval x =
        (outgoingFor (forest.row v).anchor (aggregate v) (anchoredCost v) spring).eval x)
    (roots : ∀ v, (forest.row v).parent = none →
      rootValue v = rootFor (forest.row v).anchor (aggregate v) (anchoredCost v)) :
    forest.toInstance.LowerBound Context.root (forest.rootTotal rootValue : ℝ) := by
  apply forest.lowerBound_of_local message rootValue
  · intro u feasible v parent
    rw [roots v parent]
    cases anchor : (forest.row v).anchor with
    | none =>
      exact ((aggregate v).minimum_le_eval (u v)).trans_eq (aggregated v anchor _)
    | some a =>
      have fixed := feasible v a anchor
      simp only [rootFor, conditioned v a anchor, coe_incoming, fixed, le_refl]
  · intro u feasible v spring parent
    rw [outgoing v spring parent]
    cases anchor : (forest.row v).anchor with
    | none =>
      simpa only [outgoingFor, ← aggregated v anchor (u v)] using
        (aggregate v).advance_le spring.stiffness spring.stiffness_pos spring.charge
          (u spring.vertex) (u v)
    | some a =>
      have fixed := feasible v a anchor
      simp only [outgoingFor, anchoredMessage_eval, conditioned v a anchor, coe_incoming,
        fixed, le_refl]

end Forest

end Max.CollectiveFracture.Postorder
