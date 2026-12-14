import Max.Fracture.CollectiveFractureNativeEnvelope
import Max.Fracture.CollectiveFractureNativeForest
import Max.Fracture.CollectiveFractureNativeJoins

/-! Acceptance of the native postorder replay gives a root fracture lower bound. -/

namespace Max.CollectiveFracture.Native

open Aeneas.Std Result
open MaxCollectiveFractureSource MaxCollectiveFractureSource.collective_fracture
open NativeTrace NativeArithmetic NativeForest NativeEnvelope NativeJoins
open scoped BigOperators

set_option autoImplicit false

private def outgoingEnv (trace : Trace) (v : Nat) : collective_fracture.Envelope :=
  match (nodeAt trace v).output with
  | .Root _ => .Zero
  | .ToParent stage => .Stage stage

private noncomputable def incomingPrefix (vertices : Slice Vertex) (trace : Trace)
    (parent : Usize) (length : Nat) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range length, if parentAt vertices j = some parent then
    envelopeValue trace (outgoingEnv trace j) x else 0

private theorem joined_values {vertices : Slice Vertex} {trace : Trace} {parent : Usize}
    {length : Nat} {aggregate : collective_fracture.Envelope}
    (joins : Joined vertices trace parent length aggregate)
    (ready : ∀ j < length, EnvelopeValid trace (outgoingEnv trace j)) :
    EnvelopeValid trace aggregate ∧
      ∀ x : ℝ, envelopeValue trace aggregate x = incomingPrefix vertices trace parent length x := by
  induction joins with
  | zero => exact ⟨NativeEnvelope.zero_valid trace, by simp [incomingPrefix]⟩
  | @skip j _ _ different ih =>
    obtain ⟨valid, value⟩ := ih (fun k hk => ready k (by omega))
    exact ⟨valid, fun x => by simpa [incomingPrefix, Finset.sum_range_succ, different] using value x⟩
  | @add j _ _ message _ _ _ _ points outgoing checked ih =>
    obtain ⟨leftValid, leftValue⟩ := ih (fun k hk => ready k (by omega))
    have rightValid : EnvelopeValid trace (.Stage message) := by
      simpa [outgoingEnv, outgoing] using ready j (Nat.lt_succ_self j)
    obtain ⟨valid, sumValue⟩ := check_join_value checked leftValid rightValid
    refine ⟨valid, fun x => ?_⟩
    rw [sumValue x, leftValue x]
    simp [incomingPrefix, Finset.sum_range_succ, points, outgoingEnv, outgoing]

private structure RowSound (vertices : Slice Vertex) (trace : Trace) (i : Usize) : Prop where
  ready : EnvelopeValid trace (outgoingEnv trace i.val)
  root : (vertexAt vertices i.val).parent = none →
    ∀ x : ℝ, Prescribed (vertexAt vertices i.val).anchor x →
    (rationalValue (nodeAt trace i.val).minimum : ℝ) ≤ incomingPrefix vertices trace i i.val x
  edge : ∀ spring, (vertexAt vertices i.val).parent = some spring →
    ∀ x y : ℝ, Prescribed (vertexAt vertices i.val).anchor y →
    envelopeValue trace (outgoingEnv trace i.val) x ≤ incomingPrefix vertices trace i i.val y +
      min ((rationalValue spring.stiffness : ℝ) * (x - y)^2/2) (rationalValue spring.charge : ℝ)

private theorem row_sound {vertices : Slice Vertex} {trace : Trace} {bound : Rational}
    (accepted : Accepted vertices trace bound) (v : Fin vertices.length) :
    RowSound vertices trace (indexWord vertices v) := by
  let i := indexWord vertices v
  have inside : i.val < vertices.length := by simp [i]
  have checks := accepted.rows i inside
  obtain ⟨aggregate, fuel, remaining, joinsRun, minimumRun, output⟩ := checks.replay
  have earlier (j : Nat) (hj : j < i.val) :
      EnvelopeValid trace (outgoingEnv trace j) := by
    let child : Fin vertices.length := ⟨j, hj.trans inside⟩
    simpa [child] using (row_sound accepted child).ready
  obtain ⟨valid, aggregateValue⟩ := joined_values (check_children_sound joinsRun) earlier
  change RowSound vertices trace i
  cases parent : (vertexAt vertices i.val).parent with
  | none =>
    simp only [OutputChecks, parent] at output
    obtain ⟨_, root, _, _, _⟩ := output
    refine ⟨by simpa [outgoingEnv, root] using NativeEnvelope.zero_valid trace, ?_, ?_⟩
    · intro _ x pin
      rw [← aggregateValue x]
      exact (check_minimum_value minimumRun valid checks.valid.anchor).2 x pin
    · intro spring conflict
      rw [parent] at conflict
      cases conflict
  | some spring =>
    simp only [OutputChecks, parent] at output
    obtain ⟨stage, _, message, advance, _⟩ := output
    have positive := checks.valid.parent spring parent
    obtain ⟨valid, value⟩ := check_advance_value advance minimumRun valid checks.valid.anchor
      positive.stiffness_num positive.stiffness_den positive.charge_den
    refine ⟨by simpa [outgoingEnv, message] using valid, ?_, ?_⟩
    · intro conflict
      rw [parent] at conflict
      cases conflict
    · intro actual same x y pin
      have eq : spring = actual := Option.some.inj (parent.symm.trans same)
      subst actual
      simpa [outgoingEnv, message, aggregateValue y] using value x y pin
termination_by v.val
decreasing_by simpa [i, child] using hj

private theorem is_child {vertices : Slice Vertex} {trace : Trace} {bound : Rational}
    (accepted : Accepted vertices trace bound) (v j : Fin vertices.length) :
    j ∈ accepted.forest.children v ↔ parentAt vertices j.val = some (indexWord vertices v) := by
  rw [accepted.mem_children_iff]
  cases parent : (vertexAt vertices j.val).parent with
  | none => simp [parentAt, parent]
  | some spring => simp [parentAt, parent, UScalar.eq_equiv]

private theorem incoming_as_prefix {vertices : Slice Vertex} {trace : Trace} {bound : Rational}
    (accepted : Accepted vertices trace bound) (v : Fin vertices.length) (x : ℝ) :
    accepted.forest.incomingValue (fun j => envelopeValue trace (outgoingEnv trace j.val)) v x =
      incomingPrefix vertices trace (indexWord vertices v) v.val x := by
  have picks : accepted.forest.children v = Finset.univ.filter
      (fun j : Fin vertices.length => parentAt vertices j.val = some (indexWord vertices v)) := by
    ext j
    simpa using is_child accepted v j
  unfold Postorder.Forest.incomingValue incomingPrefix
  rw [picks, Finset.sum_filter]
  let term (j : Nat) := if parentAt vertices j = some (indexWord vertices v) then
    envelopeValue trace (outgoingEnv trace j) x else 0
  change (∑ j : Fin vertices.length, term j.val) = ∑ j ∈ Finset.range v.val, term j
  rw [Fin.sum_univ_eq_sum_range term]
  symm
  apply Finset.sum_subset (Finset.range_mono v.isLt.le)
  intro j hj outside
  apply if_neg
  intro link
  let child : Fin vertices.length := ⟨j, Finset.mem_range.mp hj⟩
  have member : child ∈ accepted.forest.children v := (is_child accepted v child).mpr link
  exact outside (Finset.mem_range.mpr (accepted.forest.child_lt member))

private theorem feasible_prescribed {vertices : Slice Vertex} {trace : Trace} {bound : Rational}
    (accepted : Accepted vertices trace bound) {u : Fin vertices.length → ℝ}
    (feasible : accepted.forest.toInstance.Feasible u) (v : Fin vertices.length) :
    Prescribed (vertexAt vertices v.val).anchor (u v) := by
  intro q anchor
  apply feasible v (rationalValue q)
  change (accepted.forest.row v).anchor = some (rationalValue q)
  rw [accepted.forest_anchor, anchor]
  rfl

/-- The rational returned by the captured public checker bounds every admissible crack and
feasible real displacement of the instance decoded from its physical input. -/
theorem verify_lower_bound {vertices : Slice Vertex} {trace : Trace} {bound : Rational}
    (run : verify vertices trace = ok (.Ok bound)) :
    (verify_sound run).forest.toInstance.LowerBound Context.root (rationalValue bound : ℝ) := by
  let accepted := verify_sound run
  change accepted.forest.toInstance.LowerBound Context.root (rationalValue bound : ℝ)
  rw [accepted.root_sum]
  apply accepted.forest.lowerBound_of_functions
    (fun i => envelopeValue trace (outgoingEnv trace i.val))
    (fun i => rationalValue (nodeAt trace i.val).minimum)
  · intro u feasible v root
    have prescribed := feasible_prescribed accepted feasible v
    have row := row_sound accepted v
    rw [incoming_as_prefix]
    cases parent : (vertexAt vertices v.val).parent with
    | none =>
      have physicalRoot : (vertexAt vertices (indexWord vertices v).val).parent = none := by
        simpa using parent
      simpa only [indexWord_val] using row.root physicalRoot (u v) (by simpa using prescribed)
    | some spring =>
      rw [accepted.forest_parent_some v parent] at root
      cases root
  · intro u feasible v spring edge
    have prescribed := feasible_prescribed accepted feasible v
    have row := row_sound accepted v
    rw [incoming_as_prefix]
    cases parent : (vertexAt vertices v.val).parent with
    | none =>
      rw [accepted.forest_parent_none v parent] at edge
      cases edge
    | some raw =>
      rw [accepted.forest_parent_some v parent] at edge
      cases edge
      have physicalEdge : (vertexAt vertices (indexWord vertices v).val).parent = some raw := by
        simpa using parent
      simpa only [indexWord_val, decodeSpring] using row.edge raw physicalEdge _ (u v)
        (by simpa using prescribed)

end Max.CollectiveFracture.Native

/--
info: 'Max.CollectiveFracture.Native.verify_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.Native.verify_lower_bound
