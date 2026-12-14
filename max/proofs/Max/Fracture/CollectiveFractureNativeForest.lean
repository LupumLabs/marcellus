import Max.Fracture.CollectiveFractureNativeArithmetic
import Max.Fracture.CollectiveFractureNativeOperations
import Max.Fracture.CollectiveFracturePostorder

/-! Physical input binding and root accumulation in the extracted postorder loop. -/

namespace Max.CollectiveFracture.NativeForest

open Aeneas.Std Result ControlFlow
open MaxCollectiveFractureSource
open MaxCollectiveFractureSource.collective_fracture
open ReplayLogic NativeTrace NativeArithmetic

set_option autoImplicit false

/-- The native table records the cumulative value after every root row. -/
def prefixAt (trace : Trace) : Nat → Rational
  | 0 => Rational.ZERO
  | i + 1 => match (nodeAt trace i).output with
    | .Root next => next
    | .ToParent _ => prefixAt trace i

structure SpringValid (n i : Nat) (spr : ParentSpring) : Prop where
  later : i < spr.vertex.val
  inside : spr.vertex.val < n
  stiffness_num : 0 < spr.stiffness.numerator.val
  stiffness_den : 0 < spr.stiffness.denominator.val
  charge_num : 0 < spr.charge.numerator.val
  charge_den : 0 < spr.charge.denominator.val

structure VertexValid (n i : Nat) (vertex : Vertex) : Prop where
  anchor : ∀ a, vertex.anchor = some a → 0 < a.denominator.val
  parent : ∀ spring, vertex.parent = some spring → SpringValid n i spring

/-- The child and minimum checks feed the outgoing row or the checked root prefix. -/
def OutputChecks (trace : Trace) (vertex : Vertex) (node : NodeTrace)
    (aggregate : collective_fracture.Envelope) (fuel : Usize) (total next : Rational) : Prop :=
  match vertex.parent with
  | none => ∃ value, node.output = .Root value ∧ 0 < value.denominator.val ∧
      arithmetic.rat_sum_matches total node.minimum value = ok (some true) ∧ next = value
  | some spring => ∃ stage remaining, node.output = .ToParent stage ∧
      check_advance trace stage aggregate vertex spring node.minimum fuel = ok (.Ok remaining) ∧
      next = total

structure RowChecks (vertices : Slice Vertex) (trace : Trace) (i : Usize)
    (total next : Rational) : Prop where
  valid : VertexValid vertices.length i.val (vertexAt vertices i.val)
  replay : ∃ (aggregate : collective_fracture.Envelope) (fuel remaining : Usize),
    check_children vertices trace i (nodeAt trace i.val).joins fuel = ok (.Ok (aggregate, remaining)) ∧
    check_minimum trace aggregate (vertexAt vertices i.val).anchor (nodeAt trace i.val).minimum =
      ok (.Ok ()) ∧
    OutputChecks trace (vertexAt vertices i.val) (nodeAt trace i.val) aggregate remaining total next

private def runOutput (trace : Trace) (v : Vertex) (node : NodeTrace)
    (agg : collective_fracture.Envelope) (fuel : Usize) (total : Rational) :
    Result (core.result.Result (Rational × Usize) Fault) := do
  match v.parent with
  | none =>
    match node.output with
    | .Root next =>
      if next.denominator = 0#u64 then ok (.Err .Algebra) else do
        let test ← arithmetic.rat_sum_matches total node.minimum next
        let checked ← require test .Algebra
        match checked with
        | .Ok _ => ok (.Ok (next, fuel))
        | .Err e => ok (.Err e)
    | .ToParent _ => ok (.Err .Shape)
  | some spr =>
    match node.output with
    | .Root _ => ok (.Err .Shape)
    | .ToParent stage => do
      let checked ← check_advance trace stage agg v spr node.minimum fuel
      match checked with
      | .Ok remaining => ok (.Ok (total, remaining))
      | .Err e => ok (.Err e)

private def runRecord (vertices : Slice Vertex) (trace : Trace) (i : Usize)
    (total : Rational) (fuel : Usize) (vertex : Vertex) :
    Result (core.result.Result (Rational × Usize) Fault) := do
  let node ← trace.nodes.index_usize i
  let joined ← check_children vertices trace i node.joins fuel
  match joined with
  | .Ok result =>
    let (agg, remaining) := result
    let minimum ← check_minimum trace agg vertex.anchor node.minimum
    match minimum with
    | .Ok _ => runOutput trace vertex node agg remaining total
    | .Err e => ok (.Err e)
  | .Err e => ok (.Err e)

theorem den_positive {d : U64} (h : d ≠ 0#u64) : 0 < d.val := by
  exact Nat.pos_of_ne_zero (fun eq => h ((UScalar.eq_equiv _ _).mpr eq))

private theorem spring_valid {vertices : Slice Vertex} {i : Usize} {s : ParentSpring}
    (later : ¬ s.vertex ≤ i) (inside : ¬ s.vertex ≥ vertices.len)
    (kn : ¬ s.stiffness.numerator ≤ 0#i64) (kd : s.stiffness.denominator ≠ 0#u64)
    (cn : ¬ s.charge.numerator ≤ 0#i64) (cd : s.charge.denominator ≠ 0#u64) :
    SpringValid vertices.length i.val s := by
  have wordZero : (0#i64).val = 0 := rfl
  simp only [IScalar.le_equiv, UScalar.le_equiv, ge_iff_le, Slice.len_val, wordZero] at later inside kn cn
  exact ⟨by omega, by omega, by omega, den_positive kd, by omega, den_positive cd⟩

private theorem check_vertex_record {vertices : Slice Vertex} {trace : Trace} {i fuel remaining : Usize}
    {total next : Rational} (run : check_vertex vertices trace i total fuel = ok (.Ok (next, remaining))) :
    ∃ vertex, vertices.index_usize i = ok vertex ∧ VertexValid vertices.length i.val vertex ∧
      runRecord vertices trace i total fuel vertex = ok (.Ok (next, remaining)) := by
  unfold check_vertex at run
  obtain ⟨vertex, hv, run⟩ := bind_accept run
  refine ⟨vertex, hv, ?_⟩
  rcases vertex with ⟨anchor, parent⟩
  cases anchor <;> cases parent
  all_goals
    simp only at run
    repeat' (split at run <;> (try cases run))
    constructor
    · constructor
      · intro a eq
        cases eq <;> exact den_positive (by assumption)
      · intro spr eq
        cases eq <;> exact spring_valid (by assumption) (by assumption) (by assumption)
          (by assumption) (by assumption) (by assumption)
    · exact run

private theorem output_sound {trace : Trace} {v : Vertex} {node : NodeTrace}
    {agg : collective_fracture.Envelope} {fuel remaining : Usize} {total next : Rational}
    (run : runOutput trace v node agg fuel total = ok (.Ok (next, remaining))) :
    OutputChecks trace v node agg fuel total next := by
  cases parent : v.parent with
  | none =>
    cases out : node.output with
    | ToParent _ => simp [runOutput, parent, out] at run
    | Root value =>
      simp only [runOutput, parent, out] at run
      split at run
      next => cases run
      next den =>
        obtain ⟨test, rh, run⟩ := bind_accept run
        obtain ⟨outcome, valid, run⟩ := bind_accept run
        cases outcome with
        | Err _ => cases run
        | Ok acceptedUnit =>
          cases acceptedUnit
          cases run
          simp only [OutputChecks, parent]
          have chosen : test = some true := require_sound (test := test) (fault := Fault.Algebra) valid
          rw [chosen] at rh
          exact ⟨next, out, den_positive den, rh, rfl⟩
  | some spring =>
    cases out : node.output with
    | Root _ => simp [runOutput, parent, out] at run
    | ToParent stage =>
      simp only [runOutput, parent, out] at run
      obtain ⟨outcome, checked, run⟩ := bind_accept run
      cases outcome with
      | Err _ => cases run
      | Ok rem =>
        cases run
        simp only [OutputChecks, parent]
        exact ⟨stage, remaining, out, checked, trivial⟩

theorem check_vertex_sound {vertices : Slice Vertex} {trace : Trace} {i fuel remaining : Usize}
    {total next : Rational} (run : check_vertex vertices trace i total fuel = ok (.Ok (next, remaining))) :
    RowChecks vertices trace i total next := by
  obtain ⟨v, rv, valid, passed⟩ := check_vertex_record run
  have vertex : vertexAt vertices i.val = v := by simp [vertexAt, read_value rv]
  refine ⟨vertex.symm ▸ valid, ?_⟩
  unfold runRecord at passed
  obtain ⟨node, rn, passed⟩ := bind_accept passed
  have nEq : nodeAt trace i.val = node := by simp [nodeAt, read_value rn]
  obtain ⟨joining, child, passed⟩ := bind_accept passed
  cases joining with
  | Err _ => cases passed
  | Ok pair =>
    obtain ⟨agg, left⟩ := pair
    obtain ⟨minimum, hm, passed⟩ := bind_accept passed
    cases minimum with
    | Err _ => cases passed
    | Ok acceptedUnit =>
      cases acceptedUnit
      rw [vertex, nEq]
      exact ⟨agg, fuel, left, child, hm, output_sound passed⟩

theorem RowChecks.next_eq {vertices : Slice Vertex} {trace : Trace} {i : Usize} {total next : Rational}
    (checks : RowChecks vertices trace i total next) :
    next = match (nodeAt trace i.val).output with | .Root value => value | .ToParent _ => total := by
  obtain ⟨agg, fuel, remaining, child, minimum, output⟩ := checks.replay
  unfold OutputChecks at output
  split at output
  next =>
    obtain ⟨value, h, _, _, rfl⟩ := output
    rw [h]
  next =>
    obtain ⟨stage, _, h, _, rfl⟩ := output
    rw [h]

structure Accepted (vertices : Slice Vertex) (trace : Trace) (bound : Rational) : Prop where
  node_length : trace.nodes.length = vertices.length
  bound_eq : bound = prefixAt trace vertices.length
  rows : ∀ i : Usize, i.val < vertices.length →
    RowChecks vertices trace i (prefixAt trace i.val) (prefixAt trace (i.val + 1))

private theorem loop_rows {vertices : Slice Vertex} {trace : Trace} {bound : Rational}
    (run : verify_tables_loop vertices trace.nodes trace.joins trace.polynomials trace.kept trace.cells
      Rational.ZERO WORK_BUDGET 0#usize = ok (.Ok bound)) :
    bound = prefixAt trace vertices.length ∧
      ∀ i : Usize, i.val < vertices.length →
        RowChecks vertices trace i (prefixAt trace i.val) (prefixAt trace (i.val + 1)) := by
  let fact (i : Usize) := RowChecks vertices trace i (prefixAt trace i.val) (prefixAt trace (i.val + 1))
  let body := fun (s : Rational × Usize × Usize) =>
    verify_tables_loop.body vertices trace.nodes trace.joins trace.polynomials trace.kept trace.cells
      s.1 s.2.1 s.2.2
  let invariant := fun (s : Rational × Usize × Usize) =>
    s.2.2.val ≤ vertices.length ∧ s.1 = prefixAt trace s.2.2.val ∧
      ∀ j : Usize, j.val < s.2.2.val → fact j
  change okPost (fun b => b = prefixAt trace vertices.length ∧
    ∀ i : Usize, i.val < vertices.length → fact i) (.Ok bound : core.result.Result Rational ReplayError)
  refine loop_accept body invariant _ ?_ (Rational.ZERO, WORK_BUDGET, 0#usize) ?_ (.Ok bound) run
  · rintro ⟨total, fuel, i⟩ ⟨within, prior, prev⟩ flow step
    dsimp only at within prior prev
    unfold body verify_tables_loop.body at step
    dsimp only at step
    split at step
    next past =>
      have h := Result.ok.inj step
      subst flow
      have hi : i.val = vertices.length := le_antisymm within
        (by simpa only [ge_iff_le, UScalar.le_equiv, Slice.len_val] using past)
      simpa only [okPost, ← hi] using And.intro prior prev
    next _ =>
      obtain ⟨row, check, step⟩ := bind_accept step
      cases row with
      | Err err =>
        have h := Result.ok.inj step
        subst flow
        trivial
      | Ok pair =>
        rcases pair with ⟨next, remaining⟩
        obtain ⟨j, added, step⟩ := bind_accept step
        have h := Result.ok.inj step
        subst flow
        have jVal : j.val = i.val + 1 := by simpa using add_value added
        have doneRow := check_vertex_sound (trace := trace) check
        have value : next = prefixAt trace (i.val + 1) := by
          rw [doneRow.next_eq, prior]
          rfl
        refine ⟨?_, ?_, ?_⟩
        · simp_all only [ge_iff_le, UScalar.le_equiv, Slice.len_val]
          omega
        · simpa only [jVal] using value
        · intro k hk
          change k.val < j.val at hk
          by_cases before : k.val < i.val
          · exact prev k before
          · have ki : k = i := UScalar.eq_of_val_eq (by omega)
            subst k
            simpa only [fact, prior, value] using doneRow
  · exact ⟨Nat.zero_le _, rfl, fun j hj => False.elim (Nat.not_lt_zero j.val hj)⟩

theorem verify_sound {vertices : Slice Vertex} {trace : Trace} {bound : Rational}
    (run : verify vertices trace = ok (.Ok bound)) : Accepted vertices trace bound := by
  unfold verify verify_tables at run
  dsimp only at run
  iterate 7 (split at run <;> try cases run)
  have same : trace.nodes.length = vertices.length := by
    simp_all only [bne_iff_ne, ne_eq, not_not, UScalar.eq_equiv, Slice.len_val]
  have facts := loop_rows (trace := trace) run
  exact ⟨same, facts.1, facts.2⟩


/-- Every physical array index fits its captured machine index. -/
def indexWord {α : Type} (arr : Slice α) (i : Fin arr.length) : Usize :=
  Usize.ofNatCore i.val (i.isLt.trans ((Slice.len_val arr).symm ▸ arr.len.bv.isLt))

@[simp] theorem indexWord_val {α : Type} (arr : Slice α) (i : Fin arr.length) :
    (indexWord arr i).val = i.val := Usize.ofNatCore_val_eq _

variable {vertices : Slice Vertex} {trace : Trace} {bound : Rational}

theorem Accepted.vertex_valid (accepted : Accepted vertices trace bound) (i : Fin vertices.length) :
    VertexValid vertices.length i.val (vertexAt vertices i.val) := by
  have checked := accepted.rows (indexWord vertices i) (by simp)
  simpa using checked.valid

def decodeSpring {n i : Nat} (spring : ParentSpring) (valid : SpringValid n i spring) :
    Postorder.ParentSpring n where
  vertex := ⟨spring.vertex.val, valid.inside⟩
  stiffness := rationalValue spring.stiffness
  charge := rationalValue spring.charge
  stiffness_pos := div_pos (by exact_mod_cast valid.stiffness_num) (by exact_mod_cast valid.stiffness_den)
  charge_pos := div_pos (by exact_mod_cast valid.charge_num) (by exact_mod_cast valid.charge_den)

private def decodedParent {n i : Nat} (p : Option ParentSpring)
    (valid : ∀ s, p = some s → SpringValid n i s) : Option (Postorder.ParentSpring n) :=
  match p with
  | none => none
  | some s => some (decodeSpring s (valid s rfl))

private theorem decodedParent_none {n i : Nat} {p : Option ParentSpring}
    (valid : ∀ s, p = some s → SpringValid n i s) (empty : p = none) :
    decodedParent p valid = none := by subst p; rfl

private theorem decodedParent_some {n i : Nat} {p : Option ParentSpring}
    (valid : ∀ s, p = some s → SpringValid n i s) {s : ParentSpring} (h : p = some s) :
    decodedParent p valid = some (decodeSpring s (valid s h)) := by subst p; rfl

private theorem decodedParent_later {n i : Nat} (p : Option ParentSpring)
    (valid : ∀ s, p = some s → SpringValid n i s) {sp : Postorder.ParentSpring n}
    (parent : decodedParent p valid = some sp) : i < sp.vertex.val := by
  cases p with
  | none => cases parent
  | some s => cases parent; exact (valid s rfl).later

def Accepted.forest (accepted : Accepted vertices trace bound) : Postorder.Forest vertices.length where
  row i := {
    anchor := (vertexAt vertices i.val).anchor.map rationalValue
    parent := decodedParent (vertexAt vertices i.val).parent (accepted.vertex_valid i).parent }
  parent_later i _ h := decodedParent_later _ (accepted.vertex_valid i).parent h

/-- Two successful traces on the same physical slice decode the same forest. -/
theorem Accepted.forest_eq {otherTrace : Trace} {otherBound : Rational}
    (accepted : Accepted vertices trace bound) (other : Accepted vertices otherTrace otherBound) :
    accepted.forest = other.forest := rfl

theorem Accepted.forest_anchor (accepted : Accepted vertices trace bound) (i : Fin vertices.length) :
    (accepted.forest.row i).anchor = (vertexAt vertices i.val).anchor.map rationalValue := rfl

theorem Accepted.forest_parent_none (accepted : Accepted vertices trace bound) (i : Fin vertices.length)
    (h : (vertexAt vertices i.val).parent = none) : (accepted.forest.row i).parent = none := by
  exact decodedParent_none _ h

theorem Accepted.forest_parent_some (accepted : Accepted vertices trace bound) (i : Fin vertices.length)
    {spring : ParentSpring} (h : (vertexAt vertices i.val).parent = some spring) :
    (accepted.forest.row i).parent = some (decodeSpring spring ((accepted.vertex_valid i).parent spring h)) := by
  exact decodedParent_some _ h

theorem Accepted.mem_children_iff (accepted : Accepted vertices trace bound) (v i : Fin vertices.length) :
    i ∈ accepted.forest.children v ↔
      ∃ s, (vertexAt vertices i.val).parent = some s ∧ s.vertex.val = v.val := by
  rw [accepted.forest.mem_children]
  cases h : (vertexAt vertices i.val).parent with
  | none => simp [accepted.forest_parent_none i h]
  | some s => simp [accepted.forest_parent_some i h, decodeSpring, Fin.ext_iff]

private def rootCharge (vertices : Slice Vertex) (trace : Trace) (i : Nat) : ℚ :=
  if (vertexAt vertices i).parent.isNone then rationalValue (nodeAt trace i).minimum else 0

private theorem Accepted.prefix_sum (accepted : Accepted vertices trace bound) (k : Nat) (hk : k ≤ vertices.length) :
    0 < (prefixAt trace k).denominator.val ∧ rationalValue (prefixAt trace k) =
      ∑ j ∈ Finset.range k, rootCharge vertices trace j := by
  induction k with
  | zero => simp [prefixAt, Rational.ZERO, rationalValue]
  | succ k ih =>
    have inside : k < vertices.length := hk
    obtain ⟨positive, total⟩ := ih inside.le
    have checks := accepted.rows (indexWord vertices ⟨k, inside⟩) (by simpa using inside)
    obtain ⟨agg, fuel, remaining, _, minimum, output⟩ := checks.replay
    simp only [indexWord_val] at minimum output
    have minPos := (NativeOperations.check_minimum_sound minimum).1
    rw [Finset.sum_range_succ]
    cases parent : (vertexAt vertices k).parent with
    | none =>
      simp only [OutputChecks, parent] at output
      obtain ⟨next, out, nextPos, sum, _⟩ := output
      simp only [prefixAt, out, rootCharge, parent, Option.isNone_none, ↓reduceIte]
      exact ⟨nextPos, (rat_sum_matches_sound positive minPos nextPos sum).trans (by rw [total]; rfl)⟩
    | some spring =>
      simp only [OutputChecks, parent] at output
      obtain ⟨stage, _, out, _, _⟩ := output
      simpa [prefixAt, out, rootCharge, parent] using And.intro positive total

theorem Accepted.bound_denominator (accepted : Accepted vertices trace bound) :
    0 < bound.denominator.val := by
  rw [accepted.bound_eq]
  exact (accepted.prefix_sum vertices.length le_rfl).1

/-- The reported native word decodes to the sum of the minima of precisely the physical roots. -/
theorem Accepted.root_sum (accepted : Accepted vertices trace bound) :
    rationalValue bound = accepted.forest.rootTotal (fun i => rationalValue (nodeAt trace i.val).minimum) := by
  refine (congrArg rationalValue accepted.bound_eq).trans
    ((accepted.prefix_sum vertices.length le_rfl).2.trans ?_)
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  cases h : (vertexAt vertices i.val).parent with
  | none => simp [rootCharge, Postorder.Forest.rootContribution, h, accepted.forest_parent_none i h]
  | some spring => simp [rootCharge, Postorder.Forest.rootContribution, h, accepted.forest_parent_some i h]

end Max.CollectiveFracture.NativeForest
