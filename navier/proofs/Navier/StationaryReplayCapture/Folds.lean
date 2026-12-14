import Navier.StationaryReplayCapture.Funs

/-! Exact integer interpretation of the captured stationary folds. -/

namespace Navier.StationaryReplayCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierStationaryReplayCapture
open replay (Edge)

/-- Interpret an input word. The successful-call theorems establish all
relevant bounds before a word contributes to a sum. -/
def valueAt (values : List I128) (index : Nat) : Int :=
  ((values[index]?).map fun word => word.val).getD 0

def forwardTerm (values : List I128) (edge : Edge) : Int :=
  edge.weight.val * valueAt values edge.target.val

def forwardSum (edges : List Edge) (values : List I128) : Int :=
  (edges.map (forwardTerm values)).sum

def weightedAdjointTerm (edges : List Edge) (masses values : List I128) (index : Usize) : Int :=
  match edges[index.val]? with
  | none => 0
  | some edge => valueAt masses edge.source.val * edge.weight.val * valueAt values edge.source.val

def weightedAdjointSum (edges : List Edge) (incoming : List Usize) (masses values : List I128) : Int :=
  (incoming.map (weightedAdjointTerm edges masses values)).sum

def pairingTerm (masses left right : List I128) (index : Nat) : Int :=
  valueAt masses index * valueAt left index * valueAt right index

def pairingSum (masses left right : List I128) : Int :=
  ((List.range masses.length).map (pairingTerm masses left right)).sum

/-- The source row fold covers every supplied edge in its declared order. -/
structure ForwardMeaning (edges : Slice Edge) (source : Usize) (values : Slice I128)
    (out : I128) : Prop where
  source_lt : source.val < values.val.length
  states_le : values.val.length ≤ 128
  edges_le : edges.val.length ≤ 8192
  edges_valid : ∀ edge ∈ edges.val,
    edge.source.val = source.val ∧ edge.target.val < values.val.length
  value : out.val = forwardSum edges.val values.val

/-- The fold binds each supplied incoming index to the original edge table.
The caller establishes canonical enumeration of the incoming row. -/
structure AdjointMeaning (edges : Slice Edge) (incoming : Slice Usize) (target : Usize)
    (masses values : Slice I128) (out : I128) : Prop where
  target_lt : target.val < values.val.length
  masses_len : masses.val.length = values.val.length
  states_le : masses.val.length ≤ 128
  edges_le : edges.val.length ≤ 8192
  incoming_le : incoming.val.length ≤ edges.val.length
  incoming_valid : ∀ index ∈ incoming.val, ∃ edge, edges.val[index.val]? = some edge ∧
    edge.target.val = target.val ∧ edge.source.val < masses.val.length
  value : out.val = weightedAdjointSum edges.val incoming.val masses.val values.val

structure PairingMeaning (masses left right : Slice I128) (out : I128) : Prop where
  states_le : masses.val.length ≤ 128
  left_len : masses.val.length = left.val.length
  right_len : masses.val.length = right.val.length
  value : out.val = pairingSum masses.val left.val right.val

private theorem checked_add_value {x y z : I128} (called : I128.checked_add x y = some z) :
    z.val = x.val + y.val := by
  change core.num.checked_add_IScalar x y = some z at called
  have spec := I128.checked_add_bv_spec x y
  rw [called] at spec
  exact spec.2.2.1

private theorem checked_mul_value {x y z : I128} (called : I128.checked_mul x y = some z) :
    z.val = x.val * y.val := by
  change core.num.checked_mul_IScalar x y = some z at called
  have spec := I128.checked_mul_bv_spec x y
  rw [called] at spec
  exact spec.2.2.1

/-- A valid loop index can be advanced without overflowing usize. -/
theorem next_index {index bound : Usize} (within : index < bound) :
    ∃ next, index + 1#usize = ok next ∧ next.val = index.val + 1 := by
  have less := (UScalar.lt_equiv index bound).1 within
  have cap := bound.hmax
  exact spec_imp_exists (UScalar.add_spec (x := index) (y := 1#usize) (by scalar_tac))

private theorem slice_read {α : Type} (items : Slice α) (index : Usize)
    (within : index.val < items.val.length) :
    ∃ item, Slice.index_usize items index = ok item ∧ items.val[index.val]? = some item := by
  obtain ⟨item, called, found⟩ := spec_imp_exists (Slice.index_usize_spec items index within)
  exact ⟨item, called, by simp only [List.getElem?_eq_getElem within, found]⟩

theorem valueAt_eq {values : List I128} {index : Nat} {value : I128}
    (read : values[index]? = some value) :
    valueAt values index = value.val := by
  simp [valueAt, read]

private theorem add_product_spec (sum left right : I128) :
    replay.add_product sum left right ⦃ next => ∀ out, next = some out →
      out.val = sum.val + left.val * right.val ⦄ := by
  cases multiply : I128.checked_mul left right with
  | none => simp [replay.add_product, lift, multiply]
  | some product =>
    cases add : I128.checked_add sum product with
    | none => simp [replay.add_product, lift, multiply, add]
    | some out =>
      simp [replay.add_product, lift, multiply, add, checked_add_value add,
        checked_mul_value multiply]

private theorem add_weighted_spec (sum mass left right : I128) :
    replay.add_weighted sum mass left right ⦃ next => ∀ out, next = some out →
      out.val = sum.val + mass.val * left.val * right.val ⦄ := by
  cases multiply : I128.checked_mul mass left with
  | none => simp [replay.add_weighted, lift, multiply]
  | some weighted =>
    simpa only [replay.add_weighted, lift, multiply, bind_tc_ok, checked_mul_value multiply] using
      add_product_spec sum weighted right

private def PrefixValid {α : Type} (items : List α) (term : α → Int) (valid : α → Prop)
    (count : Nat) (out : Option I128) : Prop :=
  match out with
  | none => True
  | some sum =>
      (∀ item ∈ items.take count, valid item) ∧ sum.val = ((items.take count).map term).sum

private theorem prefix_push {α : Type} {items : List α} {term : α → Int} {valid : α → Prop}
    {index : Nat} {item : α} {sum out : I128}
    (within : index < items.length) (read : items[index]? = some item)
    (before : PrefixValid items term valid index (some sum)) (good : valid item)
    (added : out.val = sum.val + term item) :
    PrefixValid items term valid (index + 1) (some out) := by
  have last : items[index] = item := by simpa only [List.getElem?_eq_getElem within,
    Option.some.injEq] using read
  have take : items.take (index + 1) = items.take index ++ [item] := by
    rw [← List.take_concat_get' items index within, last]
  obtain ⟨earlier, total⟩ := before
  change (∀ item ∈ items.take (index + 1), valid item) ∧
    out.val = ((items.take (index + 1)).map term).sum
  rw [take]
  refine ⟨?_, ?_⟩
  · intro x member
    rcases List.mem_append.1 member with left | right
    · exact earlier x left
    · rwa [List.mem_singleton.1 right]
  · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, add_zero, added, total]

private theorem forward_step_spec (sum : I128) (edge : Edge) (source : Usize) (values : Slice I128) :
    replay.forward_step sum edge source values ⦃ next => ∀ out, next = some out →
      (edge.source.val = source.val ∧ edge.target.val < values.val.length) ∧
      out.val = sum.val + forwardTerm values.val edge ⦄ := by
  by_cases bad_source : edge.source ≠ source
  · simp [replay.forward_step, bad_source]
  have same : edge.source = source := not_ne_iff.mp bad_source
  by_cases bad_target : Slice.len values ≤ edge.target
  · simp [replay.forward_step, same, bad_target]
  have inside : edge.target.val < values.val.length :=
    (UScalar.lt_equiv _ _).1 (lt_of_not_ge bad_target)
  obtain ⟨value, read, found⟩ := slice_read values edge.target inside
  obtain ⟨next, added, meaning⟩ := spec_imp_exists (add_product_spec sum edge.weight value)
  simp [replay.forward_step, same, bad_target, read, added]
  intro out returned
  refine ⟨inside, ?_⟩
  exact (meaning out returned).trans (by simp [forwardTerm, valueAt_eq found])

private theorem forward_loop_spec (edges : Slice Edge) (source : Usize) (values : Slice I128) :
    replay.fold_forward_loop edges source values (some 0#i128) 0#usize ⦃ out =>
      PrefixValid edges.val (forwardTerm values.val)
        (fun edge => edge.source.val = source.val ∧ edge.target.val < values.val.length)
        edges.val.length out ⦄ := by
  let valid (edge : Edge) := edge.source.val = source.val ∧ edge.target.val < values.val.length
  unfold replay.fold_forward_loop
  apply loop.spec_decr_nat
    (measure := fun state : Option I128 × Usize => edges.val.length - state.2.val)
    (inv := fun state : Option I128 × Usize => state.2.val ≤ edges.val.length ∧
      PrefixValid edges.val (forwardTerm values.val) valid state.2.val state.1)
  · rintro ⟨sum, index⟩ ⟨bounded, before⟩
    dsimp only at bounded before
    by_cases running : index < Slice.len edges
    · have inside : index.val < edges.val.length := (UScalar.lt_equiv _ _).1 running
      obtain ⟨next, advanced, nextVal⟩ := next_index running
      have next_le : next.val ≤ edges.val.length := by omega
      have decreased : edges.val.length - next.val < edges.val.length - index.val := by omega
      cases sum with
      | none =>
        simpa only [replay.fold_forward_loop.body, if_pos running, bind_tc_ok, advanced, spec_ok]
          using (show (next.val ≤ edges.val.length ∧
            PrefixValid edges.val (forwardTerm values.val) valid next.val none) ∧
            edges.val.length - next.val < edges.val.length - index.val from
            ⟨⟨next_le, trivial⟩, decreased⟩)
      | some sum =>
        obtain ⟨edge, read, found⟩ := slice_read edges index inside
        obtain ⟨out, stepped, result⟩ := spec_imp_exists (forward_step_spec sum edge source values)
        simp only [replay.fold_forward_loop.body, if_pos running, read, bind_tc_ok, stepped,
          advanced, spec_ok]
        refine ⟨⟨next_le, ?_⟩, decreased⟩
        rw [nextVal]
        cases out with
        | none => trivial
        | some out =>
          exact prefix_push inside found before (result out rfl).1 (result out rfl).2
    · have finished : index.val = edges.val.length :=
        le_antisymm bounded (le_of_not_gt ((UScalar.lt_equiv _ _).not.1 running))
      simpa only [replay.fold_forward_loop.body, if_neg running, spec_ok, finished] using before
  · simp [PrefixValid]

theorem fold_forward_accepted {edges : Slice Edge} {source : Usize} {values : Slice I128}
    {out : I128} (called : replay.fold_forward edges source values = ok (some out)) :
    ForwardMeaning edges source values out := by
  by_cases bad_edges : Slice.len edges > replay.MAX_EDGES
  · simp [replay.fold_forward, bad_edges] at called
  by_cases bad_values : Slice.len values > replay.MAX_STATES
  · simp only [replay.fold_forward, if_neg bad_edges, if_pos bad_values] at called
    simp at called
  by_cases bad_source : Slice.len values ≤ source
  · simp only [replay.fold_forward, if_neg bad_edges, if_neg bad_values, if_pos bad_source] at called
    simp at called
  have loop_call := called
  simp only [replay.fold_forward, if_neg bad_edges, if_neg bad_values, if_neg bad_source] at loop_call
  have spec := forward_loop_spec edges source values
  rw [loop_call, spec_ok] at spec
  change (∀ edge ∈ edges.val.take edges.val.length,
    edge.source.val = source.val ∧ edge.target.val < values.val.length) ∧
    out.val = forwardSum (edges.val.take edges.val.length) values.val at spec
  rw [List.take_length] at spec
  exact ⟨(UScalar.lt_equiv _ _).1 (lt_of_not_ge bad_source),
    by simpa [replay.MAX_STATES] using (UScalar.le_equiv _ _).1 (le_of_not_gt bad_values),
    by simpa [replay.MAX_EDGES] using (UScalar.le_equiv _ _).1 (le_of_not_gt bad_edges),
    spec.1, spec.2⟩

private def IncomingValid (edges : List Edge) (target : Usize) (length : Nat)
    (index : Usize) : Prop :=
  ∃ edge, edges[index.val]? = some edge ∧ edge.target.val = target.val ∧ edge.source.val < length

private theorem incoming_step_spec (sum : I128) (edges : Slice Edge) (index target : Usize)
    (masses values : Slice I128) (lengths : masses.val.length = values.val.length) :
    replay.incoming_step sum edges index target masses values ⦃ next => ∀ out, next = some out →
      IncomingValid edges.val target masses.val.length index ∧
      out.val = sum.val + weightedAdjointTerm edges.val masses.val values.val index ⦄ := by
  by_cases outside : Slice.len edges ≤ index
  · simp [replay.incoming_step, outside]
  have within : index.val < edges.val.length := (UScalar.lt_equiv _ _).1 (lt_of_not_ge outside)
  obtain ⟨edge, read_edge, found_edge⟩ := slice_read edges index within
  simp only [replay.incoming_step, if_neg outside, read_edge, bind_tc_ok]
  by_cases wrong_target : (edge.target != target) = true
  · simp [wrong_target]
  have target_eq : edge.target.val = target.val := by simpa using wrong_target
  rw [if_neg wrong_target]
  by_cases bad_source : Slice.len masses ≤ edge.source
  · simp only [if_pos bad_source, spec_ok]
    simp
  have inside : edge.source.val < masses.val.length :=
    (UScalar.lt_equiv _ _).1 (lt_of_not_ge bad_source)
  obtain ⟨m, read_mass, found_mass⟩ := slice_read masses edge.source inside
  obtain ⟨x, read_value, found_value⟩ := slice_read values edge.source (lengths ▸ inside)
  obtain ⟨next, added, meaning⟩ := spec_imp_exists (add_weighted_spec sum m edge.weight x)
  simp only [if_neg bad_source, read_mass, read_value, bind_tc_ok, added, spec_ok]
  intro out returned
  refine ⟨⟨edge, found_edge, target_eq, inside⟩, ?_⟩
  exact (meaning out returned).trans (by
    simp [weightedAdjointTerm, found_edge, valueAt_eq found_mass, valueAt_eq found_value, mul_assoc])

private theorem adjoint_loop_spec (edges : Slice Edge) (incoming : Slice Usize) (target : Usize)
    (masses values : Slice I128) (lengths : masses.val.length = values.val.length) :
    replay.fold_weighted_adjoint_loop edges incoming target masses values (some 0#i128)
      0#usize ⦃ out =>
        PrefixValid incoming.val (weightedAdjointTerm edges.val masses.val values.val)
          (IncomingValid edges.val target masses.val.length) incoming.val.length out ⦄ := by
  let valid := IncomingValid edges.val target masses.val.length
  let term := weightedAdjointTerm edges.val masses.val values.val
  unfold replay.fold_weighted_adjoint_loop
  apply loop.spec_decr_nat
    (measure := fun state : Option I128 × Usize => incoming.val.length - state.2.val)
    (inv := fun state : Option I128 × Usize => state.2.val ≤ incoming.val.length ∧
      PrefixValid incoming.val term valid state.2.val state.1)
  · rintro ⟨sum, index⟩ ⟨bounded, before⟩
    dsimp only at bounded before
    by_cases running : index < Slice.len incoming
    · have inside : index.val < incoming.val.length := (UScalar.lt_equiv _ _).1 running
      obtain ⟨next, advanced, nextVal⟩ := next_index running
      have next_le : next.val ≤ incoming.val.length := by omega
      have decreased : incoming.val.length - next.val < incoming.val.length - index.val := by omega
      cases sum with
      | none =>
        simpa only [replay.fold_weighted_adjoint_loop.body, if_pos running, bind_tc_ok,
          advanced, spec_ok] using
          (show (next.val ≤ incoming.val.length ∧ PrefixValid incoming.val term valid next.val none)
            ∧ incoming.val.length - next.val < incoming.val.length - index.val from
            ⟨⟨next_le, trivial⟩, decreased⟩)
      | some sum =>
        obtain ⟨edgeIndex, read, found⟩ := slice_read incoming index inside
        obtain ⟨out, stepped, result⟩ :=
          spec_imp_exists (incoming_step_spec sum edges edgeIndex target masses values lengths)
        simp only [replay.fold_weighted_adjoint_loop.body, if_pos running, read, bind_tc_ok,
          stepped, advanced, spec_ok]
        refine ⟨⟨next_le, ?_⟩, decreased⟩
        rw [nextVal]
        cases out with
        | none => trivial
        | some out =>
          exact prefix_push inside found before (result out rfl).1 (result out rfl).2
    · have finished : index.val = incoming.val.length :=
        le_antisymm bounded (le_of_not_gt ((UScalar.lt_equiv _ _).not.1 running))
      simpa only [replay.fold_weighted_adjoint_loop.body, if_neg running, spec_ok, finished]
        using before
  · simp [PrefixValid]

theorem fold_weighted_adjoint_accepted {edges : Slice Edge} {incoming : Slice Usize} {target : Usize}
    {masses values : Slice I128} {out : I128}
    (called : replay.fold_weighted_adjoint edges incoming target masses values = ok (some out)) :
    AdjointMeaning edges incoming target masses values out := by
  by_cases bad_edges : Slice.len edges > replay.MAX_EDGES
  · simp [replay.fold_weighted_adjoint, bad_edges] at called
  by_cases bad_incoming : Slice.len incoming > Slice.len edges
  · simp [replay.fold_weighted_adjoint, bad_edges, bad_incoming] at called
  by_cases bad_masses : Slice.len masses > replay.MAX_STATES
  · simp [replay.fold_weighted_adjoint, bad_edges, bad_incoming, bad_masses] at called
  simp only [replay.fold_weighted_adjoint, if_neg bad_edges, if_neg bad_incoming,
    if_neg bad_masses] at called
  by_cases mismatch : (Slice.len masses != Slice.len values) = true
  · simp [mismatch] at called
  by_cases bad_target : Slice.len values ≤ target
  · simp only [if_neg mismatch, if_pos bad_target] at called
    simp at called
  simp only [if_neg mismatch, if_neg bad_target] at called
  have lengths : masses.val.length = values.val.length := by simpa using mismatch
  have spec := adjoint_loop_spec edges incoming target masses values lengths
  rw [called, spec_ok] at spec
  change (∀ index ∈ incoming.val.take incoming.val.length,
    IncomingValid edges.val target masses.val.length index) ∧
    out.val = weightedAdjointSum edges.val (incoming.val.take incoming.val.length)
      masses.val values.val at spec
  rw [List.take_length] at spec
  exact ⟨(UScalar.lt_equiv _ _).1 (lt_of_not_ge bad_target), lengths,
    by simpa [replay.MAX_STATES] using (UScalar.le_equiv _ _).1 (le_of_not_gt bad_masses),
    by simpa [replay.MAX_EDGES] using (UScalar.le_equiv _ _).1 (le_of_not_gt bad_edges),
    (UScalar.le_equiv _ _).1 (le_of_not_gt bad_incoming), spec.1, spec.2⟩

private def PairingPrefix (masses left right : List I128) (count : Nat) (out : Option I128) : Prop :=
  match out with
  | none => True
  | some sum => sum.val = ((List.range count).map (pairingTerm masses left right)).sum

private theorem pairing_loop_spec (masses left right : Slice I128)
    (left_len : masses.val.length = left.val.length) (right_len : masses.val.length = right.val.length) :
    replay.fold_pairing_loop masses left right (some 0#i128) 0#usize ⦃ out =>
      PairingPrefix masses.val left.val right.val masses.val.length out ⦄ := by
  unfold replay.fold_pairing_loop
  apply loop.spec_decr_nat
    (measure := fun state : Option I128 × Usize => masses.val.length - state.2.val)
    (inv := fun state : Option I128 × Usize => state.2.val ≤ masses.val.length ∧
      PairingPrefix masses.val left.val right.val state.2.val state.1)
  · rintro ⟨sum, index⟩ ⟨bounded, before⟩
    dsimp only at bounded before
    by_cases running : index < Slice.len masses
    · have inside : index.val < masses.val.length := (UScalar.lt_equiv _ _).1 running
      obtain ⟨next, advanced, nextVal⟩ := next_index running
      have next_le : next.val ≤ masses.val.length := by omega
      have decreased : masses.val.length - next.val < masses.val.length - index.val := by omega
      cases sum with
      | none =>
        simpa only [replay.fold_pairing_loop.body, if_pos running, bind_tc_ok, advanced, spec_ok]
          using (show (next.val ≤ masses.val.length ∧
            PairingPrefix masses.val left.val right.val next.val none) ∧
            masses.val.length - next.val < masses.val.length - index.val from
            ⟨⟨next_le, trivial⟩, decreased⟩)
      | some sum =>
        obtain ⟨m, readM, foundM⟩ := slice_read masses index inside
        obtain ⟨l, readL, foundL⟩ := slice_read left index (left_len ▸ inside)
        obtain ⟨r, readR, foundR⟩ := slice_read right index (right_len ▸ inside)
        obtain ⟨out, stepped, result⟩ := spec_imp_exists (add_weighted_spec sum m l r)
        simp only [replay.fold_pairing_loop.body, if_pos running, readM, bind_tc_ok, readL, readR,
          stepped, advanced, spec_ok]
        refine ⟨⟨next_le, ?_⟩, decreased⟩
        cases out with
        | none => trivial
        | some out =>
          change sum.val = ((List.range index.val).map (pairingTerm masses.val left.val right.val)).sum
            at before
          change out.val = ((List.range next.val).map (pairingTerm masses.val left.val right.val)).sum
          rw [nextVal, List.range_succ, List.map_append, List.sum_append, ← before, result out rfl]
          simp [pairingTerm, valueAt_eq foundM, valueAt_eq foundL, valueAt_eq foundR, mul_assoc]
    · have finished : index.val = masses.val.length :=
        le_antisymm bounded (le_of_not_gt ((UScalar.lt_equiv _ _).not.1 running))
      simpa only [replay.fold_pairing_loop.body, if_neg running, spec_ok, finished] using before
  · simp [PairingPrefix]

theorem fold_pairing_accepted {masses left right : Slice I128} {out : I128}
    (called : replay.fold_pairing masses left right = ok (some out)) :
    PairingMeaning masses left right out := by
  by_cases bad_masses : Slice.len masses > replay.MAX_STATES
  · simp [replay.fold_pairing, bad_masses] at called
  simp only [replay.fold_pairing, if_neg bad_masses] at called
  by_cases left_mismatch : (Slice.len masses != Slice.len left) = true
  · simp [left_mismatch] at called
  by_cases right_mismatch : (Slice.len masses != Slice.len right) = true
  · simp only [if_neg left_mismatch, if_pos right_mismatch] at called
    simp at called
  simp only [if_neg left_mismatch, if_neg right_mismatch] at called
  have left_len : masses.val.length = left.val.length := by simpa using left_mismatch
  have right_len : masses.val.length = right.val.length := by simpa using right_mismatch
  have spec := pairing_loop_spec masses left right left_len right_len
  rw [called, spec_ok] at spec
  exact ⟨by simpa [replay.MAX_STATES] using (UScalar.le_equiv _ _).1 (le_of_not_gt bad_masses),
    left_len, right_len, spec⟩

end Navier.StationaryReplayCapture
