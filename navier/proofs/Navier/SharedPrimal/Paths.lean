import Navier.SharedPrimal.Forest
import Navier.SharedPrimal.Words

/-! Models of the checked subtree and path-bound passes over a parent-first active traversal.
The order and parent relation come from the native graph traversal. -/

open Aeneas Aeneas.Std Result
open NavierSharedPrimalSource.local_velocity.primal_words

namespace Navier.SharedPrimal.GroundedForest

open LocalVelocity
open scoped BigOperators

variable {V E : Type*} {G : GroundedGraph V E} (T : GroundedForest G)

/-- A vertex never precedes its own active parent in this list. -/
def ParentFirst (order : List V) : Prop :=
  order.Pairwise fun earlier later => T.parent earlier ≠ some later

theorem parentFirst_cons (v : V) (rest : List V) :
    T.ParentFirst (v :: rest) ↔ (∀ p ∈ rest, T.parent v ≠ some p) ∧ T.ParentFirst rest :=
  List.pairwise_cons

private theorem parent_isNone_eq_head (v : V) :
    (T.parent v).isNone = (G.head (T.edge v)).isNone := by
  have h := T.connects v
  cases hd : T.forward v <;> simp only [hd, Bool.false_eq_true, if_false, if_true] at h
  · simp [h.1, h.2]
  · rw [h.2]

variable [DecidableEq V]

/-- The reverse pass starts with one at every active cell and adds each child to its parent. -/
def foldSubtreeCounts : List V → Result (Option (V → U64))
  | [] => ok (some (fun _ => 1#u64))
  | v :: rest => do
    let result ← foldSubtreeCounts rest
    match result, T.parent v with
    | some words, none => ok (some words)
    | some words, some p =>
      match U64.checked_add (words p) (words v) with
      | some count => ok (some (Function.update words p count))
      | none => ok none
    | none, _ => ok none

variable [DecidableEq E] [Fintype V]

private def partialCount (order : List V) (p : V) : ℕ :=
  1 + ∑ w ∈ order.toFinset.filter (fun w => T.parent w = some p), T.subtreeSize (T.edge w)

private theorem partialCount_step (v : V) (rest : List V) (p : V) (fresh : v ∉ rest) :
    T.partialCount (v :: rest) p = T.partialCount rest p +
      if T.parent v = some p then T.subtreeSize (T.edge v) else 0 := by
  have hf : v ∉ rest.toFinset.filter (fun w => T.parent w = some p) := by simp [fresh]
  by_cases hp : T.parent v = some p
  · simp [partialCount, List.toFinset_cons, Finset.filter_insert, hp, Finset.sum_insert hf,
      Nat.add_left_comm, Nat.add_comm]
  · simp [partialCount, List.toFinset_cons, Finset.filter_insert, hp]

private theorem partialCount_eq_subtreeSize [Fintype E] (order : List V) (p : V)
    (children : ∀ w, T.parent w = some p → w ∈ order) :
    T.partialCount order p = T.subtreeSize (T.edge p) := by
  rw [partialCount, T.subtreeSize_eq_one_add_children]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext w
  simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_univ, true_and]
  exact ⟨And.right, fun h => ⟨children w h, h⟩⟩

private theorem fold_subtree_counts_from [Fintype E] (order : List V)
    (nodup : order.Nodup) (parents : T.ParentFirst order)
    (closed : ∀ p ∈ order, ∀ w, T.parent w = some p → w ∈ order) :
    ∃ result, T.foldSubtreeCounts order = ok result ∧
      match result with
      | none => ∃ p, U64.max < T.partialCount order p
      | some words => ∀ p, (words p).val = T.partialCount order p := by
  induction order with
  | nil => exact ⟨some (fun _ => 1#u64), rfl, fun p => by simp [partialCount]⟩
  | cons v rest ih =>
    obtain ⟨fresh, restNodup⟩ := List.nodup_cons.mp nodup
    obtain ⟨before, restParents⟩ := (T.parentFirst_cons v rest).mp parents
    have restClosed (p : V) (hp : p ∈ rest) (w : V) (parent : T.parent w = some p) : w ∈ rest := by
      rcases List.mem_cons.mp (closed p (List.mem_cons_of_mem v hp) w parent) with rfl | h
      · exact (before p hp parent).elim
      · exact h
    have children (w : V) (parent : T.parent w = some v) : w ∈ rest := by
      rcases List.mem_cons.mp (closed v (List.mem_cons_self ..) w parent) with rfl | h
      · exact (T.parent_ne_self _ parent).elim
      · exact h
    obtain ⟨result, ran, meaning⟩ := ih restNodup restParents restClosed
    rw [foldSubtreeCounts, ran, bind_tc_ok]
    cases result with
    | none =>
      obtain ⟨p, tooLarge⟩ := meaning
      refine ⟨none, rfl, p, ?_⟩
      rw [T.partialCount_step v rest p fresh]
      exact tooLarge.trans_le (Nat.le_add_right _ _)
    | some words =>
      cases hp : T.parent v with
      | none =>
        refine ⟨some words, rfl, fun p => ?_⟩
        rw [meaning, T.partialCount_step v rest p fresh]
        simp [hp]
      | some p =>
        have vCount : (words v).val = T.subtreeSize (T.edge v) :=
          (meaning v).trans (T.partialCount_eq_subtreeSize rest v children)
        have checked := U64.checked_add_bv_spec (words p) (words v)
        cases ha : U64.checked_add (words p) (words v) with
        | none =>
          refine ⟨none, by simp [ha], p, ?_⟩
          rw [ha] at checked
          simpa only [meaning p, vCount, T.partialCount_step v rest p fresh, hp, if_true] using checked
        | some count =>
          refine ⟨some (Function.update words p count), by simp [ha], fun x => ?_⟩
          rw [ha] at checked
          simp only [T.partialCount_step v rest x fresh, hp, Option.some.injEq]
          by_cases eq : x = p
          · subst x
            simpa [meaning p, vCount] using checked.2.1
          · rw [Function.update_of_ne eq, if_neg (Ne.symm eq), Nat.add_zero, meaning]

/-- Successful reverse aggregation computes the actual active-subtree cardinalities. -/
theorem fold_subtree_counts_execution [Fintype E] (order : List V)
    (nodup : order.Nodup) (parents : T.ParentFirst order) (complete : ∀ v, v ∈ order) :
    ∃ result, T.foldSubtreeCounts order = ok result ∧
      match result with
      | none => ∃ v, U64.max < T.subtreeSize (T.edge v)
      | some words => ∀ v, (words v).val = T.subtreeSize (T.edge v) := by
  obtain ⟨result, ran, meaning⟩ := T.fold_subtree_counts_from order nodup parents (fun _ _ w _ => complete w)
  have counts (v : V) := T.partialCount_eq_subtreeSize order v (fun w _ => complete w)
  refine ⟨result, ran, ?_⟩
  cases result with
  | none =>
    obtain ⟨v, overflow⟩ := meaning
    exact ⟨v, by simpa only [counts v] using overflow⟩
  | some words => exact fun v => (meaning v).trans (counts v)

/-- This vertex's parent edge contributes twice its resistance times its subtree size. -/
def edgeContributionTwice (v : V) : ℕ :=
  T.subtreeSize (T.edge v) * doubledResistance (T.parent v).isNone

def pathBoundTwice (v : V) : ℕ := ((T.path v).map T.edgeContributionTwice).sum

theorem pathBoundTwice_step (v : V) :
    T.pathBoundTwice v = (T.parent v).elim 0 T.pathBoundTwice + T.edgeContributionTwice v := by
  conv_lhs => unfold pathBoundTwice; rw [T.path_eq v]
  cases T.parent v <;> simp [pathBoundTwice, Nat.add_comm]

theorem pathWeight_eq_half_pathBoundTwice
    (conductance : ∀ e, G.conductance e = if (G.head e).isNone then 2 else 1) (v : V) :
    T.pathWeight v = (T.pathBoundTwice v : ℝ) / 2 := by
  rw [pathWeight, pathEdges, Finset.sum_image (fun _ _ _ _ h => T.edge_injective h)]
  have term (w : V) : ((T.subtreeSize (T.edge w) : ℝ) / G.conductance (T.edge w)) =
      (T.edgeContributionTwice w : ℝ) / 2 := by
    rw [conductance, edgeContributionTwice, ← T.parent_isNone_eq_head, Nat.cast_mul]
    cases h : (T.parent w).isNone <;> norm_num [doubledResistance, h]
  simp_rw [term, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum,
    List.sum_toFinset _ (T.path_nodup v), pathBoundTwice]

def maxPathBoundTwice (order : List V) : ℕ :=
  (order.map T.pathBoundTwice).foldr max 0

theorem pathBoundTwice_le_max (v : V) (order : List V) (mem : v ∈ order) :
    T.pathBoundTwice v ≤ T.maxPathBoundTwice order := by
  induction order with
  | nil => simp at mem
  | cons w rest ih =>
    rw [List.mem_cons] at mem
    change T.pathBoundTwice v ≤ max (T.pathBoundTwice w) (T.maxPathBoundTwice rest)
    rcases mem with rfl | mem
    · exact le_max_left _ _
    · exact (ih mem).trans (le_max_right _ _)

private def maxWord (x y : U64) : U64 := if x ≤ y then y else x

private theorem maxWord_val (x y : U64) : (maxWord x y).val = max x.val y.val := by
  by_cases h : x ≤ y
  · simp [maxWord, h, max_eq_right ((UScalar.le_equiv _ _).mp h)]
  · simp [maxWord, h, max_eq_left (le_of_not_ge (fun hval => h ((UScalar.le_equiv _ _).mpr hval)))]

omit [DecidableEq E] [Fintype V] in
/-- The forward pass overwrites subtree counts with path bounds and retains the maximum. -/
def foldPathBounds (words : V → U64) (maximum : U64) : List V → Result (Option U64)
  | [] => ok (some maximum)
  | v :: rest => do
    let p := T.parent v
    let step ← extend_path_bound (p.elim 0#u64 words) (words v) p.isNone
    match step with
    | none => ok none
    | some bound => foldPathBounds (Function.update words v bound) (maxWord maximum bound) rest

private theorem fold_path_bounds_from (order : List V) (seen : Finset V)
    (words : V → U64) (maximum : U64)
    (nodup : order.Nodup) (parents : T.ParentFirst order)
    (fresh : ∀ v ∈ order, v ∉ seen)
    (available : ∀ v ∈ order, ∀ p, T.parent v = some p → p ∈ seen ∨ p ∈ order)
    (pathWords : ∀ v ∈ seen, (words v).val = T.pathBoundTwice v)
    (countWords : ∀ v ∉ seen, (words v).val = T.subtreeSize (T.edge v)) :
    ∃ result, T.foldPathBounds words maximum order = ok result ∧
      match result with
      | none => U64.max < max maximum.val (T.maxPathBoundTwice order)
      | some word => word.val = max maximum.val (T.maxPathBoundTwice order) := by
  induction order generalizing seen words maximum with
  | nil => exact ⟨some maximum, rfl, by simp [maxPathBoundTwice]⟩
  | cons v rest ih =>
    obtain ⟨vFresh, restNodup⟩ := List.nodup_cons.mp nodup
    obtain ⟨before, restParents⟩ := (T.parentFirst_cons v rest).mp parents
    have parentWord : ((T.parent v).elim 0#u64 words).val =
        (T.parent v).elim 0 T.pathBoundTwice := by
      cases hp : T.parent v with
      | none => rfl
      | some p =>
        apply pathWords p
        rcases available v (List.mem_cons_self ..) p hp with h | h
        · exact h
        · rcases List.mem_cons.mp h with rfl | later
          · exact (T.parent_ne_self _ hp).elim
          · exact (before p later hp).elim
    obtain ⟨step, ran, meaning⟩ := extend_path_bound_execution
      ((T.parent v).elim 0#u64 words) (words v) (T.parent v).isNone
    have stepValue : ((T.parent v).elim 0#u64 words).val +
        (words v).val * doubledResistance (T.parent v).isNone = T.pathBoundTwice v := by
      rw [parentWord, countWords v (fresh v (List.mem_cons_self ..)), T.pathBoundTwice_step]
      rfl
    rw [foldPathBounds, ran, bind_tc_ok]
    cases step with
    | none =>
      refine ⟨none, rfl, ?_⟩
      rw [stepValue] at meaning
      exact meaning.trans_le ((le_max_left _ (T.maxPathBoundTwice rest)).trans (le_max_right _ _))
    | some bound =>
      rw [stepValue] at meaning
      have laterFresh (x : V) (hx : x ∈ rest) : x ∉ insert v seen := by
        have ne : x ≠ v := by
          intro eq
          subst x
          exact vFresh hx
        simp [ne, fresh x (List.mem_cons_of_mem v hx)]
      have laterAvailable (x : V) (hx : x ∈ rest) (p : V) (hp : T.parent x = some p) :
          p ∈ insert v seen ∨ p ∈ rest := by
        simpa [or_assoc, or_left_comm, or_comm] using
          available x (List.mem_cons_of_mem v hx) p hp
      have laterPaths (x : V) (hx : x ∈ insert v seen) :
          (Function.update words v bound x).val = T.pathBoundTwice x := by
        by_cases eq : x = v
        · subst x
          simpa using meaning
        · rw [Function.update_of_ne eq]
          exact pathWords x (by simpa [eq] using hx)
      have laterCounts (x : V) (hx : x ∉ insert v seen) :
          (Function.update words v bound x).val = T.subtreeSize (T.edge x) := by
        have ne : x ≠ v := by
          intro eq
          subst x
          exact hx (Finset.mem_insert_self v seen)
        rw [Function.update_of_ne ne]
        exact countWords x (fun h => hx (Finset.mem_insert_of_mem h))
      obtain ⟨result, called, spec⟩ := ih (insert v seen) (Function.update words v bound)
        (maxWord maximum bound) restNodup restParents laterFresh laterAvailable laterPaths laterCounts
      refine ⟨result, called, ?_⟩
      cases result <;> simpa only [maxWord_val, meaning, max_assoc, maxPathBoundTwice,
        List.map_cons, List.foldr_cons] using spec

/-- The checked forward pass returns the maximum of the exact path bounds or overflows. -/
theorem fold_path_bounds_execution (order : List V) (words : V → U64)
    (nodup : order.Nodup) (parents : T.ParentFirst order) (complete : ∀ v, v ∈ order)
    (counts : ∀ v, (words v).val = T.subtreeSize (T.edge v)) :
    ∃ result, T.foldPathBounds words 0#u64 order = ok result ∧
      match result with
      | none => U64.max < T.maxPathBoundTwice order
      | some bound => bound.val = T.maxPathBoundTwice order := by
  obtain ⟨result, ran, meaning⟩ := T.fold_path_bounds_from order ∅ words 0#u64 nodup parents
    (by simp) (fun _ _ p _ => Or.inr (complete p)) (by simp) (fun v _ => counts v)
  refine ⟨result, ran, ?_⟩
  cases result <;> simpa only [show (0#u64).val = 0 from rfl, zero_max] using meaning

omit [DecidableEq E] [Fintype V] in
/-- Both checked passes of shared bound preparation over the active vertices. -/
def preparePathBound (order : List V) : Result (Option U64) :=
  Aeneas.Std.bind (T.foldSubtreeCounts order) fun
  | none => ok none
  | some words => T.foldPathBounds words 0#u64 order

theorem prepare_path_bound_accepted [Fintype E] (order : List V) (bound : U64)
    (nodup : order.Nodup) (parents : T.ParentFirst order) (complete : ∀ v, v ∈ order)
    (called : T.preparePathBound order = ok (some bound)) : bound.val = T.maxPathBoundTwice order := by
  obtain ⟨counts, counted, countSpec⟩ := T.fold_subtree_counts_execution order nodup parents complete
  rw [preparePathBound, counted, Aeneas.Std.bind_ok] at called
  cases counts with
  | none => cases called
  | some words =>
    obtain ⟨result, ran, meaning⟩ := T.fold_path_bounds_execution order words nodup parents complete countSpec
    have eq := Result.ok.inj (ran.symm.trans called)
    subst result
    exact meaning

end Navier.SharedPrimal.GroundedForest
