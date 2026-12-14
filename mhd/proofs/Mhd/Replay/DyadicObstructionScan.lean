import Mhd.Replay.DyadicObstructionArithmetic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Exact sparse lookup, cut scan, and modular accumulation for the extracted replay. -/

namespace Mhd.DyadicObstructionScan

open Aeneas Aeneas.Std Result ControlFlow WP
open Mhd.Generated.DyadicObstruction.dyadic_obstruction_replay.kernel
open Mhd.DyadicObstructionArithmetic
open scoped BigOperators

set_option autoImplicit false

/-- A total accessor for statements over natural indices. Loop reads use this accessor
only at in-bounds indices. -/
def entry {α : Type} (xs : Slice α) (i : ℕ) (fallback : α) : α :=
  xs.val[i]?.getD fallback

private theorem read_entry {α : Type} (xs : Slice α) (i : Usize) (d : α)
    (inside : i.val < xs.length) : xs.index_usize i = ok (entry xs i.val d) := by
  simp [entry, Slice.index_usize, List.getElem?_eq_getElem inside]

private theorem write_entry {α : Type} (xs : Slice α) (i : Usize) (x : α)
    (inside : i.val < xs.length) : xs.update i x = ok (xs.set i x) := by
  obtain ⟨_, run, rfl⟩ := spec_imp_exists (Slice.update_spec xs i x inside)
  exact run

private theorem entry_set {α : Type} (xs : Slice α) (i : Usize) (x d : α) (j : ℕ)
    (inside : i.val < xs.length) :
    entry (xs.set i x) j d = if i.val = j then x else entry xs j d := by
  by_cases same : i.val = j
  · subst j
    simp [entry, Slice.set, Slice.setAtNat, inside]
  · simp [entry, Slice.set, Slice.setAtNat, same]

private theorem next_index {n : ℕ} (i : Usize) (inside : i.val < n) (fits : n ≤ Usize.max) :
    ∃ next : Usize, i + 1#usize = ok next ∧ next.val = i.val + 1 := by
  apply spec_imp_exists
  apply Usize.add_spec
  change i.val + 1 ≤ Usize.max
  omega

def edgeAt (edges : Slice Edge) (i : ℕ) : Edge :=
  entry edges i ⟨0#usize, 0#usize, 0#u64, 0#i64⟩

def supportAt (support : Slice SupportedCurrent) (i : ℕ) : SupportedCurrent :=
  entry support i ⟨0#usize, 0#u32⟩

def rowAt (rows : Slice U32) (i : ℕ) : U32 := entry rows i 0#u32

structure Endpoints (edges : Slice Edge) (vertices : ℕ) : Prop where
  tail : ∀ i < edges.length, (edgeAt edges i).tail.val < vertices
  head : ∀ i < edges.length, (edgeAt edges i).head.val < vertices

structure SupportShape (support : Slice SupportedCurrent) (edges modulus : ℕ) : Prop where
  key : ∀ j < support.length, (supportAt support j).edge.val < edges
  sorted : ∀ a b, a < b → b < support.length →
    (supportAt support a).edge.val < (supportAt support b).edge.val
  canonical : ∀ j < support.length, (supportAt support j).residue.val < modulus
  nonzero : ∀ j < support.length, (supportAt support j).residue.val ≠ 0

/-- The mathematical current is zero at every edge omitted from the support. -/
noncomputable def currentAt (support : Slice SupportedCurrent) (edge : ℕ) : U32 := by
  classical
  exact if h : ∃ i : Fin support.length, (supportAt support i.val).edge.val = edge then
    (supportAt support h.choose.val).residue else 0#u32

theorem currentAt_absent (support : Slice SupportedCurrent) (e : ℕ)
    (absent : ¬ ∃ i : Fin support.length, (supportAt support i.val).edge.val = e) :
    currentAt support e = 0#u32 := by
  unfold currentAt
  rw [dif_neg absent]

theorem currentAt_present {support : Slice SupportedCurrent} {edges modulus : ℕ}
    (shape : SupportShape support edges modulus) (i : Fin support.length) :
    currentAt support (supportAt support i.val).edge.val = (supportAt support i.val).residue := by
  have found : ∃ j : Fin support.length,
      (supportAt support j.val).edge.val = (supportAt support i.val).edge.val := ⟨i, rfl⟩
  have unique : found.choose.val = i.val := by
    have same := found.choose_spec
    rcases lt_trichotomy found.choose.val i.val with before | equal | after
    · exact ((shape.sorted _ _ before i.isLt).ne same).elim
    · exact equal
    · exact ((shape.sorted _ _ after found.choose.isLt).ne same.symm).elim
  unfold currentAt
  rw [dif_pos found, unique]

def DropAt (edges : Slice Edge) (support : Slice SupportedCurrent) (potential : Slice U32)
    (m : U32) (i : ℕ) : Prop :=
  let e := edgeAt edges i
  (e.resistance.val : ZMod m.val) * (currentAt support i).val =
    ((rowAt potential e.head.val).val : ZMod m.val) - (rowAt potential e.tail.val).val

def chargeTerm (edges : Slice Edge) (support : Slice SupportedCurrent) (m : U32)
    (v j : ℕ) : ZMod m.val :=
  let y := supportAt support j
  let e := edgeAt edges y.edge.val
  (if e.head.val = v then (y.residue.val : ZMod m.val) else 0) -
    (if e.tail.val = v then (y.residue.val : ZMod m.val) else 0)

def detectionTerm (edges : Slice Edge) (support : Slice SupportedCurrent) (m : U32)
    (j : ℕ) : ZMod m.val :=
  let y := supportAt support j
  let e := edgeAt edges y.edge.val
  (e.resistance.val : ZMod m.val) * y.residue.val * (e.source.val : ZMod m.val)

/-- Head-minus-tail charge, including both contributions of a self-loop. -/
def charge (edges : Slice Edge) (support : Slice SupportedCurrent) (m : U32) (v : ℕ) :
    ZMod m.val := ∑ j ∈ Finset.range support.length, chargeTerm edges support m v j

/-- The resistance-weighted product with the signed impressed current. -/
def detection (edges : Slice Edge) (support : Slice SupportedCurrent) (m : U32) :
    ZMod m.val := ∑ j ∈ Finset.range support.length, detectionTerm edges support m j

/-- The cursor partitions support keys at the edge about to be checked. -/
private structure MergeAt (support : Slice SupportedCurrent) (edge cursor : ℕ) : Prop where
  bounded : cursor ≤ support.length
  consumed : ∀ j < cursor, (supportAt support j).edge.val < edge
  pending : ∀ j, cursor ≤ j → j < support.length → edge ≤ (supportAt support j).edge.val

private theorem MergeAt.start (support : Slice SupportedCurrent) : MergeAt support 0 0 := by
  refine ⟨Nat.zero_le _, ?_, fun _ _ _ => Nat.zero_le _⟩
  intro j hj
  exact (Nat.not_lt_zero j hj).elim

private theorem MergeAt.take {support : Slice SupportedCurrent} {edges modulus i cursor : ℕ}
    (shape : SupportShape support edges modulus) (partition : MergeAt support i cursor)
    (inside : cursor < support.length) (matchKey : (supportAt support cursor).edge.val = i) :
    MergeAt support (i + 1) (cursor + 1) := by
  refine ⟨inside, ?_, ?_⟩
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with before | same
    · exact (partition.consumed j before).trans (Nat.lt_succ_self _)
    · simp [same, matchKey]
  · intro j later hj
    exact Nat.succ_le_of_lt (matchKey ▸ shape.sorted _ _ later hj)

private theorem MergeAt.skip {support : Slice SupportedCurrent} {edges modulus i cursor : ℕ}
    (shape : SupportShape support edges modulus) (partition : MergeAt support i cursor)
    (missing : ∀ _ : cursor < support.length, (supportAt support cursor).edge.val ≠ i) :
    currentAt support i = 0#u32 ∧ MergeAt support (i + 1) cursor := by
  have pending : ∀ j, cursor ≤ j → j < support.length →
      i + 1 ≤ (supportAt support j).edge.val := by
    intro j later hj
    have inside : cursor < support.length := later.trans_lt hj
    have ahead : i < (supportAt support cursor).edge.val :=
      lt_of_le_of_ne (partition.pending cursor le_rfl inside) (Ne.symm (missing inside))
    rcases Nat.lt_or_eq_of_le later with before | same
    · exact Nat.succ_le_of_lt (ahead.trans (shape.sorted _ _ before hj))
    · simpa only [← same] using Nat.succ_le_of_lt ahead
  refine ⟨currentAt_absent support i ?_, ⟨partition.bounded, ?_, pending⟩⟩
  · rintro ⟨j, same⟩
    by_cases before : j.val < cursor
    · exact (partition.consumed j.val before).ne same
    · have ahead := pending j.val (Nat.le_of_not_gt before) j.isLt
      omega
  · exact fun j before => (partition.consumed j before).trans (Nat.lt_succ_self _)

/-- A scan either passes the full range or returns its first failing index. -/
def FirstFailure (n : ℕ) (valid : ℕ → Prop) : Option Usize → Prop
  | none => ∀ i < n, valid i
  | some i => i.val < n ∧ ¬ valid i.val ∧ ∀ j < i.val, valid j

private theorem first_failure_unique {n : ℕ} {valid : ℕ → Prop} {a b : Option Usize}
    (ha : FirstFailure n valid a) (hb : FirstFailure n valid b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exact (hb.2.1 (ha _ hb.1)).elim
  | some a =>
    cases b with
    | none => exact (ha.2.1 (hb _ ha.1)).elim
    | some b =>
      congr 1
      apply (UScalar.eq_equiv a b).mpr
      rcases lt_trichotomy a.val b.val with before | same | after
      · exact (ha.2.1 (hb.2.2 _ before)).elim
      · exact same
      · exact (hb.2.1 (ha.2.2 _ after)).elim

private theorem first_failure_iff {n : ℕ} {valid : ℕ → Prop} {run : Result (Option Usize)}
    (spec : run ⦃ FirstFailure n valid ⦄) (out : Option Usize) :
    run = ok out ↔ FirstFailure n valid out := by
  constructor
  · intro ran
    rwa [ran, spec_ok] at spec
  · intro verified
    obtain ⟨actual, ran, found⟩ := spec_imp_exists spec
    rw [first_failure_unique found verified] at ran
    exact ran

private theorem current_at_step {support : Slice SupportedCurrent} {edges modulus : ℕ}
    (shape : SupportShape support edges modulus) (edge next : Usize)
    (partition : MergeAt support edge.val next.val) :
    ∃ cursor, current_at support edge next = ok (currentAt support edge.val, cursor) ∧
      MergeAt support (edge.val + 1) cursor.val := by
  by_cases inside : next.val < support.length
  · let y := supportAt support next.val
    have got : support.index_usize next = ok y := read_entry _ _ _ inside
    by_cases atEdge : y.edge.val = edge.val
    · obtain ⟨cursor, advance, cv⟩ := next_index next inside support.length_ineq
      have value : currentAt support edge.val = y.residue := by
        rw [← atEdge]
        exact currentAt_present shape ⟨next.val, inside⟩
      refine ⟨cursor, ?_, by rw [cv]; exact partition.take shape inside atEdge⟩
      simp [current_at, inside, got, UScalar.eq_equiv, atEdge, advance, value]
    · obtain ⟨value, pending⟩ := partition.skip shape (fun _ => atEdge)
      exact ⟨next, by simp [current_at, inside, got, UScalar.eq_equiv, atEdge, value], pending⟩
  · obtain ⟨value, pending⟩ := partition.skip shape (fun h => (inside h).elim)
    exact ⟨next, by simp [current_at, inside, value], pending⟩

private abbrev DropState := Usize × Usize

private def DropInvariant (support : Slice SupportedCurrent) (valid : ℕ → Prop)
    (s : DropState) : Prop :=
  MergeAt support s.1.val s.2.val ∧ ∀ j < s.1.val, valid j

/-- Every edge is checked, even when the support cursor has no entry at that edge. -/
theorem first_bad_drop_spec (edges : Slice Edge) (support : Slice SupportedCurrent)
    (potential : Slice U32) (m : U32) (endpoints : Endpoints edges potential.length)
    (shape : SupportShape support edges.length m.val) (hm : 0 < m.val)
    (canonical : ∀ v < potential.length, (rowAt potential v).val < m.val) :
    first_bad_drop edges support potential m ⦃ FirstFailure edges.length (DropAt edges support potential m) ⦄ := by
  let body := fun s : DropState => first_bad_drop_loop.body edges support potential m s.1 s.2
  let valid := DropAt edges support potential m
  change loop body (0#usize, 0#usize) ⦃ FirstFailure edges.length valid ⦄
  apply loop.spec_decr_nat (fun s : DropState => edges.length - s.1.val) (DropInvariant support valid)
  · rintro ⟨i, next⟩ ⟨partition, passed⟩
    by_cases inside : i.val < edges.length
    · let e := edgeAt edges i.val
      let t := rowAt potential e.tail.val
      let h := rowAt potential e.head.val
      have gotE : edges.index_usize i = ok e := read_entry _ _ _ inside
      have ti : e.tail.val < potential.length := endpoints.tail _ inside
      have hi : e.head.val < potential.length := endpoints.head _ inside
      have gotT : potential.index_usize e.tail = ok t := read_entry _ _ _ ti
      have gotH : potential.index_usize e.head = ok h := read_entry _ _ _ hi
      obtain ⟨cursor, gotY, merged⟩ := current_at_step shape i next partition
      obtain ⟨weighted, gotWeighted, boundWeighted, weightedValue⟩ :=
        weighted_current_spec e.resistance (currentAt support i.val) m hm
      obtain ⟨drop, gotDrop, boundDrop, dropValue⟩ := sub_mod_spec h t m hm (canonical _ ti)
      have check : weighted = drop ↔ valid i.val := by
        rw [word_eq_iff boundWeighted boundDrop, weightedValue, dropValue]
        rfl
      change body (i, next) ⦃ _ ⦄
      simp only [body, first_bad_drop_loop.body, UScalar.lt_equiv, Slice.len_val, inside,
        if_true, gotY, bind_tc_ok]
      change (do
        let edge ← edges.index_usize i
        let head ← potential.index_usize edge.head
        let tail ← potential.index_usize edge.tail
        let drop ← sub_mod head tail m
        let weighted ← weighted_current edge.resistance (currentAt support i.val) m
        if weighted != drop then ok (done (some i))
        else
          let nextI ← i + 1#usize
          ok (cont (nextI, cursor))) ⦃ _ ⦄
      simp only [gotE, gotT, gotH, gotWeighted, gotDrop, bind_tc_ok, bne_iff_ne]
      by_cases equal : weighted = drop
      · obtain ⟨nextI, advance, iv⟩ := next_index i inside edges.length_ineq
        rw [if_neg (not_not_intro equal), advance, bind_tc_ok, spec_ok]
        change (MergeAt support nextI.val cursor.val ∧ (∀ j < nextI.val, valid j)) ∧ _
        rw [iv]
        refine ⟨⟨merged, ?_⟩, by omega⟩
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with before | same
        · exact passed j before
        · exact same.symm ▸ check.mp equal
      · rw [if_pos equal, spec_ok]
        exact ⟨inside, check.not.mp equal, passed⟩
    · have exhausted := Nat.le_of_not_gt inside
      simp only [body, first_bad_drop_loop.body, UScalar.lt_equiv, Slice.len_val, inside, if_false,
        spec_ok, FirstFailure]
      exact fun j hj => passed j (hj.trans_le exhausted)
  · exact ⟨MergeAt.start support, fun j hj => (Nat.not_lt_zero j hj).elim⟩

theorem first_bad_drop_iff (edges : Slice Edge) (support : Slice SupportedCurrent)
    (potential : Slice U32) (m : U32) (endpoints : Endpoints edges potential.length)
    (shape : SupportShape support edges.length m.val) (hm : 0 < m.val)
    (canonical : ∀ v < potential.length, (rowAt potential v).val < m.val) (out : Option Usize) :
    first_bad_drop edges support potential m = ok out ↔
      FirstFailure edges.length (DropAt edges support potential m) out :=
  first_failure_iff (first_bad_drop_spec edges support potential m endpoints shape hm canonical) out

/-- Each partial result represents the sums over the processed support prefix. -/
structure Ledger (edges : Slice Edge) (support : Slice SupportedCurrent) (m : U32)
    (vertices processed : ℕ) (w : U32) (rows : Slice U32) : Prop where
  row_count : rows.length = vertices
  canonical : ∀ v < vertices, (rowAt rows v).val < m.val
  charge : ∀ v < vertices, ((rowAt rows v).val : ZMod m.val) =
    ∑ j ∈ Finset.range processed, chargeTerm edges support m v j
  detection : (w.val : ZMod m.val) = ∑ j ∈ Finset.range processed, detectionTerm edges support m j
  detection_canonical : w.val < m.val

abbrev Accumulated (edges : Slice Edge) (support : Slice SupportedCurrent) (m : U32)
    (vertices : ℕ) (w : U32) (rows : Slice U32) : Prop :=
  Ledger edges support m vertices support.length w rows

private theorem rowAt_set (rows : Slice U32) (i : Usize) (x : U32) (v : ℕ)
    (inside : i.val < rows.length) :
    rowAt (rows.set i x) v = if i.val = v then x else rowAt rows v :=
  entry_set rows i x 0#u32 v inside

private theorem row_set_canonical (rows : Slice U32) (m : U32) (i : Usize) (x : U32)
    (inside : i.val < rows.length) (bound : x.val < m.val)
    (canonical : ∀ v < rows.length, (rowAt rows v).val < m.val) :
    ∀ v < (rows.set i x).length, (rowAt (rows.set i x) v).val < m.val := by
  intro v hv
  rw [Slice.set_length] at hv
  rw [rowAt_set _ _ _ _ inside]
  split
  · exact bound
  · exact canonical v hv

private theorem row_set_value (rows : Slice U32) (m : U32) (i : Usize) (x : U32) (v : ℕ)
    (inside : i.val < rows.length) (delta : ZMod m.val)
    (value : (x.val : ZMod m.val) = (rowAt rows i.val).val + delta) :
    ((rowAt (rows.set i x) v).val : ZMod m.val) = (rowAt rows v).val +
      (if i.val = v then delta else 0) := by
  rw [rowAt_set _ _ _ _ inside]
  split
  · next equal => exact equal ▸ value
  · rw [add_zero]

private theorem ledger_step {edges : Slice Edge} {support : Slice SupportedCurrent} {m : U32}
    {vertices j : ℕ} {w : U32} {rows : Slice U32}
    (ledger : Ledger edges support m vertices j w rows)
    (e : Edge) (y t h nextW : U32)
    (edge : e = edgeAt edges (supportAt support j).edge.val)
    (current : y = (supportAt support j).residue)
    (ti : e.tail.val < rows.length) (hi : e.head.val < rows.length)
    (tb : t.val < m.val) (hb : h.val < m.val) (wb : nextW.val < m.val)
    (tv : (t.val : ZMod m.val) = (rowAt rows e.tail.val).val - y.val)
    (hv : (h.val : ZMod m.val) = (rowAt (rows.set e.tail t) e.head.val).val + y.val)
    (wv : (nextW.val : ZMod m.val) = (w.val : ZMod m.val) + detectionTerm edges support m j) :
    Ledger edges support m vertices (j + 1) nextW ((rows.set e.tail t).set e.head h) := by
  let rs := rows.set e.tail t
  have sameLength : rs.length = rows.length := Slice.set_length ..
  have hi' : e.head.val < rs.length := sameLength ▸ hi
  have finalLength : (rs.set e.head h).length = vertices := by
    rw [Slice.set_length, sameLength, ledger.row_count]
  have canonical : ∀ v < rows.length, (rowAt rows v).val < m.val := by
    rw [ledger.row_count]
    exact ledger.canonical
  refine ⟨finalLength, ?_, ?_, ?_, wb⟩
  · rw [← finalLength]
    exact row_set_canonical rs m e.head h hi' hb
      (row_set_canonical rows m e.tail t ti tb canonical)
  · intro v hv'
    have subtract := row_set_value rows m e.tail t v ti (-(y.val : ZMod m.val))
      (by simpa only [sub_eq_add_neg] using tv)
    have add := row_set_value rs m e.head h v hi' (y.val : ZMod m.val) hv
    rw [add, subtract, Finset.sum_range_succ, ← ledger.charge v hv']
    simp only [chargeTerm, ← edge, ← current]
    by_cases tail : e.tail.val = v <;> by_cases head : e.head.val = v <;>
      simp [tail, head, sub_eq_add_neg, add_comm]
  · rw [Finset.sum_range_succ, ← ledger.detection, wv]

private abbrev AccumulationState := Slice U32 × U32 × Usize

private def AccumulationInvariant (edges : Slice Edge) (support : Slice SupportedCurrent) (m : U32)
    (vertices : ℕ) (s : AccumulationState) : Prop :=
  s.2.2.val ≤ support.length ∧ Ledger edges support m vertices s.2.2.val s.2.1 s.1

/-- The extracted support fold terminates with the exact charges and signed detection. -/
theorem accumulate_spec (edges : Slice Edge) (support : Slice SupportedCurrent) (m : U32)
    (rows : Slice U32) (endpoints : Endpoints edges rows.length)
    (shape : SupportShape support edges.length m.val) (hm : 0 < m.val)
    (zero : ∀ v < rows.length, (rowAt rows v).val = 0) :
    accumulate edges support m rows ⦃ out => Accumulated edges support m rows.length out.1 out.2 ⦄ := by
  let body := fun s : AccumulationState => accumulate_loop.body edges support m s.1 s.2.1 s.2.2
  change loop body (rows, 0#u32, 0#usize) ⦃ _ ⦄
  apply loop.spec_decr_nat (fun s : AccumulationState => support.length - s.2.2.val)
    (AccumulationInvariant edges support m rows.length)
  · rintro ⟨rs, w, i⟩ ⟨bound, ledger⟩
    change i.val ≤ support.length at bound
    change Ledger edges support m rows.length i.val w rs at ledger
    by_cases inside : i.val < support.length
    · let supportEntry := supportAt support i.val
      let e := edgeAt edges supportEntry.edge.val
      have ei : supportEntry.edge.val < edges.length := shape.key _ inside
      have ti : e.tail.val < rs.length := ledger.row_count ▸ endpoints.tail _ ei
      have hi : e.head.val < rs.length := ledger.row_count ▸ endpoints.head _ ei
      have gotSupport : support.index_usize i = ok supportEntry := read_entry _ _ _ inside
      have gotEdge : edges.index_usize supportEntry.edge = ok e := read_entry _ _ _ ei
      have gotT : rs.index_usize e.tail = ok (rowAt rs e.tail.val) := read_entry _ _ _ ti
      obtain ⟨t, gotTail, tailBound, tailValue⟩ :=
        sub_mod_spec (rowAt rs e.tail.val) supportEntry.residue m hm (shape.canonical _ inside)
      let afterTail := rs.set e.tail t
      have wroteTail : rs.update e.tail t = ok afterTail := write_entry _ _ _ ti
      have hi' : e.head.val < afterTail.length := (Slice.set_length .. : afterTail.length = rs.length) ▸ hi
      have gotH : afterTail.index_usize e.head = ok (rowAt afterTail e.head.val) := read_entry _ _ _ hi'
      obtain ⟨h, gotHead, headBound, headValue⟩ :=
        add_mod_spec (rowAt afterTail e.head.val) supportEntry.residue m hm
      obtain ⟨coefficient, gotCoeff, _, coeffValue⟩ :=
        weighted_current_spec e.resistance supportEntry.residue m hm
      obtain ⟨source, gotSource, _, sourceValue⟩ := reduce_signed_spec e.source m hm
      obtain ⟨term, gotTerm, _, termValue⟩ := mul_mod_spec coefficient source m hm
      obtain ⟨nextW, gotW, wBound, wValue⟩ := add_mod_spec w term m hm
      have sumValue : (nextW.val : ZMod m.val) = (w.val : ZMod m.val) +
          detectionTerm edges support m i.val := by
        rw [wValue, termValue, coeffValue, sourceValue]
        rfl
      obtain ⟨nextI, advance, iv⟩ := next_index i inside support.length_ineq
      change body (rs, w, i) ⦃ _ ⦄
      simp only [body, accumulate_loop.body, UScalar.lt_equiv, Slice.len_val, inside, if_true,
        gotSupport, gotEdge, gotT, gotTail, wroteTail, gotH, gotHead,
        write_entry afterTail e.head h hi', gotCoeff, gotSource, gotTerm, gotW, advance, bind_tc_ok, spec_ok]
      change (nextI.val ≤ support.length ∧
        Ledger edges support m rows.length nextI.val nextW (afterTail.set e.head h)) ∧ _
      rw [iv]
      exact ⟨⟨inside, ledger_step ledger e supportEntry.residue t h nextW rfl rfl ti hi
        tailBound headBound wBound tailValue headValue sumValue⟩, by omega⟩
    · have atEnd : i.val = support.length := by omega
      simp only [body, accumulate_loop.body, UScalar.lt_equiv, Slice.len_val, inside, if_false, spec_ok]
      change Ledger edges support m rows.length support.length w rs
      rwa [← atEnd]
  · refine ⟨Nat.zero_le _, rfl, ?_, ?_, ?_, hm⟩
    · intro v hv
      rw [zero v hv]
      exact hm
    · intro v hv
      rw [zero v hv]
      simp
    · simp

/-- The row scan terminates with the first nonzero charge, if there is one. -/
theorem first_nonzero_spec (rows : Slice U32) :
    first_nonzero rows ⦃ FirstFailure rows.length (fun v => (rowAt rows v).val = 0) ⦄ := by
  let body := first_nonzero_loop.body rows
  let valid := fun v => (rowAt rows v).val = 0
  let passed := fun (i : Usize) => ∀ v < i.val, valid v
  change loop body 0#usize ⦃ FirstFailure rows.length valid ⦄
  apply loop.spec_decr_nat (fun i : Usize => rows.length - i.val) passed
  · intro i checked
    by_cases inside : i.val < rows.length
    · have got : rows.index_usize i = ok (rowAt rows i.val) := read_entry _ _ _ inside
      have wordZero : rowAt rows i.val = 0#u32 ↔ valid i.val := UScalar.eq_equiv ..
      simp only [body, first_nonzero_loop.body, UScalar.lt_equiv, Slice.len_val, inside, if_true,
        got, bind_tc_ok, bne_iff_ne]
      by_cases zero : rowAt rows i.val = 0#u32
      · obtain ⟨next, advance, nv⟩ := next_index i inside rows.length_ineq
        rw [if_neg (not_not_intro zero), advance, bind_tc_ok, spec_ok]
        change (∀ v < next.val, valid v) ∧ _
        rw [nv]
        refine ⟨?_, by omega⟩
        intro v hv
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hv) with before | same
        · exact checked v before
        · exact same.symm ▸ wordZero.mp zero
      · rw [if_pos zero, spec_ok]
        exact ⟨inside, wordZero.not.mp zero, checked⟩
    · have exhausted := Nat.le_of_not_gt inside
      simp only [body, first_nonzero_loop.body, UScalar.lt_equiv, Slice.len_val, inside, if_false,
        spec_ok, FirstFailure]
      exact fun v hv => checked v (hv.trans_le exhausted)
  · intro v hv
    exact (Nat.not_lt_zero v hv).elim

theorem first_nonzero_iff (rows : Slice U32) (out : Option Usize) :
    first_nonzero rows = ok out ↔ FirstFailure rows.length (fun v => (rowAt rows v).val = 0) out :=
  first_failure_iff (first_nonzero_spec rows) out

/-- info: 'Mhd.DyadicObstructionScan.first_bad_drop_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_bad_drop_iff

/-- info: 'Mhd.DyadicObstructionScan.accumulate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accumulate_spec

/-- info: 'Mhd.DyadicObstructionScan.first_nonzero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_nonzero_iff

end Mhd.DyadicObstructionScan
