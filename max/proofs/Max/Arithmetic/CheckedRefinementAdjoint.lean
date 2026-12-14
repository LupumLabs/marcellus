import Max.Arithmetic.CheckedRefinementOrder

/-! Exact predicates and checked stage folds for the seam verdict proofs.

`Admits` requires equal traces, the registered work moments, and energy at most the
budget. `Excludes` requires column balance and a squared pairing strictly above the
energy times the budget. Each incident seam contributes positively at its lower patch
and negatively at its higher patch. The checked fold accumulates each side in seam
order, starting at its first reaction, before one subtraction.

`Registered` states the table, incidence, and word invariants required after registration.
It supports chains, trees and declared graphs, with either full or reduced matrices.
The proof stages decide the exact predicates whenever they return a Boolean, using
lowest-terms words for equality, and are total on registered tables and decoded words.
`Max.CheckedRefinementVerdict` relates those stages to the extracted Rust verdicts.
`Max.CheckedRefinementRefusal` gives instances where true and false predicates both
lead to arithmetic refusal. -/

namespace Max.CheckedRefinementAdjoint

open Aeneas Aeneas.Std Result
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open MaxEllipsoidCurlSource.patch_curl.chain.kernel
open EllipsoidCurlWordReplay EllipsoidCurlArithmetic
open CheckedRefinement CheckedRefinementWords
open CheckedRefinementOrder (Abs)
open WhitneyChainKernelSoundness (entry dotValue energyValue checked_dot_sound energy_from_sound
  balanced_column_sound)

set_option autoImplicit false

/-! ### Words of a registered seam system -/

/-- A row-major Rust `Matrix`. -/
structure Table where
  rows : ℕ
  columns : ℕ
  entries : Slice Rational

/-- `Matrix::row`: the contiguous slice of one row. -/
def Table.row (m : Table) (r : ℕ) : Slice Rational :=
  ⟨(m.entries.val.drop (r * m.columns)).take m.columns, by
    have := m.entries.property
    simp only [List.length_take, List.length_drop]
    omega⟩

/-- One patch: its frame edges, block tables and trace edges. -/
structure Patch where
  edges : List ℕ
  work : Table
  trace : Table
  gram : Table
  traceEdges : List ℕ

/-- A seam's ordered endpoints and sorted shared edges. -/
structure Seam where
  lower : ℕ
  higher : ℕ
  edges : List ℕ

/-- The words used by the seam verdicts, with the decoded moments. -/
structure System where
  patches : List Patch
  seams : List Seam
  target : Slice Rational

/-- The table shapes the soundness argument reads; implied by `Registered`. -/
structure Shaped (S : System) : Prop where
  gram : ∀ P ∈ S.patches, P.gram.entries.length = P.gram.columns * P.gram.columns
  work : ∀ P ∈ S.patches, P.work.columns = P.gram.columns ∧
    P.work.entries.length = S.target.length * P.work.columns
  trace : ∀ P ∈ S.patches, P.trace.columns = P.gram.columns ∧
    P.trace.entries.length = P.traceEdges.length * P.trace.columns ∧ P.traceEdges.length ≤ 64
  width : ∀ P ∈ S.patches, P.gram.columns ≤ UScalar.cMax .Usize

/-! ### Registration and decoding invariants -/

/-- `decode_word`: `Rational::from_word` on a `RationalValue` (`i64`, `NonZeroU64`). -/
def WireWord (w : Rational) : Prop :=
  ∃ (n : I64) (d : U64), 0 < d.val ∧ Rational.from_word n d = ok w

/-- A receipt moment: `from_word(numerator, u64::from(denominator))` with an `i64`
numerator and the `NonZeroU32` common denominator of `FrozenWorkCoordinates`. -/
def MomentWord (w : Rational) : Prop :=
  ∃ (n : I64) (d : U64), 0 < d.val ∧ d.val ≤ 2 ^ 32 - 1 ∧ Rational.from_word n d = ok w

/-- `budget_word`: `from_word` on the widened `SquaredCurlBudget` numerator and denominator. -/
def BudgetWord (w : Rational) : Prop :=
  ∃ (n : I64) (d : U64), 0 ≤ n.val ∧ n.val ≤ 2 ^ 32 - 1 ∧ 0 < d.val ∧ d.val ≤ 2 ^ 32 - 1 ∧
    Rational.from_word n d = ok w

theorem WireWord.normal {w : Rational} (h : WireWord w) : Normal w := by
  obtain ⟨n, d, hd, run⟩ := h
  obtain ⟨out, run', normal, -⟩ := from_word_spec (n := n) hd
  rw [run] at run'
  cases run'
  exact normal

theorem MomentWord.normal {w : Rational} (h : MomentWord w) : Normal w := by
  obtain ⟨n, d, hd, -, run⟩ := h
  exact WireWord.normal ⟨n, d, hd, run⟩

theorem BudgetWord.normal {w : Rational} (h : BudgetWord w) : Normal w := by
  obtain ⟨n, d, -, -, hd, -, run⟩ := h
  exact WireWord.normal ⟨n, d, hd, run⟩

/-- Edges of seam `s`, or none if absent. -/
def seamEdgesAt (S : System) (s : ℕ) : List ℕ := (S.seams[s]?.map Seam.edges).getD []

/-- The seams with lower endpoint `p`, in increasing seam order. -/
def lowerSeams (S : System) (p : ℕ) : List ℕ :=
  (List.range S.seams.length).filter fun s => S.seams[s]?.map Seam.lower == some p

/-- The seams with higher endpoint `p`, in increasing seam order. -/
def higherSeams (S : System) (p : ℕ) : List ℕ :=
  (List.range S.seams.length).filter fun s => S.seams[s]?.map Seam.higher == some p

/-- Invariants of the registered tables that the adjoint and primal paths read. Each clause
cites the Rust item it mirrors; they are hypotheses of the model, not derived from the
unextracted registration code. Geometric facts (the Gram is a weighted curl Gram, work rows
come from the frozen tests) are not modelled. -/
structure Registered (S : System) : Prop where
  /-- `assemble_chain` (`PatchCount`, `patch_count : NonZeroUsize`) and
  `WhitneyPatchTreeCurlSystem::new`: one to `MAX_CELLS = 64` patches. -/
  patchCount : 1 ≤ S.patches.length ∧ S.patches.length ≤ 64
  /-- At most `MAX_SEAMS = 2016` declared seams for graphs, or one per nonroot patch
  for chains and trees. -/
  seamCount : S.seams.length ≤ 2016
  /-- `SeamPairs::ends`: distinct ordered endpoints within the patch list. -/
  seamEndpoints : ∀ (j : ℕ) (seam : Seam), S.seams[j]? = some seam →
    seam.lower < seam.higher ∧ seam.higher < S.patches.length
  /-- `PatchGeometry.edges` (`assemble_patch`): strictly increasing target edges, each below
  the target edge count, which `check_basis_shape` bounds by `MAX_DIMENSION = 64`. -/
  edges : ∀ P ∈ S.patches, P.edges.Pairwise (· < ·) ∧ ∀ e ∈ P.edges, e < 64
  /-- `SeamSystem::new`: seam edges are the lower endpoint's edges also present at the higher
  endpoint. -/
  seamEdges : ∀ (j : ℕ) (seam : Seam) (P Q : Patch), S.seams[j]? = some seam →
    S.patches[seam.lower]? = some P → S.patches[seam.higher]? = some Q →
    seam.edges = P.edges.filter (Q.edges.contains ·)
  /-- `SeamSystem::new`: trace edges are the frame edges on a lower-end or higher-end seam. -/
  traceEdges : ∀ (p : ℕ) (P : Patch), S.patches[p]? = some P → P.traceEdges = P.edges.filter fun e =>
    (lowerSeams S p ++ higherSeams S p).any fun s => (seamEdgesAt S s).contains e
  /-- `Patch::new`, `Block::columns`, `verify_chart`: the square curl Gram, with width at most
  the full frame's width. -/
  gram : ∀ P ∈ S.patches, P.gram.rows = P.gram.columns ∧ P.gram.columns ≤ P.edges.length ∧
    P.gram.entries.length = P.gram.columns * P.gram.columns
  /-- The work matrix has one row per receipt moment and shares the block width. -/
  work : ∀ P ∈ S.patches, P.work.rows = S.target.length ∧ P.work.columns = P.gram.columns ∧
    P.work.entries.length = P.work.rows * P.work.columns
  /-- The trace matrix has one row per trace edge and shares the block width. -/
  trace : ∀ P ∈ S.patches, P.trace.rows = P.traceEdges.length ∧ P.trace.columns = P.gram.columns ∧
    P.trace.entries.length = P.trace.rows * P.trace.columns
  /-- Every table word is in lowest terms. Assumed: registration builds table words with
  `from_word`, `ZERO`, `ONE` and kernel operations, which keep lowest terms on lowest-terms
  inputs (`from_word_spec` and the kernel lemmas), but that code is not extracted. -/
  normal : ∀ P ∈ S.patches,
    ∀ w ∈ P.work.entries.val ++ P.trace.entries.val ++ P.gram.entries.val, Normal w
  /-- `FrozenWorkSource::new` (`TestLimit`), `check_receipt` (`MomentShape`) and
  `FrozenWorkCoordinates`: at most 64 moments, `i64` numerators over one `NonZeroU32` common
  denominator for the whole vector, decoded as `from_word(numerator, u64::from(denominator))`
  (`witness::target`). -/
  target : S.target.length ≤ 64 ∧ ∃ d : U64, 0 < d.val ∧ d.val ≤ 2 ^ 32 - 1 ∧
    ∀ w ∈ S.target.val, ∃ n : I64, Rational.from_word n d = ok w

/-- `Patch::new` uses the full frame and selects each trace edge by its position in that frame. -/
def FullCoordinates (S : System) : Prop :=
  ∀ P ∈ S.patches, P.gram.columns = P.edges.length ∧
    ∀ r < P.trace.rows, ∀ c < P.trace.columns,
      value (P.trace.entries.val[r * P.trace.columns + c]?.getD Rational.ZERO) =
        if P.edges[c]? = P.traceEdges[r]? then 1 else 0

/-- Witness words produced by `witness::decode`, and the budget word. -/
structure Decoded (fields : List (Slice Rational)) (y : Slice Rational)
    (reactions : List (Slice Rational)) (budget : Rational) : Prop where
  fields : ∀ u ∈ fields, ∀ w ∈ u.val, WireWord w
  covector : ∀ w ∈ y.val, WireWord w
  reactions : ∀ r ∈ reactions, ∀ w ∈ r.val, WireWord w
  budget : BudgetWord budget

private theorem sorted_length_le {xs : List ℕ} (h : xs.Pairwise (· < ·)) (b : ∀ e ∈ xs, e < 64) :
    xs.length ≤ 64 := by
  have nd : xs.Nodup := h.imp (fun hlt => ne_of_lt hlt)
  rw [← List.toFinset_card_of_nodup nd]
  calc xs.toFinset.card ≤ (Finset.range 64).card :=
        Finset.card_le_card fun e he => Finset.mem_range.mpr (b e (List.mem_toFinset.mp he))
    _ = 64 := Finset.card_range 64

theorem Registered.width {S : System} (hS : Registered S) {P : Patch} (mem : P ∈ S.patches) :
    P.edges.length ≤ 64 :=
  sorted_length_le (hS.edges P mem).1 (hS.edges P mem).2

theorem Registered.seamEdges_sorted {S : System} (hS : Registered S) {j : ℕ} {seam : Seam}
    (hs : S.seams[j]? = some seam) : seam.edges.Pairwise (· < ·) := by
  obtain ⟨order, hi⟩ := hS.seamEndpoints j seam hs
  have lo := order.trans hi
  rw [hS.seamEdges j seam _ _ hs (List.getElem?_eq_getElem lo) (List.getElem?_eq_getElem hi)]
  exact (hS.edges _ (List.getElem_mem lo)).1.filter _

theorem Registered.traceEdges_sorted {S : System} (hS : Registered S) {p : ℕ} {P : Patch}
    (hP : S.patches[p]? = some P) : P.traceEdges.Pairwise (· < ·) := by
  rw [hS.traceEdges p P hP]
  exact (hS.edges P (List.mem_of_getElem? hP)).1.filter _

theorem Registered.traceWidth {S : System} (hS : Registered S) {p : ℕ} {P : Patch}
    (hP : S.patches[p]? = some P) : P.traceEdges.length ≤ 64 := by
  rw [hS.traceEdges p P hP]
  exact (List.length_filter_le _ _).trans (hS.width (List.mem_of_getElem? hP))

theorem Registered.shaped {S : System} (hS : Registered S) : Shaped S where
  gram P mem := (hS.gram P mem).2.2
  work P mem := ⟨(hS.work P mem).2.1,
    by rw [(hS.work P mem).2.2, (hS.work P mem).1]⟩
  trace P mem := by
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp mem
    exact ⟨(hS.trace P mem).2.1,
      by rw [(hS.trace P mem).2.2, (hS.trace P mem).1], hS.traceWidth hp⟩
  width P mem := (hS.gram P mem).2.1.trans ((hS.width mem).trans (by decide))

/-- Each decoded moment is a moment word. -/
theorem Registered.momentWord {S : System} (hS : Registered S) {w : Rational}
    (hw : w ∈ S.target.val) : MomentWord w := by
  obtain ⟨d, hd, hd', all⟩ := hS.target.2
  obtain ⟨n, run⟩ := all w hw
  exact ⟨n, d, hd, hd', run⟩

/-- The decoded moments fit the 64-slot `target` buffer. -/
theorem target_fits {S : System} (hS : Registered S) : S.target.length ≤ 64 := hS.target.1

/-! ### The composed checker -/

def toUsize (n : ℕ) : Result Usize :=
  if h : n ≤ UScalar.cMax .Usize then ok (Usize.ofNat n h) else fail .integerOverflow

/-- `row_action`. -/
def rowAction (m : Table) (r : ℕ) (x : Slice Rational) : Checked Rational :=
  checked_dot (m.row r) 0#usize 1#usize x

/-- `column_action`. -/
def columnAction (m : Table) (c : ℕ) (x : Slice Rational) : Checked Rational := do
  let offset ← toUsize c
  let stride ← toUsize m.columns
  checked_dot m.entries offset stride x

/-- The trace row action of patch `p` at edge `e`; a missing row panics as `expect` does. -/
def traceAt (S : System) (fields : List (Slice Rational)) (p e : ℕ) : Checked Rational :=
  bindC (lookupC S.patches p) fun P =>
  bindC (lookupC fields p) fun u =>
  match P.traceEdges.idxOf? e with
  | none => fail .panic
  | some row => rowAction P.trace row u

/-- The trace scan, on the primal path only since `af728c9`. -/
def traceAgreement (S : System) (fields : List (Slice Rational)) : Checked Bool :=
  allC (fun j => bindC (lookupC S.seams j) fun seam =>
    allC (fun e =>
      bindC (traceAt S fields seam.lower e) fun l =>
      bindC (traceAt S fields seam.higher e) fun r =>
      liftC (l.same r)) seam.edges) (List.range S.seams.length)

/-- `reaction_at`: a lookup miss is zero, a present edge reads the decoded reaction. -/
def reactionAt (S : System) (reactions : List (Slice Rational)) (s e : ℕ) : Checked Rational :=
  match S.seams[s]? with
  | none => ret Rational.ZERO
  | some seam =>
    match seam.edges.idxOf? e with
    | none => ret Rational.ZERO
    | some i => bindC (lookupC reactions s) fun r => lookupC r.val i

/-- `reaction_sum`: start at the first listed reaction and add the rest in seam order. -/
def reactionSum (S : System) (reactions : List (Slice Rational)) (seams : List ℕ) (e : ℕ) :
    Checked Rational :=
  match seams with
  | [] => ret Rational.ZERO
  | first :: rest =>
    bindC (reactionAt S reactions first e) fun r0 =>
    carryC (fun acc s => bindC (reactionAt S reactions s e) fun r => acc.add r) r0 rest

/-- The lower-end sum minus the higher-end sum, using one subtraction. -/
def forceAt (S : System) (reactions : List (Slice Rational)) (p e : ℕ) : Checked Rational :=
  bindC (reactionSum S reactions (lowerSeams S p) e) fun lower =>
  bindC (reactionSum S reactions (higherSeams S p) e) fun higher =>
  lower.sub higher

private theorem sixty_four : 64 ≤ Usize.max := by
  have h := (show 64 ≤ UScalar.cMax .Usize by decide).trans (UScalar.cMax_le_rMax .Usize)
  simpa [UScalar.rMax, Usize.rMax, Usize.max, Usize.numBits] using h

/-- The force buffer: `zip` with 64 slots, then the slice `..trace_edges.len()`. -/
def forceVector (S : System) (reactions : List (Slice Rational)) (p : ℕ) (P : Patch) :
    Checked (Slice Rational) :=
  bindC (carryC (fun acc e => bindC (forceAt S reactions p e) fun f => ret (acc ++ [f])) []
      (P.traceEdges.take 64)) fun words =>
  if h : words.length ≤ 64 ∧ P.traceEdges.length ≤ 64 then ret ⟨words, h.1.trans sixty_four⟩
  else fail .arrayOutOfBounds

/-- One column of `Trial::equilibrium`: row action, work column, trace column, balance. -/
def columnCheck (P : Patch) (u y force : Slice Rational) (c : ℕ) : Checked Bool :=
  bindC (rowAction P.gram c u) fun action =>
  bindC (columnAction P.work c y) fun work =>
  bindC (columnAction P.trace c force) fun reaction =>
  balanced_column action work reaction

/-- `Trial::equilibrium`: every column in order. -/
def equilibrium (P : Patch) (u y force : Slice Rational) : Checked Bool :=
  allC (columnCheck P u y force) (List.range u.length)

/-- One patch of the `adjoint` loop: lookups, the force vector, then `Trial::equilibrium`. -/
def patchStage (S : System) (fields : List (Slice Rational)) (y : Slice Rational)
    (reactions : List (Slice Rational)) (p : ℕ) : Checked Bool :=
  bindC (lookupC S.patches p) fun P =>
  bindC (lookupC fields p) fun u =>
  bindC (forceVector S reactions p P) fun force =>
  equilibrium P u y force

/-- The per-patch loop of `adjoint`. -/
def equilibria (S : System) (fields : List (Slice Rational)) (y : Slice Rational)
    (reactions : List (Slice Rational)) : Checked Bool :=
  allC (patchStage S fields y reactions) (List.range fields.length)

/-- `total_energy`. -/
def totalEnergy (S : System) (fields : List (Slice Rational)) : Checked Rational :=
  carryC (fun total (b : Patch × Slice Rational) => energy_from total b.1.gram.entries b.2)
    Rational.ZERO (S.patches.zip fields)

/-- The shape checks of `witness::decode` and `decode_rows`, before verdict arithmetic. -/
def witnessShapes (S : System) (fields : List (Slice Rational)) (y : Slice Rational)
    (reactions : List (Slice Rational)) : Bool :=
  fields.length == S.patches.length &&
    (S.patches.zip fields).all (fun b => b.2.length == b.1.gram.columns) &&
    y.length == S.target.length && reactions.length == S.seams.length &&
    (S.seams.zip reactions).all (fun b => b.2.length == b.1.edges.length)

/-- The tail of `adjoint`: `total_energy`, the pairing, the threshold `budget * energy`, and
`strict_point`. -/
def adjointTail (S : System) (budget : Rational) (fields : List (Slice Rational))
    (y : Slice Rational) : Checked Bool :=
  bindC (totalEnergy S fields) fun energy =>
  bindC (checked_dot S.target 0#usize 1#usize y) fun pairing =>
  bindC (budget.mul energy) fun threshold =>
  pairing.strict_point threshold

/-- The adjoint's semantic stages after decoding: shapes, equilibria, then the strict comparison. -/
def adjointStages (S : System) (budget : Rational) (fields : List (Slice Rational))
    (y : Slice Rational) (reactions : List (Slice Rational)) : Checked Bool :=
  if witnessShapes S fields y reactions then
    thenC (equilibria S fields y reactions) fun _ => adjointTail S budget fields y
  else ret false

/-- The field shape checks on the primal path. -/
def primalShapes (S : System) (fields : List (Slice Rational)) : Bool :=
  fields.length == S.patches.length &&
    (S.patches.zip fields).all (fun b => b.2.length == b.1.gram.columns)

/-- One moment row of `primal`: the work row actions carried over the patches from `ZERO`,
then `same` against the decoded moment. -/
def workRow (S : System) (fields : List (Slice Rational)) (row : ℕ) : Checked Bool :=
  bindC (carryC (fun total (b : Patch × Slice Rational) =>
    bindC (rowAction b.1.work row b.2) fun w => total.add w) Rational.ZERO
      (S.patches.zip fields)) fun total =>
  bindC (lookupC S.target.val row) fun m => liftC (total.same m)

/-- The work stage of `primal`: every moment row in order. -/
def workStage (S : System) (fields : List (Slice Rational)) : Checked Bool :=
  allC (workRow S fields) (List.range S.target.length)

/-- The tail of `primal`: `total_energy` against the budget by `at_most`. -/
def primalTail (S : System) (budget : Rational) (fields : List (Slice Rational)) : Checked Bool :=
  bindC (totalEnergy S fields) fun energy => energy.at_most budget

/-- The primal's semantic stages after decoding: shapes, trace agreement, work agreement,
then energy at most the budget. -/
def primalStages (S : System) (budget : Rational) (fields : List (Slice Rational)) :
    Checked Bool :=
  if primalShapes S fields then
    thenC (traceAgreement S fields) fun _ =>
    thenC (workStage S fields) fun _ => primalTail S budget fields
  else ret false

/-! ### Exact premises -/

def reactionExact (S : System) (reactions : List (Slice Rational)) (s e : ℕ) : ℚ :=
  match S.seams[s]? with
  | none => 0
  | some seam =>
    match seam.edges.idxOf? e with
    | none => 0
    | some i => match reactions[s]? with
      | none => 0
      | some r => entry r i

/-- Signed reaction on patch `p` at edge `e`: lower-end seams minus higher-end seams. -/
def forceExact (S : System) (reactions : List (Slice Rational)) (p e : ℕ) : ℚ :=
  ((lowerSeams S p).map fun s => reactionExact S reactions s e).sum -
    ((higherSeams S p).map fun s => reactionExact S reactions s e).sum

def traceExact (P : Patch) (u : Slice Rational) (e : ℕ) : ℚ :=
  match P.traceEdges.idxOf? e with
  | none => 0
  | some row => dotValue (P.trace.row row) 0 1 u

def energyExact (S : System) (fields : List (Slice Rational)) : ℚ :=
  ((S.patches.zip fields).map fun b => energyValue b.1.gram.entries b.2).sum

/-- Both endpoints of a seam have the same exact trace at edge `e`. -/
def EdgeAgrees (S : System) (fields : List (Slice Rational)) (seam : Seam) (e : ℕ) :
    Prop :=
  ∀ P Q u v, S.patches[seam.lower]? = some P → S.patches[seam.higher]? = some Q →
    fields[seam.lower]? = some u → fields[seam.higher]? = some v → traceExact P u e = traceExact Q v e

def SeamAgrees (S : System) (fields : List (Slice Rational)) (j : ℕ) : Prop :=
  ∀ seam, S.seams[j]? = some seam → ∀ e ∈ seam.edges, EdgeAgrees S fields seam e

/-- Exact column equilibrium: Gram action equals work plus the signed reaction sum. -/
def ColumnBalances (S : System) (reactions : List (Slice Rational)) (y : Slice Rational)
    (p : ℕ) (P : Patch) (u : Slice Rational) (c : ℕ) : Prop :=
  dotValue (P.gram.row c) 0 1 u = dotValue P.work.entries c P.work.columns y +
    ∑ i ∈ Finset.range P.traceEdges.length,
      entry P.trace.entries (c + i * P.trace.columns) *
        forceExact S reactions p (P.traceEdges.getD i 0)

def PatchBalances (S : System) (fields : List (Slice Rational)) (y : Slice Rational)
    (reactions : List (Slice Rational)) (p : ℕ) : Prop :=
  ∀ P u, S.patches[p]? = some P → fields[p]? = some u → ∀ c < u.length,
    ColumnBalances S reactions y p P u c

/-- The exact-rational exclusion premises of the adjoint: balance on every patch and the
strict inequality. No trace agreement: since `af728c9` the adjoint does not compare traces,
and exclusion rests on balance (`WhitneyPatchGraphSoundness.Balanced.excludes`). -/
structure Excludes (S : System) (budget : Rational) (fields : List (Slice Rational))
    (y : Slice Rational) (reactions : List (Slice Rational)) : Prop where
  balance : ∀ p, PatchBalances S fields y reactions p
  strict : value budget * energyExact S fields < dotValue S.target 0 1 y ^ 2

/-! ### Refinement of each step -/

private theorem bindC_ret {α β : Type} (a : α) (f : α → Checked β) : bindC (ret a) f = f a := by
  simp [bindC, ret]

private theorem lookupC_some {α : Type} {xs : List α} {i : ℕ} {a : α} (h : xs[i]? = some a) :
    lookupC xs i = ret a := by
  simp [lookupC, h]

private theorem holds_lookupC {α : Type} (xs : List α) (i : ℕ) :
    Holds (fun a => xs[i]? = some a) (lookupC xs i) := by
  intro a ha
  unfold lookupC at ha
  cases h : xs[i]? with
  | none => rw [h] at ha; cases ha
  | some b =>
    rw [h] at ha
    simp only [ret, Result.ok.injEq, Option.some.injEq] at ha
    rw [ha]

private theorem zero_abs : Abs Rational.ZERO 0 :=
  ⟨by norm_num [Valid, Rational.ZERO], by norm_num [value, Rational.ZERO]⟩

theorem row_length {m : Table} {r : ℕ} (h : (r + 1) * m.columns ≤ m.entries.length) :
    (m.row r).length = m.columns := by
  change ((m.entries.val.drop (r * m.columns)).take m.columns).length = m.columns
  simp only [List.length_take, List.length_drop]
  have : m.entries.length = m.entries.val.length := rfl
  rw [Nat.succ_mul] at h
  omega

theorem rowAction_refines {m : Table} {r : ℕ} {x : Slice Rational}
    (hx : x.length ≤ (m.row r).length) :
    Refines Abs (rowAction m r x) (dotValue (m.row r) 0 1 x) := by
  intro w run
  have addresses : ∀ i < x.length,
      (0#usize : Usize).val + i * (1#usize : Usize).val < (m.row r).length := by
    intro i hi
    rw [show (0#usize : Usize).val = 0 by rfl, show (1#usize : Usize).val = 1 by rfl]
    omega
  exact checked_dot_sound _ _ _ _ addresses run

theorem columnAction_refines {m : Table} {c : ℕ} {x : Slice Rational} (hc : c < m.columns)
    (hw : m.columns ≤ UScalar.cMax .Usize) (hlen : m.entries.length = x.length * m.columns) :
    Refines Abs (columnAction m c x) (dotValue m.entries c m.columns x) := by
  intro w run
  have hc' : c ≤ UScalar.cMax .Usize := by omega
  have e1 : toUsize c = ok (Usize.ofNat c hc') := by simp [toUsize, hc']
  have e2 : toUsize m.columns = ok (Usize.ofNat m.columns hw) := by simp [toUsize, hw]
  have v1 : (Usize.ofNat c hc').val = c := UScalar.ofNatCore_val_eq _
  have v2 : (Usize.ofNat m.columns hw).val = m.columns := UScalar.ofNatCore_val_eq _
  simp only [columnAction, e1, e2, bind_tc_ok] at run
  have addresses : ∀ i < x.length, (Usize.ofNat c hc').val + i * (Usize.ofNat m.columns hw).val <
      m.entries.length := by
    intro i hi
    have : (i + 1) * m.columns ≤ x.length * m.columns := Nat.mul_le_mul_right _ hi
    rw [v1, v2, hlen]
    rw [Nat.succ_mul] at this
    omega
  have := checked_dot_sound _ _ _ _ addresses run
  rw [v1, v2] at this
  exact this

theorem traceAt_refines {S : System} (hS : Shaped S) (fields : List (Slice Rational))
    {p e : ℕ} {P : Patch} {u : Slice Rational} (hP : S.patches[p]? = some P)
    (hu : fields[p]? = some u) (shape : u.length = P.gram.columns) :
    Refines Abs (traceAt S fields p e) (traceExact P u e) := by
  unfold traceAt traceExact
  rw [lookupC_some hP, bindC_ret, lookupC_some hu, bindC_ret]
  cases hrow : P.traceEdges.idxOf? e with
  | none => exact holds_fail _
  | some row =>
    apply rowAction_refines
    obtain ⟨tc, tl, -⟩ := hS.trace P (List.mem_of_getElem? hP)
    obtain ⟨rlt, -⟩ := List.idxOf?_eq_some_iff.mp hrow
    have : (row + 1) * P.trace.columns ≤ P.trace.entries.length := by
      rw [tl]
      exact Nat.mul_le_mul_right _ rlt
    rw [row_length this]
    omega

theorem reactionAt_refines (S : System) {reactions : List (Slice Rational)}
    (decoded : ∀ r ∈ reactions, ∀ w ∈ r.val, Valid w) (s e : ℕ) :
    Refines Abs (reactionAt S reactions s e) (reactionExact S reactions s e) := by
  unfold reactionAt reactionExact
  cases hs : S.seams[s]? with
  | none => exact refines_ret zero_abs
  | some seam =>
    simp only
    cases hi : seam.edges.idxOf? e with
    | none => exact refines_ret zero_abs
    | some i =>
      simp only
      cases hr : reactions[s]? with
      | none => rw [lookupC]; simp only [hr]; exact holds_fail _
      | some r =>
        rw [lookupC_some hr, bindC_ret]
        intro w run
        unfold lookupC at run
        by_cases hlt : i < r.val.length
        · rw [List.getElem?_eq_getElem hlt] at run
          simp only [ret, Result.ok.injEq, Option.some.injEq] at run
          subst run
          refine ⟨decoded r (List.mem_of_getElem? hr) _ (List.getElem_mem hlt), ?_⟩
          simp [entry, List.getElem?_eq_getElem hlt]
        · rw [List.getElem?_eq_none (by omega)] at run
          cases run

theorem reactionSum_refines (S : System) {reactions : List (Slice Rational)}
    (decoded : ∀ r ∈ reactions, ∀ w ∈ r.val, Valid w) (seams : List ℕ) (e : ℕ) :
    Refines Abs (reactionSum S reactions seams e)
      ((seams.map fun s => reactionExact S reactions s e).sum) := by
  unfold reactionSum
  cases seams with
  | nil => exact refines_ret (by simpa using zero_abs)
  | cons first rest =>
    refine refines_bindC (reactionAt_refines S decoded first e) fun r0 h0 => ?_
    have h := refines_carryC_sum (R := Abs) (h := fun s => reactionExact S reactions s e) rest
      (fun s _ acc v hacc => refines_bindC (reactionAt_refines S decoded s e) fun r hr w run =>
        by
          obtain ⟨vw, ew⟩ := add_sound hacc.1 hr.1 run
          exact ⟨vw, by rw [ew, hacc.2, hr.2]⟩) h0
    simpa only [List.map_cons, List.sum_cons] using h

theorem forceAt_refines (S : System) {reactions : List (Slice Rational)}
    (decoded : ∀ r ∈ reactions, ∀ w ∈ r.val, Valid w) (p e : ℕ) :
    Refines Abs (forceAt S reactions p e) (forceExact S reactions p e) := by
  unfold forceAt forceExact
  refine refines_bindC (reactionSum_refines S decoded (lowerSeams S p) e) fun lower hl => ?_
  refine refines_bindC (reactionSum_refines S decoded (higherSeams S p) e) fun higher hh w run => ?_
  obtain ⟨vw, ew⟩ := sub_sound hl.1 hh.1 run
  exact ⟨vw, by rw [ew, hl.2, hh.2]⟩

private theorem foldl_snoc {α β : Type} (f : α → β) :
    ∀ (xs : List α) (acc : List β), xs.foldl (fun q e => q ++ [f e]) acc = acc ++ xs.map f := by
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons x xs ih => intro acc; simp [ih]

theorem forceVector_refines (S : System) {reactions : List (Slice Rational)}
    (decoded : ∀ r ∈ reactions, ∀ w ∈ r.val, Valid w) (p : ℕ) (P : Patch) :
    Holds (fun force : Slice Rational => force.length = P.traceEdges.length ∧
      ∀ i < P.traceEdges.length, Valid (force.val[i]?.getD Rational.ZERO) ∧
        entry force i = forceExact S reactions p (P.traceEdges.getD i 0))
      (forceVector S reactions p P) := by
  unfold forceVector
  have carry := refines_carryC (R := List.Forall₂ Abs)
    (g := fun q e => q ++ [forceExact S reactions p e]) (P.traceEdges.take 64)
    (fun e _ acc q hacc => refines_bindC (forceAt_refines S decoded p e) fun f hf =>
      refines_ret (List.rel_append hacc (List.Forall₂.cons hf List.Forall₂.nil))) [] []
    List.Forall₂.nil
  refine holds_bindC carry fun words hw => ?_
  rw [foldl_snoc, List.nil_append] at hw
  by_cases h : words.length ≤ 64 ∧ P.traceEdges.length ≤ 64
  · rw [dif_pos h]
    apply holds_ret
    have take : P.traceEdges.take 64 = P.traceEdges := List.take_of_length_le h.2
    rw [take] at hw
    have len := hw.length_eq
    simp only [List.length_map] at len
    refine ⟨len, fun i hi => ?_⟩
    have hiw : i < words.length := by omega
    have pair := (List.forall₂_iff_get.mp hw).2 i hiw (by simpa using hi)
    simp only [List.get_eq_getElem, List.getElem_map] at pair
    have get : (⟨words, h.1.trans sixty_four⟩ : Slice Rational).val[i]? = some words[i] :=
      List.getElem?_eq_getElem hiw
    refine ⟨by rw [get]; exact pair.1, ?_⟩
    unfold entry
    rw [get, Option.getD_some, pair.2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some]
  · rw [dif_neg h]
    exact holds_fail _

/-! ### R2: acceptance gives the exact premises -/

private theorem thenC_true {c₁ : Checked Bool} {c₂ : Unit → Checked Bool}
    (h : thenC c₁ c₂ = ok (some true)) : c₁ = ok (some true) ∧ c₂ () = ok (some true) := by
  obtain ⟨b, r₁, r₂⟩ := bindC_ok h
  cases b with
  | false => simp [ret] at r₂
  | true => exact ⟨r₁, by simpa using r₂⟩

private theorem lookupC_ok {α : Type} {xs : List α} {i : ℕ} {a : α}
    (h : lookupC xs i = ok (some a)) : xs[i]? = some a :=
  holds_lookupC xs i a h

/-- Field shapes in index form, as `witnessShapes` checks them in zipped form. -/
def FieldShapes (S : System) (fields : List (Slice Rational)) : Prop :=
  ∀ (p : ℕ) (P : Patch) (u : Slice Rational), S.patches[p]? = some P → fields[p]? = some u →
    u.length = P.gram.columns

private theorem mem_range_of_get {α : Type} {xs : List α} {i : ℕ} {a : α}
    (h : xs[i]? = some a) : i ∈ List.range xs.length :=
  List.mem_range.mpr (List.getElem?_eq_some_iff.mp h).1

theorem traceAgreement_sound {S : System} (hS : Shaped S) {fields : List (Slice Rational)}
    (shape : FieldShapes S fields) (run : traceAgreement S fields = ok (some true)) :
    ∀ j, SeamAgrees S fields j := by
  have all : ∀ j ∈ List.range S.seams.length, SeamAgrees S fields j := by
    refine accepted (sound_allC _ ?_) run
    intro j _ b runj t seam hs
    subst t
    obtain ⟨seam', hl, rest⟩ := bindC_ok runj
    rw [lookupC_ok hl] at hs
    cases hs
    refine accepted (sound_allC _ ?_) rest
    intro e _ b rune t P Q u v hP hQ hu hv
    subst t
    obtain ⟨l, rl, rest⟩ := bindC_ok rune
    obtain ⟨r, rr, cmp⟩ := bindC_ok rest
    have al := traceAt_refines hS fields hP hu (shape _ _ _ hP hu) l rl
    have ar := traceAt_refines hS fields hQ hv (shape _ _ _ hQ hv) r rr
    cases hc : l.same r with
    | fail _ => simp [liftC, hc] at cmp
    | div => simp [liftC, hc] at cmp
    | ok c =>
      have : c = true := by simpa [liftC, hc] using cmp
      subst this
      rw [← al.2, ← ar.2]
      exact EllipsoidCurlVerifiedChecks.same_sound hc
  intro j seam hs
  exact all j (mem_range_of_get hs) seam hs

/-- The trace column against the checked force words is the exact signed reaction sum. -/
private theorem force_column {S : System} {reactions : List (Slice Rational)} {p : ℕ} {P : Patch}
    {force : Slice Rational} (c : ℕ) (hf : force.length = P.traceEdges.length ∧
      ∀ i < P.traceEdges.length, Valid (force.val[i]?.getD Rational.ZERO) ∧
        entry force i = forceExact S reactions p (P.traceEdges.getD i 0)) :
    dotValue P.trace.entries c P.trace.columns force =
      ∑ i ∈ Finset.range P.traceEdges.length,
        entry P.trace.entries (c + i * P.trace.columns) *
          forceExact S reactions p (P.traceEdges.getD i 0) := by
  unfold dotValue
  rw [hf.1]
  exact Finset.sum_congr rfl fun i hi => by rw [(hf.2 i (Finset.mem_range.mp hi)).2]

theorem equilibria_sound {S : System} (hS : Shaped S) {fields : List (Slice Rational)}
    {y : Slice Rational} {reactions : List (Slice Rational)}
    (decoded : ∀ r ∈ reactions, ∀ w ∈ r.val, Valid w) (shape : FieldShapes S fields)
    (hy : y.length = S.target.length) (run : equilibria S fields y reactions = ok (some true)) :
    ∀ p, PatchBalances S fields y reactions p := by
  have all : ∀ p ∈ List.range fields.length, PatchBalances S fields y reactions p := by
    refine accepted (sound_allC _ ?_) run
    intro p _ b runp t P u hP hu
    subst t
    obtain ⟨P', lP, rest⟩ := bindC_ok runp
    rw [lookupC_ok lP] at hP
    cases hP
    obtain ⟨u', lu, rest⟩ := bindC_ok rest
    rw [lookupC_ok lu] at hu
    cases hu
    obtain ⟨force, rf, eq⟩ := bindC_ok rest
    have hf := forceVector_refines S decoded p P force rf
    have mem := List.mem_of_getElem? (lookupC_ok lP)
    have width := shape _ _ _ (lookupC_ok lP) (lookupC_ok lu)
    obtain ⟨wc, wl⟩ := hS.work P mem
    obtain ⟨tc, tl, -⟩ := hS.trace P mem
    have gl := hS.gram P mem
    have hw := hS.width P mem
    have cols : ∀ c ∈ List.range u.length, ColumnBalances S reactions y p P u c := by
      refine accepted (sound_allC _ ?_) eq
      intro c hc b runc t
      subst t
      have hc := List.mem_range.mp hc
      obtain ⟨action, ra, rest⟩ := bindC_ok runc
      obtain ⟨work, rw', rest⟩ := bindC_ok rest
      obtain ⟨reaction, rr, bal⟩ := bindC_ok rest
      have aa := rowAction_refines (m := P.gram) (r := c) (x := u) (by
        rw [row_length (by rw [gl]; exact Nat.mul_le_mul_right _ (by omega))]
        omega) action ra
      have aw := columnAction_refines (m := P.work) (c := c) (x := y) (by omega)
        (by omega) (by rw [wl, hy]) work rw'
      have ar := columnAction_refines (m := P.trace) (c := c) (x := force) (by omega)
        (by omega) (by rw [tl, hf.1]) reaction rr
      have eqn := balanced_column_sound aw.1 ar.1 bal
      unfold ColumnBalances
      rw [← aa.2, ← aw.2, eqn, ar.2, force_column c hf]
    intro c hc
    exact cols c (List.mem_range.mpr hc)
  intro p P u hP hu
  exact all p (mem_range_of_get hu) P u hP hu

theorem totalEnergy_refines {S : System} (hS : Shaped S) {fields : List (Slice Rational)}
    (shape : ∀ b ∈ S.patches.zip fields, b.2.length = b.1.gram.columns) :
    Refines Abs (totalEnergy S fields) (energyExact S fields) := by
  have h := refines_carryC_sum (R := Abs) (h := fun b => energyValue b.1.gram.entries b.2)
    (S.patches.zip fields) (fun b hb t v ht out run => by
      have sq : b.1.gram.entries.length = b.2.length * b.2.length := by
        rw [hS.gram b.1 (List.of_mem_zip hb).1, shape b hb]
      obtain ⟨vo, eo⟩ := energy_from_sound t b.1.gram.entries b.2 ht.1 sq run
      exact ⟨vo, by rw [eo, ht.2]⟩) zero_abs
  unfold totalEnergy energyExact
  simpa only [zero_add] using h

/-- Acceptance by the model gives the exact premises, from table shapes and valid reactions
only. `adjointStages_sound` discharges both from `Registered` and `Decoded`. -/
theorem adjoint_sound_shaped {S : System} (hS : Shaped S) {budget : Rational}
    {fields : List (Slice Rational)} {y : Slice Rational} {reactions : List (Slice Rational)}
    (decoded : ∀ r ∈ reactions, ∀ w ∈ r.val, Valid w)
    (run : adjointStages S budget fields y reactions = ok (some true)) :
    Excludes S budget fields y reactions := by
  unfold adjointStages at run
  split at run
  case isFalse => simp [ret] at run
  case isTrue shapes =>
  simp only [witnessShapes, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at shapes
  obtain ⟨⟨⟨⟨-, fs⟩, hy⟩, -⟩, -⟩ := shapes
  have shape : FieldShapes S fields := fun p P u hP hu =>
    fs (P, u) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hP, hu⟩))
  obtain ⟨re, rest⟩ := thenC_true run
  obtain ⟨energy, ren, rest⟩ := bindC_ok rest
  obtain ⟨pairing, rp, rest⟩ := bindC_ok rest
  obtain ⟨threshold, rth, rs⟩ := bindC_ok rest
  have ae := totalEnergy_refines hS fs energy ren
  have addresses : ∀ i < y.length,
      (0#usize : Usize).val + i * (1#usize : Usize).val < S.target.length := by
    intro i hi
    rw [show (0#usize : Usize).val = 0 by rfl, show (1#usize : Usize).val = 1 by rfl]
    omega
  have ap := checked_dot_sound S.target 0#usize 1#usize y addresses rp
  have ath := mul_sound rth
  have strict := EllipsoidCurlVerifiedChecks.strict_point_sound ath.1 rs
  refine ⟨equilibria_sound hS decoded shape hy re, ?_⟩
  rw [← ae.2]
  rw [ath.2, ap.2] at strict
  exact strict

/-! ### Agreement with the Rust lookups and buffers -/

/-- The contract of Rust `slice::binary_search`, with `Ok i` as `some i` and `Err _` as
`none`: a returned index holds the key, and `Err` means the key is absent. -/
def BinarySearch (xs : List ℕ) (e : ℕ) (r : Option ℕ) : Prop :=
  (∀ i, r = some i → xs[i]? = some e) ∧ (r = none → e ∉ xs)

/-- On a strictly increasing list every result meeting the `binary_search` contract is
`idxOf?`. -/
theorem idxOf?_eq_binarySearch {xs : List ℕ} (sorted : xs.Pairwise (· < ·)) {e : ℕ}
    {r : Option ℕ} (h : BinarySearch xs e r) : r = xs.idxOf? e := by
  cases r with
  | none => exact (List.idxOf?_eq_none_iff.mpr (h.2 rfl)).symm
  | some i =>
    have hi := h.1 i rfl
    obtain ⟨lt, get⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp
      (List.isSome_idxOf?.mpr (List.mem_of_getElem? hi))
    obtain ⟨jlt, jget, -⟩ := List.idxOf?_eq_some_iff.mp hj
    have nd : xs.Nodup := sorted.imp (fun hlt => ne_of_lt hlt)
    have : i = j := (nd.getElem_inj_iff).mp (get.trans jget.symm)
    rw [hj, this]

/-- `idxOf?` itself meets the contract, so it is a correct model of `binary_search`. -/
theorem binarySearch_idxOf? (xs : List ℕ) (e : ℕ) : BinarySearch xs e (xs.idxOf? e) := by
  refine ⟨fun i hi => ?_, fun hn => List.idxOf?_eq_none_iff.mp hn⟩
  obtain ⟨lt, get, -⟩ := List.idxOf?_eq_some_iff.mp hi
  exact List.getElem?_eq_some_iff.mpr ⟨lt, get⟩

/-- On registered tables both patches of a seam carry each seam edge in their trace, so the
model's counterpart of `expect("seam is in patch trace")` in `check_trace` is never taken. -/
theorem trace_rows_present {S : System} (hS : Registered S) {j : ℕ} {seam : Seam} {P Q : Patch}
    (hs : S.seams[j]? = some seam) (hP : S.patches[seam.lower]? = some P)
    (hQ : S.patches[seam.higher]? = some Q) {e : ℕ} (he : e ∈ seam.edges) :
    (P.traceEdges.idxOf? e).isSome ∧ (Q.traceEdges.idxOf? e).isSome := by
  have he' := he
  rw [hS.seamEdges j seam P Q hs hP hQ] at he'
  obtain ⟨eP, eQ⟩ := List.mem_filter.mp he'
  have onSeam : (seamEdgesAt S j).contains e = true := by
    simp [seamEdgesAt, hs, he]
  obtain ⟨jlt, get⟩ := List.getElem?_eq_some_iff.mp hs
  have lower : j ∈ lowerSeams S seam.lower := by
    simp [lowerSeams, List.mem_filter, List.mem_range, jlt, get]
  have higher : j ∈ higherSeams S seam.higher := by
    simp [higherSeams, List.mem_filter, List.mem_range, jlt, get]
  simp only [List.isSome_idxOf?]
  constructor
  · rw [hS.traceEdges _ P hP]
    exact List.mem_filter.mpr ⟨eP, List.any_eq_true.mpr
      ⟨j, List.mem_append_left _ lower, onSeam⟩⟩
  · rw [hS.traceEdges _ Q hQ]
    exact List.mem_filter.mpr ⟨by simpa using eQ, List.any_eq_true.mpr
      ⟨j, List.mem_append_right _ higher, onSeam⟩⟩

private theorem foldl_count {α : Type} : ∀ (xs : List α) (k : ℕ),
    xs.foldl (fun n _ => n + 1) k = k + xs.length := by
  intro xs
  induction xs with
  | nil => intro k; simp
  | cons x xs ih => intro k; simp [ih]; omega

/-- No slice past the 64-slot force buffer: on registered tables the guard of `forceVector`
holds for every word list the force loop returns. -/
theorem forceVector_guard {S : System} (hS : Registered S) {p : ℕ} {P : Patch}
    (hP : S.patches[p]? = some P) (reactions : List (Slice Rational)) :
    Holds (fun words : List Rational => words.length ≤ 64 ∧ P.traceEdges.length ≤ 64)
      (carryC (fun acc e => bindC (forceAt S reactions p e) fun f => ret (acc ++ [f])) []
        (P.traceEdges.take 64)) := by
  have h := refines_carryC (R := fun (acc : List Rational) (n : ℕ) => acc.length = n)
    (step := fun acc e => bindC (forceAt S reactions p e) fun f => ret (acc ++ [f]))
    (g := fun n _ => n + 1) (P.traceEdges.take 64)
    (fun e _ acc n hacc => holds_bindC (holds_mono (c := forceAt S reactions p e)
      (P := fun _ => True) (fun _ _ => trivial) fun _ _ => trivial) fun f _ =>
        holds_ret (by simp [hacc])) [] 0 rfl
  refine holds_mono h fun words hw => ⟨?_, hS.traceWidth hP⟩
  change words.length = _ at hw
  rw [hw, foldl_count, zero_add, List.length_take]
  omega

/-! ### Lowest terms through the model -/

private theorem mem_row {m : Table} {r : ℕ} {w : Rational} (h : w ∈ (m.row r).val) :
    w ∈ m.entries.val :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem rowAction_normal {m : Table} {r : ℕ} {x : Slice Rational}
    (vm : ∀ w ∈ m.entries.val, Valid w) (vx : ∀ w ∈ x.val, Valid w)
    (hx : x.length ≤ (m.row r).length) : Holds Normal (rowAction m r x) := by
  intro w run
  have addresses : ∀ i < x.length,
      (0#usize : Usize).val + i * (1#usize : Usize).val < (m.row r).length := by
    intro i hi
    rw [show (0#usize : Usize).val = 0 by rfl, show (1#usize : Usize).val = 1 by rfl]
    omega
  exact CheckedRefinementOrder.checked_dot_normal _ _ _ _ addresses
    (fun w hw => vm w (mem_row hw)) vx run

theorem columnAction_normal {m : Table} {c : ℕ} {x : Slice Rational} (hc : c < m.columns)
    (hw : m.columns ≤ UScalar.cMax .Usize) (hlen : m.entries.length = x.length * m.columns)
    (vm : ∀ w ∈ m.entries.val, Valid w) (vx : ∀ w ∈ x.val, Valid w) :
    Holds Normal (columnAction m c x) := by
  intro w run
  have hc' : c ≤ UScalar.cMax .Usize := by omega
  have e1 : toUsize c = ok (Usize.ofNat c hc') := by simp [toUsize, hc']
  have e2 : toUsize m.columns = ok (Usize.ofNat m.columns hw) := by simp [toUsize, hw]
  have v1 : (Usize.ofNat c hc').val = c := UScalar.ofNatCore_val_eq _
  have v2 : (Usize.ofNat m.columns hw).val = m.columns := UScalar.ofNatCore_val_eq _
  simp only [columnAction, e1, e2, bind_tc_ok] at run
  have addresses : ∀ i < x.length, (Usize.ofNat c hc').val + i * (Usize.ofNat m.columns hw).val <
      m.entries.length := by
    intro i hi
    have : (i + 1) * m.columns ≤ x.length * m.columns := Nat.mul_le_mul_right _ hi
    rw [v1, v2, hlen]
    rw [Nat.succ_mul] at this
    omega
  exact CheckedRefinementOrder.checked_dot_normal _ _ _ _ addresses vm vx run

private theorem table_valid {S : System} (hS : Registered S) {P : Patch} (mem : P ∈ S.patches) :
    (∀ w ∈ P.work.entries.val, Valid w) ∧ (∀ w ∈ P.trace.entries.val, Valid w) ∧
      ∀ w ∈ P.gram.entries.val, Valid w :=
  ⟨fun w hw => (hS.normal P mem w (by simp [hw])).valid,
    fun w hw => (hS.normal P mem w (by simp [hw])).valid,
    fun w hw => (hS.normal P mem w (by simp [hw])).valid⟩

theorem traceAt_normal {S : System} (hS : Registered S) {fields : List (Slice Rational)}
    (vf : ∀ u ∈ fields, ∀ w ∈ u.val, Valid w) (shape : FieldShapes S fields) (p e : ℕ) :
    Holds Normal (traceAt S fields p e) := by
  unfold traceAt
  refine holds_bindC (holds_lookupC S.patches p) fun P hP => ?_
  refine holds_bindC (holds_lookupC fields p) fun u hu => ?_
  cases hrow : P.traceEdges.idxOf? e with
  | none => exact holds_fail _
  | some row =>
    have mem := List.mem_of_getElem? hP
    obtain ⟨tc, tl, -⟩ := hS.shaped.trace P mem
    obtain ⟨rlt, -⟩ := List.idxOf?_eq_some_iff.mp hrow
    have : (row + 1) * P.trace.columns ≤ P.trace.entries.length := by
      rw [tl]
      exact Nat.mul_le_mul_right _ rlt
    apply rowAction_normal (table_valid hS mem).2.1 (vf u (List.mem_of_getElem? hu))
    rw [row_length this]
    have := shape _ _ _ hP hu
    omega

theorem reactionAt_normal (S : System) {reactions : List (Slice Rational)}
    (decoded : ∀ r ∈ reactions, ∀ w ∈ r.val, WireWord w) (s e : ℕ) :
    Holds Normal (reactionAt S reactions s e) := by
  unfold reactionAt
  cases hs : S.seams[s]? with
  | none => exact holds_ret zero_normal
  | some seam =>
    simp only
    cases hi : seam.edges.idxOf? e with
    | none => exact holds_ret zero_normal
    | some i =>
      simp only
      refine holds_bindC (holds_lookupC reactions s) fun r hr => ?_
      refine holds_mono (refines_lookupC (R := fun w (_ : Unit) => Normal w) (f := fun _ => ())
        (fun k hk => (decoded r (List.mem_of_getElem? hr) _ (List.getElem_mem hk)).normal) i)
        fun _ h => h

private theorem carry_add_normal (S : System) (reactions : List (Slice Rational)) (e : ℕ)
    (hr : ∀ s, Holds Normal (reactionAt S reactions s e)) :
    ∀ (rest : List ℕ) (acc : Rational), Normal acc →
      Holds Normal (carryC (fun acc s => bindC (reactionAt S reactions s e) fun r => acc.add r)
        acc rest) := by
  intro rest
  induction rest with
  | nil => intro acc h; exact holds_ret h
  | cons s rest ih =>
    intro acc h
    exact holds_bindC (holds_bindC (hr s) fun r nr out run => add_normal h nr run) ih

theorem reactionSum_normal (S : System) {reactions : List (Slice Rational)}
    (decoded : ∀ r ∈ reactions, ∀ w ∈ r.val, WireWord w) (seams : List ℕ) (e : ℕ) :
    Holds Normal (reactionSum S reactions seams e) := by
  unfold reactionSum
  cases seams with
  | nil => exact holds_ret zero_normal
  | cons first rest =>
    exact holds_bindC (reactionAt_normal S decoded first e)
      (carry_add_normal S reactions e (fun s => reactionAt_normal S decoded s e) rest)

theorem forceAt_normal (S : System) {reactions : List (Slice Rational)}
    (decoded : ∀ r ∈ reactions, ∀ w ∈ r.val, WireWord w) (p e : ℕ) :
    Holds Normal (forceAt S reactions p e) := by
  unfold forceAt
  refine holds_bindC (reactionSum_normal S decoded (lowerSeams S p) e) fun lower hl => ?_
  exact holds_bindC (reactionSum_normal S decoded (higherSeams S p) e) fun higher _ w run =>
    sub_normal hl run

theorem forceVector_normal (S : System) {reactions : List (Slice Rational)}
    (decoded : ∀ r ∈ reactions, ∀ w ∈ r.val, WireWord w) (p : ℕ) (P : Patch) :
    Holds (fun force : Slice Rational => ∀ w ∈ force.val, Normal w)
      (forceVector S reactions p P) := by
  unfold forceVector
  have carry := refines_carryC (R := fun (acc : List Rational) (_ : Unit) => ∀ w ∈ acc, Normal w)
    (step := fun acc e => bindC (forceAt S reactions p e) fun f => ret (acc ++ [f]))
    (g := fun _ _ => ()) (P.traceEdges.take 64)
    (fun e _ acc _ hacc => holds_bindC (forceAt_normal S decoded p e) fun f nf =>
      holds_ret fun w hw => by
        rcases List.mem_append.mp hw with h | h
        · exact hacc w h
        · simp only [List.mem_singleton] at h; subst h; exact nf) [] () (by simp)
  refine holds_bindC carry fun words hw => ?_
  by_cases h : words.length ≤ 64 ∧ P.traceEdges.length ≤ 64
  · rw [dif_pos h]
    exact holds_ret hw
  · rw [dif_neg h]
    exact holds_fail _

/-! ### R2 and R4' for the model -/

theorem shapes_of {S : System} {fields : List (Slice Rational)} {y : Slice Rational}
    {reactions : List (Slice Rational)} (h : witnessShapes S fields y reactions = true) :
    FieldShapes S fields ∧ (∀ b ∈ S.patches.zip fields, b.2.length = b.1.gram.columns) ∧
      y.length = S.target.length := by
  simp only [witnessShapes, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨-, fs⟩, hy⟩, -⟩, -⟩ := h
  exact ⟨fun p P u hP hu => fs (P, u) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hP, hu⟩)),
    fs, hy⟩

theorem counts_of {S : System} {fields : List (Slice Rational)} {y : Slice Rational}
    {reactions : List (Slice Rational)} (h : witnessShapes S fields y reactions = true) :
    fields.length = S.patches.length ∧ reactions.length = S.seams.length ∧
      ∀ (s : ℕ) (seam : Seam) (r : Slice Rational), S.seams[s]? = some seam → reactions[s]? = some r → r.length = seam.edges.length := by
  simp only [witnessShapes, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨fl, -⟩, -⟩, rl⟩, rs⟩ := h
  exact ⟨fl, rl, fun s seam r hs hr =>
    rs (seam, r) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hs, hr⟩))⟩

private theorem valid_words {xs : List (Slice Rational)} (h : ∀ u ∈ xs, ∀ w ∈ u.val, WireWord w) :
    ∀ u ∈ xs, ∀ w ∈ u.val, Valid w := fun u hu w hw => (h u hu w hw).normal.valid

/-- R2 proved for the model. On registered tables and decoded witness words, acceptance by
`adjointStages` gives the exact rational exclusion premises. This is a statement about the
Lean model, not about `SeamSystem::adjoint`; see the module docstring. -/
theorem adjointStages_sound {S : System} (hS : Registered S) {budget : Rational}
    {fields : List (Slice Rational)} {y : Slice Rational} {reactions : List (Slice Rational)}
    (hd : Decoded fields y reactions budget)
    (run : adjointStages S budget fields y reactions = ok (some true)) :
    Excludes S budget fields y reactions :=
  adjoint_sound_shaped hS.shaped (valid_words hd.reactions) run

theorem traceAgreement_decides {S : System} (hS : Registered S) {fields : List (Slice Rational)}
    (vf : ∀ u ∈ fields, ∀ w ∈ u.val, Valid w) (shape : FieldShapes S fields) :
    Decides (traceAgreement S fields) (∀ j, SeamAgrees S fields j) := by
  have all : Decides (traceAgreement S fields)
      (∀ j ∈ List.range S.seams.length, SeamAgrees S fields j) := by
    unfold traceAgreement
    apply decides_allC
    intro j _ b runj
    obtain ⟨seam, hl, rest⟩ := bindC_ok runj
    have hs := lookupC_ok hl
    have inner : Decides (allC (fun e =>
        bindC (traceAt S fields seam.lower e) fun l =>
        bindC (traceAt S fields seam.higher e) fun r => liftC (l.same r)) seam.edges)
        (∀ e ∈ seam.edges, EdgeAgrees S fields seam e) := by
      apply decides_allC
      intro e _ c rune
      obtain ⟨l, rl, rest⟩ := bindC_ok rune
      obtain ⟨r, rr, cmp⟩ := bindC_ok rest
      have lookups : ∀ {q : ℕ} {w : Rational}, traceAt S fields q e = ok (some w) →
          ∃ P u, S.patches[q]? = some P ∧ fields[q]? = some u := by
        intro q w run
        obtain ⟨P, lP, rest⟩ := bindC_ok run
        obtain ⟨u, lu, -⟩ := bindC_ok rest
        exact ⟨P, u, lookupC_ok lP, lookupC_ok lu⟩
      obtain ⟨P, u, hP, hu⟩ := lookups rl
      obtain ⟨Q, v, hQ, hv⟩ := lookups rr
      have al := traceAt_refines hS.shaped fields hP hu (shape _ _ _ hP hu) l rl
      have ar := traceAt_refines hS.shaped fields hQ hv (shape _ _ _ hQ hv) r rr
      have nl := traceAt_normal hS vf shape _ e l rl
      have nr := traceAt_normal hS vf shape _ e r rr
      have dec : c = true ↔ value l = value r := CheckedRefinementOrder.same_decides nl nr c cmp
      rw [dec, al.2, ar.2]
      constructor
      · intro h P' Q' u' v' hP' hQ' hu' hv'
        rw [hP] at hP'; rw [hQ] at hQ'; rw [hu] at hu'; rw [hv] at hv'
        cases hP'; cases hQ'; cases hu'; cases hv'
        exact h
      · intro h
        exact h P Q u v hP hQ hu hv
    have this : b = true ↔ ∀ e ∈ seam.edges, EdgeAgrees S fields seam e := inner b rest
    rw [this]
    constructor
    · intro h seam' hs'
      rw [hs] at hs'
      cases hs'
      exact h
    · intro h
      exact h seam hs
  refine holds_mono all fun b hb => hb.trans ⟨fun h j => ?_, fun h j _ => h j⟩
  by_cases hj : j < S.seams.length
  · exact h j (List.mem_range.mpr hj)
  · intro seam hs
    exact absurd (List.getElem?_eq_some_iff.mp hs).1 hj

theorem equilibria_decides {S : System} (hS : Registered S) {fields : List (Slice Rational)}
    {y : Slice Rational} {reactions : List (Slice Rational)}
    (vf : ∀ u ∈ fields, ∀ w ∈ u.val, Valid w) (vy : ∀ w ∈ y.val, Valid w)
    (decoded : ∀ r ∈ reactions, ∀ w ∈ r.val, WireWord w) (shape : FieldShapes S fields)
    (hy : y.length = S.target.length) :
    Decides (equilibria S fields y reactions) (∀ p, PatchBalances S fields y reactions p) := by
  have hSh := hS.shaped
  have all : Decides (equilibria S fields y reactions)
      (∀ p ∈ List.range fields.length, PatchBalances S fields y reactions p) := by
    unfold equilibria
    apply decides_allC
    intro p _ b runp
    obtain ⟨P, lP, rest⟩ := bindC_ok runp
    obtain ⟨u, lu, rest⟩ := bindC_ok rest
    obtain ⟨force, rf, eq⟩ := bindC_ok rest
    have hP := lookupC_ok lP
    have hu := lookupC_ok lu
    have hf := forceVector_refines S (valid_words decoded) p P force rf
    have nf := forceVector_normal S decoded p P force rf
    have mem := List.mem_of_getElem? hP
    have width := shape _ _ _ hP hu
    obtain ⟨wc, wl⟩ := hSh.work P mem
    obtain ⟨tc, tl, -⟩ := hSh.trace P mem
    have gl := hSh.gram P mem
    have hw := hSh.width P mem
    obtain ⟨vw, vt, vg⟩ := table_valid hS mem
    have vu := vf u (List.mem_of_getElem? hu)
    have cols : Decides (equilibrium P u y force)
        (∀ c ∈ List.range u.length, ColumnBalances S reactions y p P u c) := by
      unfold equilibrium
      apply decides_allC
      intro c hc b' runc
      have hc := List.mem_range.mp hc
      obtain ⟨action, ra, rest⟩ := bindC_ok runc
      obtain ⟨work, rw', rest⟩ := bindC_ok rest
      obtain ⟨reaction, rr, bal⟩ := bindC_ok rest
      have rowLen : u.length ≤ (P.gram.row c).length := by
        rw [row_length (by rw [gl]; exact Nat.mul_le_mul_right _ (by omega))]
        omega
      have aa := rowAction_refines rowLen action ra
      have na := rowAction_normal vg vu rowLen action ra
      have aw := columnAction_refines (m := P.work) (c := c) (x := y) (by omega)
        (by omega) (by rw [wl, hy]) work rw'
      have nw := columnAction_normal (m := P.work) (c := c) (x := y) (by omega)
        (by omega) (by rw [wl, hy]) vw vy work rw'
      have ar := columnAction_refines (m := P.trace) (c := c) (x := force) (by omega)
        (by omega) (by rw [tl, hf.1]) reaction rr
      have nr := columnAction_normal (m := P.trace) (c := c) (x := force) (by omega)
        (by omega) (by rw [tl, hf.1]) vt (fun w hw => (nf w hw).valid) reaction rr
      have dec : b' = true ↔ value action = value work + value reaction :=
        CheckedRefinementOrder.balanced_decides na nw nr b' bal
      rw [dec]
      unfold ColumnBalances
      rw [← aa.2, ← aw.2, ar.2, force_column c hf]
    have this : b = true ↔ ∀ c ∈ List.range u.length, ColumnBalances S reactions y p P u c :=
      cols b eq
    rw [this]
    constructor
    · intro h P' u' hP' hu' c hc
      rw [hP] at hP'; rw [hu] at hu'
      cases hP'; cases hu'
      exact h c (List.mem_range.mpr hc)
    · intro h c hc
      exact h P u hP hu c (List.mem_range.mp hc)
  refine holds_mono all fun b hb => hb.trans ⟨fun h p => ?_, fun h p _ => h p⟩
  by_cases hp : p < fields.length
  · exact h p (List.mem_range.mpr hp)
  · intro P u _ hu
    exact absurd (List.getElem?_eq_some_iff.mp hu).1 hp

/-- R4' proved for the model. On registered tables and decoded witness words every returned
verdict of `adjointStages` is correct for the shape test and the exclusion premises. A refusal
carries no claim either way. -/
theorem adjointStages_decides {S : System} (hS : Registered S) {budget : Rational}
    {fields : List (Slice Rational)} {y : Slice Rational} {reactions : List (Slice Rational)}
    (hd : Decoded fields y reactions budget) :
    Decides (adjointStages S budget fields y reactions)
      (witnessShapes S fields y reactions = true ∧ Excludes S budget fields y reactions) := by
  unfold adjointStages
  split
  case isFalse h =>
    exact holds_ret (by simp [h])
  case isTrue h =>
  obtain ⟨shape, fs, hy⟩ := shapes_of h
  have vf := valid_words hd.fields
  have vy : ∀ w ∈ y.val, Valid w := fun w hw => (hd.covector w hw).normal.valid
  have tail : Decides (bindC (totalEnergy S fields) fun energy =>
      bindC (checked_dot S.target 0#usize 1#usize y) fun pairing =>
      bindC (budget.mul energy) fun threshold => pairing.strict_point threshold)
      (value budget * energyExact S fields < dotValue S.target 0 1 y ^ 2) := by
    intro b run
    obtain ⟨energy, ren, rest⟩ := bindC_ok run
    obtain ⟨pairing, rp, rest⟩ := bindC_ok rest
    obtain ⟨threshold, rth, rs⟩ := bindC_ok rest
    have ae := totalEnergy_refines hS.shaped fs energy ren
    have addresses : ∀ i < y.length,
        (0#usize : Usize).val + i * (1#usize : Usize).val < S.target.length := by
      intro i hi
      rw [show (0#usize : Usize).val = 0 by rfl, show (1#usize : Usize).val = 1 by rfl]
      omega
    have ap := checked_dot_sound S.target 0#usize 1#usize y addresses rp
    have ath := mul_sound rth
    have dec : b = true ↔ value threshold < value pairing ^ 2 :=
      CheckedRefinementOrder.strict_point_decides ap.1 ath.1 b rs
    rw [dec, ath.2, ap.2, ae.2]
    exact Iff.rfl
  have all := decides_thenC (c₂ := fun _ => adjointTail S budget fields y)
    (equilibria_decides hS vf vy hd.reactions shape hy) fun _ => tail
  refine holds_mono all fun b hb => hb.trans ?_
  exact ⟨fun ⟨e, st⟩ => ⟨h, ⟨e, st⟩⟩, fun ⟨_, ⟨e, st⟩⟩ => ⟨e, st⟩⟩

/-! ### Totality: accept, reject or refuse, and nothing else -/

private theorem get_some {α : Type} {xs : List α} {i : ℕ} (h : i < xs.length) :
    xs[i]? = some xs[i] := List.getElem?_eq_getElem h

theorem rowAction_total {m : Table} {r : ℕ} {x : Slice Rational}
    (vm : ∀ w ∈ m.entries.val, Valid w) (vx : ∀ w ∈ x.val, Valid w)
    (hx : x.length ≤ (m.row r).length) : Total (rowAction m r x) := by
  have addresses : ∀ i < x.length,
      (0#usize : Usize).val + i * (1#usize : Usize).val < (m.row r).length := by
    intro i hi
    rw [show (0#usize : Usize).val = 0 by rfl, show (1#usize : Usize).val = 1 by rfl]
    omega
  exact CheckedRefinementOrder.checked_dot_total _ _ _ _ addresses
    (fun w hw => vm w (List.mem_of_mem_drop (List.mem_of_mem_take hw))) vx

theorem columnAction_total {m : Table} {c : ℕ} {x : Slice Rational} (hc : c < m.columns)
    (hw : m.columns ≤ UScalar.cMax .Usize) (hlen : m.entries.length = x.length * m.columns)
    (vm : ∀ w ∈ m.entries.val, Valid w) (vx : ∀ w ∈ x.val, Valid w) :
    Total (columnAction m c x) := by
  have hc' : c ≤ UScalar.cMax .Usize := by omega
  have e1 : toUsize c = ok (Usize.ofNat c hc') := by simp [toUsize, hc']
  have e2 : toUsize m.columns = ok (Usize.ofNat m.columns hw) := by simp [toUsize, hw]
  have v1 : (Usize.ofNat c hc').val = c := UScalar.ofNatCore_val_eq _
  have v2 : (Usize.ofNat m.columns hw).val = m.columns := UScalar.ofNatCore_val_eq _
  have addresses : ∀ i < x.length, (Usize.ofNat c hc').val + i * (Usize.ofNat m.columns hw).val <
      m.entries.length := by
    intro i hi
    have : (i + 1) * m.columns ≤ x.length * m.columns := Nat.mul_le_mul_right _ hi
    rw [v1, v2, hlen]
    rw [Nat.succ_mul] at this
    omega
  obtain ⟨o, ho⟩ := CheckedRefinementOrder.checked_dot_total _ _ _ _ addresses vm vx
  exact ⟨o, by simp only [columnAction, e1, e2, bind_tc_ok]; exact ho⟩

theorem traceAt_total {S : System} (hS : Registered S) {fields : List (Slice Rational)}
    (vf : ∀ u ∈ fields, ∀ w ∈ u.val, Valid w) (shape : FieldShapes S fields) {p e : ℕ}
    {P : Patch} {u : Slice Rational} (hP : S.patches[p]? = some P) (hu : fields[p]? = some u)
    (present : (P.traceEdges.idxOf? e).isSome) : Total (traceAt S fields p e) := by
  unfold traceAt
  rw [lookupC_some hP, bindC_ret, lookupC_some hu, bindC_ret]
  obtain ⟨row, hrow⟩ := Option.isSome_iff_exists.mp present
  rw [hrow]
  have mem := List.mem_of_getElem? hP
  obtain ⟨tc, tl, -⟩ := hS.shaped.trace P mem
  obtain ⟨rlt, -⟩ := List.idxOf?_eq_some_iff.mp hrow
  have : (row + 1) * P.trace.columns ≤ P.trace.entries.length := by
    rw [tl]
    exact Nat.mul_le_mul_right _ rlt
  apply rowAction_total (table_valid hS mem).2.1 (vf u (List.mem_of_getElem? hu))
  rw [row_length this]
  have := shape _ _ _ hP hu
  omega

private theorem seam_patches {S : System} (hS : Registered S) {j : ℕ} {seam : Seam}
    (hs : S.seams[j]? = some seam) :
    seam.lower < S.patches.length ∧ seam.higher < S.patches.length := by
  obtain ⟨ends, bound⟩ := hS.seamEndpoints j seam hs
  exact ⟨ends.trans bound, bound⟩

/-- On registered tables and fields of the registered shape and count, the trace stage
returns `ok`: every lookup is in range and every seam edge has a trace row
(`trace_rows_present`). -/
theorem traceAgreement_total {S : System} (hS : Registered S) {fields : List (Slice Rational)}
    (vf : ∀ u ∈ fields, ∀ w ∈ u.val, Valid w) (shape : FieldShapes S fields)
    (count : fields.length = S.patches.length) : Total (traceAgreement S fields) := by
  unfold traceAgreement
  apply total_allC
  intro j hj
  have jlt := List.mem_range.mp hj
  have hs := get_some jlt
  rw [lookupC_some hs, bindC_ret]
  apply total_allC
  intro e he
  obtain ⟨pl, cl⟩ := seam_patches hS hs
  have hP := get_some pl
  have hQ := get_some cl
  have hu := get_some (count ▸ pl : S.seams[j].lower < fields.length)
  have hv := get_some (count ▸ cl : S.seams[j].higher < fields.length)
  obtain ⟨presentP, presentQ⟩ := trace_rows_present hS hs hP hQ he
  refine total_bindC (traceAt_total hS vf shape hP hu presentP) fun l _ => ?_
  refine total_bindC (traceAt_total hS vf shape hQ hv presentQ) fun r _ => ?_
  exact total_liftC (same_total l r)

theorem reactionAt_total (S : System) {reactions : List (Slice Rational)}
    (count : reactions.length = S.seams.length)
    (shape : ∀ (s : ℕ) (seam : Seam) (r : Slice Rational), S.seams[s]? = some seam → reactions[s]? = some r →
      r.length = seam.edges.length) (s e : ℕ) : Total (reactionAt S reactions s e) := by
  unfold reactionAt
  cases hs : S.seams[s]? with
  | none => exact total_ret _
  | some seam =>
    simp only
    cases hi : seam.edges.idxOf? e with
    | none => exact total_ret _
    | some i =>
      simp only
      have slt : s < reactions.length := count ▸ (List.getElem?_eq_some_iff.mp hs).1
      have hr := get_some slt
      rw [lookupC_some hr, bindC_ret]
      obtain ⟨ilt, -⟩ := List.idxOf?_eq_some_iff.mp hi
      have len := shape s seam _ hs hr
      have : i < reactions[s].val.length := by
        change i < reactions[s].length
        omega
      rw [lookupC_some (get_some this)]
      exact total_ret _

theorem reactionSum_total (S : System) {reactions : List (Slice Rational)}
    (decoded : ∀ r ∈ reactions, ∀ w ∈ r.val, WireWord w)
    (count : reactions.length = S.seams.length)
    (shape : ∀ (s : ℕ) (seam : Seam) (r : Slice Rational), S.seams[s]? = some seam → reactions[s]? = some r →
      r.length = seam.edges.length) (seams : List ℕ) (e : ℕ) :
    Total (reactionSum S reactions seams e) := by
  unfold reactionSum
  cases seams with
  | nil => exact total_ret _
  | cons first rest =>
    refine total_bindC (reactionAt_total S count shape first e) fun r0 h0 => ?_
    refine total_carryC Normal rest ?_ r0 (reactionAt_normal S decoded first e r0 h0)
    intro s _ acc na
    have normal := reactionAt_normal S decoded s e
    refine ⟨total_bindC (reactionAt_total S count shape s e) fun r hr => ?_,
      holds_bindC normal fun r nr out run => add_normal na nr run⟩
    rcases add_spec na.valid (normal r hr).valid with ⟨h, -⟩ | ⟨o, h, -⟩
    · exact ⟨none, h⟩
    · exact ⟨some o, h⟩

theorem forceAt_total (S : System) {reactions : List (Slice Rational)}
    (decoded : ∀ r ∈ reactions, ∀ w ∈ r.val, WireWord w)
    (count : reactions.length = S.seams.length)
    (shape : ∀ (s : ℕ) (seam : Seam) (r : Slice Rational), S.seams[s]? = some seam → reactions[s]? = some r →
      r.length = seam.edges.length) (p e : ℕ) : Total (forceAt S reactions p e) := by
  unfold forceAt
  refine total_bindC (reactionSum_total S decoded count shape (lowerSeams S p) e) fun lower hl => ?_
  refine total_bindC (reactionSum_total S decoded count shape (higherSeams S p) e) fun higher hh => ?_
  exact sub_total (reactionSum_normal S decoded (lowerSeams S p) e lower hl).valid
    (reactionSum_normal S decoded (higherSeams S p) e higher hh).valid

/-- On registered tables and decoded reactions of the registered count and shape, the force
vector returns `ok`: its guard holds (`forceVector_guard`) and every reaction read is in
range. -/
theorem forceVector_total {S : System} (hS : Registered S) {reactions : List (Slice Rational)}
    (decoded : ∀ r ∈ reactions, ∀ w ∈ r.val, WireWord w)
    (count : reactions.length = S.seams.length)
    (shape : ∀ (s : ℕ) (seam : Seam) (r : Slice Rational), S.seams[s]? = some seam → reactions[s]? = some r →
      r.length = seam.edges.length) {p : ℕ} {P : Patch} (hP : S.patches[p]? = some P) :
    Total (forceVector S reactions p P) := by
  unfold forceVector
  refine total_bindC (total_carryC (fun _ => True) _ (fun e _ acc _ =>
    ⟨total_bindC (forceAt_total S decoded count shape p e) fun f _ => total_ret _,
      fun _ _ => trivial⟩) [] trivial) fun words hw => ?_
  rw [dif_pos (forceVector_guard hS hP reactions words hw)]
  exact total_ret _

theorem equilibria_total {S : System} (hS : Registered S) {fields : List (Slice Rational)}
    {y : Slice Rational} {reactions : List (Slice Rational)}
    (vf : ∀ u ∈ fields, ∀ w ∈ u.val, Valid w) (vy : ∀ w ∈ y.val, Valid w)
    (decoded : ∀ r ∈ reactions, ∀ w ∈ r.val, WireWord w) (shape : FieldShapes S fields)
    (hy : y.length = S.target.length) (fcount : fields.length = S.patches.length)
    (rcount : reactions.length = S.seams.length)
    (rshape : ∀ (s : ℕ) (seam : Seam) (r : Slice Rational), S.seams[s]? = some seam → reactions[s]? = some r →
      r.length = seam.edges.length) : Total (equilibria S fields y reactions) := by
  have hSh := hS.shaped
  unfold equilibria
  apply total_allC
  intro p hp
  have pf := List.mem_range.mp hp
  have hu := get_some pf
  have hP := get_some (fcount ▸ pf : p < S.patches.length)
  unfold patchStage
  rw [lookupC_some hP, bindC_ret, lookupC_some hu, bindC_ret]
  set P := S.patches[p]
  set u := fields[p]
  refine total_bindC (forceVector_total hS decoded rcount rshape hP) fun force rf => ?_
  have hf := forceVector_refines S (valid_words decoded) p P force rf
  have nf := forceVector_normal S decoded p P force rf
  have mem := List.mem_of_getElem? hP
  have width := shape _ _ _ hP hu
  obtain ⟨wc, wl⟩ := hSh.work P mem
  obtain ⟨tc, tl, -⟩ := hSh.trace P mem
  have gl := hSh.gram P mem
  have hw := hSh.width P mem
  obtain ⟨vw, vt, vg⟩ := table_valid hS mem
  have vu := vf u (List.mem_of_getElem? hu)
  unfold equilibrium
  apply total_allC
  intro c hc
  unfold columnCheck
  have hc := List.mem_range.mp hc
  have rowLen : u.length ≤ (P.gram.row c).length := by
    rw [row_length (by rw [gl]; exact Nat.mul_le_mul_right _ (by omega))]
    omega
  refine total_bindC (rowAction_total vg vu rowLen) fun action _ => ?_
  refine total_bindC (columnAction_total (m := P.work) (c := c) (x := y) (by omega) (by omega)
    (by rw [wl, hy]) vw vy) fun work rw' => ?_
  refine total_bindC (columnAction_total (m := P.trace) (c := c) (x := force) (by omega)
    (by omega) (by rw [tl, hf.1]) vt (fun w hw => (nf w hw).valid)) fun reaction rr => ?_
  have aw := columnAction_refines (m := P.work) (c := c) (x := y) (by omega)
    (by omega) (by rw [wl, hy]) work rw'
  have ar := columnAction_refines (m := P.trace) (c := c) (x := force) (by omega)
    (by omega) (by rw [tl, hf.1]) reaction rr
  exact CheckedRefinementOrder.balanced_total action aw.1 ar.1

theorem totalEnergy_total {S : System} (hS : Registered S) {fields : List (Slice Rational)}
    (vf : ∀ u ∈ fields, ∀ w ∈ u.val, Valid w)
    (shape : ∀ b ∈ S.patches.zip fields, b.2.length = b.1.gram.columns) :
    Total (totalEnergy S fields) := by
  unfold totalEnergy
  refine total_carryC Valid _ (fun b hb t vt => ?_) Rational.ZERO zero_normal.valid
  have mem := (List.of_mem_zip hb).1
  have sq : b.1.gram.entries.length = b.2.length * b.2.length := by
    rw [hS.shaped.gram b.1 mem, shape b hb]
  exact ⟨CheckedRefinementOrder.energy_from_total t _ _ vt sq (table_valid hS mem).2.2
      (vf b.2 (List.of_mem_zip hb).2),
    fun out run => (energy_from_sound t _ _ vt sq run).1⟩

private theorem target_valid {S : System} (hS : Registered S) : ∀ w ∈ S.target.val, Valid w :=
  fun _ hw => (hS.momentWord hw).normal.valid

/-- Totality of the adjoint model. On registered tables and decoded witness words every run
returns a verdict or a checked refusal: no interpreter failure (no index read out of range,
no `expect`, no slice past a buffer, no usize overflow) and no divergence. -/
theorem adjointStages_total {S : System} (hS : Registered S) {budget : Rational}
    {fields : List (Slice Rational)} {y : Slice Rational} {reactions : List (Slice Rational)}
    (hd : Decoded fields y reactions budget) :
    Total (adjointStages S budget fields y reactions) := by
  unfold adjointStages
  split
  case isFalse => exact total_ret _
  case isTrue h =>
  obtain ⟨shape, fs, hy⟩ := shapes_of h
  obtain ⟨fcount, rcount, rshape⟩ := counts_of h
  have vf := valid_words hd.fields
  have vy : ∀ w ∈ y.val, Valid w := fun w hw => (hd.covector w hw).normal.valid
  refine total_thenC (equilibria_total hS vf vy hd.reactions shape hy fcount rcount rshape)
    fun _ => ?_
  have addresses : ∀ i < y.length,
      (0#usize : Usize).val + i * (1#usize : Usize).val < S.target.length := by
    intro i hi
    rw [show (0#usize : Usize).val = 0 by rfl, show (1#usize : Usize).val = 1 by rfl]
    omega
  refine total_bindC (totalEnergy_total hS vf fs) fun energy ren => ?_
  refine total_bindC (CheckedRefinementOrder.checked_dot_total _ _ _ _ addresses
    (target_valid hS) vy) fun pairing rp => ?_
  have ve := (totalEnergy_refines hS.shaped fs energy ren).1
  have vb := hd.budget.normal.valid
  have vp := (checked_dot_sound S.target 0#usize 1#usize y addresses rp).1
  rcases mul_spec vb ve with ⟨hm, -⟩ | ⟨threshold, hm, -, nt, -⟩
  · exact ⟨none, by simp [bindC, hm]⟩
  · obtain ⟨o, ho⟩ := CheckedRefinementOrder.strict_point_total vp nt.valid
    exact ⟨o, by simp [bindC, hm, ho]⟩

/-! ### The primal model: exact admission, decision and totality -/

/-- Moment row `row` of the work tables against the fields equals the decoded moment. -/
def WorkMatches (S : System) (fields : List (Slice Rational)) (row : ℕ) : Prop :=
  ((S.patches.zip fields).map fun b => dotValue (b.1.work.row row) 0 1 b.2).sum =
    entry S.target row

/-- The exact admission premises of `primal`. -/
structure Admits (S : System) (budget : Rational) (fields : List (Slice Rational)) : Prop where
  trace : ∀ j, SeamAgrees S fields j
  work : ∀ row < S.target.length, WorkMatches S fields row
  budget : energyExact S fields ≤ value budget

theorem primal_shapes_of {S : System} {fields : List (Slice Rational)}
    (h : primalShapes S fields = true) : FieldShapes S fields ∧
      (∀ b ∈ S.patches.zip fields, b.2.length = b.1.gram.columns) ∧
      fields.length = S.patches.length := by
  simp only [primalShapes, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨fl, fs⟩ := h
  exact ⟨fun p P u hP hu => fs (P, u) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hP, hu⟩)),
    fs, fl⟩

private theorem work_row_len {S : System} (hS : Registered S) {b : Patch × Slice Rational}
    {fields : List (Slice Rational)} (hb : b ∈ S.patches.zip fields)
    (fs : ∀ b ∈ S.patches.zip fields, b.2.length = b.1.gram.columns) {row : ℕ}
    (hrow : row < S.target.length) : b.2.length ≤ (b.1.work.row row).length := by
  have mem := (List.of_mem_zip hb).1
  obtain ⟨wr, wc, wl⟩ := hS.work b.1 mem
  have : (row + 1) * b.1.work.columns ≤ b.1.work.entries.length := by
    rw [wl, wr]
    exact Nat.mul_le_mul_right _ hrow
  rw [row_length this, fs b hb, wc]

/-- The carried work sum refines the exact row sum and stays in lowest terms. -/
private theorem work_carry {S : System} (hS : Registered S) {fields : List (Slice Rational)}
    (vf : ∀ u ∈ fields, ∀ w ∈ u.val, Valid w)
    (fs : ∀ b ∈ S.patches.zip fields, b.2.length = b.1.gram.columns) {row : ℕ}
    (hrow : row < S.target.length) :
    Total (carryC (fun total (b : Patch × Slice Rational) =>
      bindC (rowAction b.1.work row b.2) fun w => total.add w) Rational.ZERO
        (S.patches.zip fields)) ∧
    Refines (fun w q => Normal w ∧ value w = q) (carryC (fun total (b : Patch × Slice Rational) =>
      bindC (rowAction b.1.work row b.2) fun w => total.add w) Rational.ZERO
        (S.patches.zip fields))
      ((S.patches.zip fields).map fun b => dotValue (b.1.work.row row) 0 1 b.2).sum := by
  have facts : ∀ b ∈ S.patches.zip fields,
      Total (rowAction b.1.work row b.2) ∧
        Refines (fun w q => Normal w ∧ value w = q) (rowAction b.1.work row b.2)
          (dotValue (b.1.work.row row) 0 1 b.2) := by
    intro b hb
    have mem := (List.of_mem_zip hb).1
    have len := work_row_len hS hb fs hrow
    have vu := vf b.2 (List.of_mem_zip hb).2
    exact ⟨rowAction_total (table_valid hS mem).1 vu len, fun w run =>
      ⟨rowAction_normal (table_valid hS mem).1 vu len w run, (rowAction_refines len w run).2⟩⟩
  refine ⟨total_carryC Normal _ (fun b hb t nt => ⟨total_bindC (facts b hb).1 fun w hw => ?_,
      holds_bindC (holds_mono (facts b hb).2 fun _ h => h.1) fun w nw out run =>
        add_normal nt nw run⟩) Rational.ZERO zero_normal, ?_⟩
  · rcases add_spec nt.valid ((facts b hb).2 w hw).1.valid with ⟨h, -⟩ | ⟨o, h, -⟩
    · exact ⟨none, h⟩
    · exact ⟨some o, h⟩
  · have h := refines_carryC_sum (R := fun w q => Normal w ∧ value w = q)
      (h := fun b => dotValue (b.1.work.row row) 0 1 b.2) (S.patches.zip fields)
      (fun b hb t v ht => refines_bindC (facts b hb).2 fun w hw out run =>
        ⟨add_normal ht.1 hw.1 run, by rw [(add_sound ht.1.valid hw.1.valid run).2, ht.2, hw.2]⟩)
      (s := Rational.ZERO) (v := 0) ⟨zero_normal, by norm_num [value, Rational.ZERO]⟩
    simpa only [zero_add] using h

private theorem workRow_facts {S : System} (hS : Registered S) {fields : List (Slice Rational)}
    (vf : ∀ u ∈ fields, ∀ w ∈ u.val, Valid w)
    (fs : ∀ b ∈ S.patches.zip fields, b.2.length = b.1.gram.columns) {row : ℕ}
    (hrow : row < S.target.length) :
    Total (workRow S fields row) ∧ Decides (workRow S fields row) (WorkMatches S fields row) := by
  obtain ⟨tot, ref⟩ := work_carry hS vf fs hrow
  have hm := get_some hrow
  have nm := (hS.momentWord (List.getElem_mem hrow)).normal
  unfold workRow
  rw [show lookupC S.target.val row = ret S.target.val[row] from lookupC_some hm]
  refine ⟨total_bindC tot fun total _ => ?_, holds_bindC ref fun total ht => ?_⟩
  · rw [bindC_ret]; exact total_liftC (same_total _ _)
  · rw [bindC_ret]
    refine holds_mono (CheckedRefinementOrder.same_decides ht.1 nm) fun b hb => hb.trans ?_
    unfold WorkMatches entry
    rw [ht.2, hm, Option.getD_some]

/-- R4' for the primal model. On registered tables and decoded field and budget words every
returned primal verdict is correct for the field shapes and `Admits`: each stage that can
return `some false` (shapes, `same` on a trace edge, `same` on a work row, `at_most`) decides a
conjunct, so every returned rejection implies a failed premise. A failed premise may instead
give a refusal (`CheckedRefinementRefusal.inadmissible_refused`). -/
theorem primalStages_decides {S : System} (hS : Registered S) {budget : Rational}
    {fields : List (Slice Rational)} (hf : ∀ u ∈ fields, ∀ w ∈ u.val, WireWord w)
    (hb : BudgetWord budget) :
    Decides (primalStages S budget fields) (primalShapes S fields = true ∧ Admits S budget fields) := by
  unfold primalStages
  split
  case isFalse h => exact holds_ret (by simp [h])
  case isTrue h =>
  obtain ⟨shape, fs, fl⟩ := primal_shapes_of h
  have vf := valid_words hf
  have energy : Decides (bindC (totalEnergy S fields) fun energy => energy.at_most budget)
      (energyExact S fields ≤ value budget) := by
    refine holds_bindC (totalEnergy_refines hS.shaped fs) fun e he b run => ?_
    have dec : b = true ↔ value e ≤ value budget :=
      CheckedRefinementOrder.at_most_decides he.1 hb.normal.valid b run
    rw [dec, he.2]
  have work : Decides (allC (workRow S fields) (List.range S.target.length))
      (∀ row ∈ List.range S.target.length, WorkMatches S fields row) :=
    decides_allC _ fun row hr => (workRow_facts hS vf fs (List.mem_range.mp hr)).2
  have inner := decides_thenC (c₂ := fun _ =>
      bindC (totalEnergy S fields) fun energy => energy.at_most budget) work fun _ => energy
  have all := decides_thenC (c₂ := fun _ =>
      thenC (allC (workRow S fields) (List.range S.target.length)) fun _ =>
      bindC (totalEnergy S fields) fun energy => energy.at_most budget)
    (traceAgreement_decides hS vf shape) fun _ => inner
  refine holds_mono all fun b hb' => hb'.trans ?_
  constructor
  · rintro ⟨t, w, e⟩
    exact ⟨h, ⟨t, fun row hr => w row (List.mem_range.mpr hr), e⟩⟩
  · rintro ⟨_, ⟨t, w, e⟩⟩
    exact ⟨t, fun row hr => w row (List.mem_range.mp hr), e⟩

/-- R2 for the primal model: acceptance gives the exact admission premises. -/
theorem primalStages_sound {S : System} (hS : Registered S) {budget : Rational}
    {fields : List (Slice Rational)} (hf : ∀ u ∈ fields, ∀ w ∈ u.val, WireWord w)
    (hb : BudgetWord budget) (run : primalStages S budget fields = ok (some true)) :
    Admits S budget fields :=
  (accepted (primalStages_decides hS hf hb).sound run).2

/-- The primal stage folds return acceptance, rejection, or arithmetic refusal. -/
theorem primalStages_total {S : System} (hS : Registered S) {budget : Rational}
    {fields : List (Slice Rational)} (hf : ∀ u ∈ fields, ∀ w ∈ u.val, WireWord w)
    (hb : BudgetWord budget) : Total (primalStages S budget fields) := by
  unfold primalStages
  split
  case isFalse => exact total_ret _
  case isTrue h =>
  obtain ⟨shape, fs, fl⟩ := primal_shapes_of h
  have vf := valid_words hf
  refine total_thenC (traceAgreement_total hS vf shape fl) fun _ => ?_
  refine total_thenC (total_allC _ fun row hr =>
    (workRow_facts hS vf fs (List.mem_range.mp hr)).1) fun _ => ?_
  refine total_bindC (totalEnergy_total hS vf fs) fun e he => ?_
  exact CheckedRefinementOrder.at_most_total (totalEnergy_refines hS.shaped fs e he).1
    hb.normal.valid

end Max.CheckedRefinementAdjoint

/-- info: 'Max.CheckedRefinementAdjoint.traceAt_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.traceAt_refines

/-- info: 'Max.CheckedRefinementAdjoint.reactionAt_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.reactionAt_refines

/-- info: 'Max.CheckedRefinementAdjoint.reactionSum_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.reactionSum_refines

/-- info: 'Max.CheckedRefinementAdjoint.forceAt_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.forceAt_refines

/-- info: 'Max.CheckedRefinementAdjoint.forceVector_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.forceVector_refines

/-- info: 'Max.CheckedRefinementAdjoint.traceAgreement_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.traceAgreement_sound

/-- info: 'Max.CheckedRefinementAdjoint.equilibria_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.equilibria_sound

/-- info: 'Max.CheckedRefinementAdjoint.totalEnergy_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.totalEnergy_refines

/-- info: 'Max.CheckedRefinementAdjoint.adjointStages_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.adjointStages_sound

/-- info: 'Max.CheckedRefinementAdjoint.adjoint_sound_shaped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.adjoint_sound_shaped

/-- info: 'Max.CheckedRefinementAdjoint.Registered.shaped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.Registered.shaped

/-- info: 'Max.CheckedRefinementAdjoint.target_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.target_fits

/-- info: 'Max.CheckedRefinementAdjoint.idxOf?_eq_binarySearch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.idxOf?_eq_binarySearch

/-- info: 'Max.CheckedRefinementAdjoint.binarySearch_idxOf?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.binarySearch_idxOf?

/-- info: 'Max.CheckedRefinementAdjoint.trace_rows_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.trace_rows_present

/-- info: 'Max.CheckedRefinementAdjoint.forceVector_guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.forceVector_guard

/-- info: 'Max.CheckedRefinementAdjoint.rowAction_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.rowAction_normal

/-- info: 'Max.CheckedRefinementAdjoint.columnAction_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.columnAction_normal

/-- info: 'Max.CheckedRefinementAdjoint.traceAt_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.traceAt_normal

/-- info: 'Max.CheckedRefinementAdjoint.reactionAt_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.reactionAt_normal

/-- info: 'Max.CheckedRefinementAdjoint.forceAt_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.forceAt_normal

/-- info: 'Max.CheckedRefinementAdjoint.forceVector_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.forceVector_normal

/-- info: 'Max.CheckedRefinementAdjoint.traceAgreement_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.traceAgreement_decides

/-- info: 'Max.CheckedRefinementAdjoint.equilibria_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.equilibria_decides

/-- info: 'Max.CheckedRefinementAdjoint.adjointStages_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.adjointStages_decides

/-- info: 'Max.CheckedRefinementAdjoint.Registered.momentWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.Registered.momentWord

/-- info: 'Max.CheckedRefinementAdjoint.rowAction_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.rowAction_total

/-- info: 'Max.CheckedRefinementAdjoint.columnAction_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.columnAction_total

/-- info: 'Max.CheckedRefinementAdjoint.traceAt_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.traceAt_total

/-- info: 'Max.CheckedRefinementAdjoint.traceAgreement_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.traceAgreement_total

/-- info: 'Max.CheckedRefinementAdjoint.reactionAt_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.reactionAt_total

/-- info: 'Max.CheckedRefinementAdjoint.forceAt_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.forceAt_total

/-- info: 'Max.CheckedRefinementAdjoint.forceVector_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.forceVector_total

/-- info: 'Max.CheckedRefinementAdjoint.equilibria_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.equilibria_total

/-- info: 'Max.CheckedRefinementAdjoint.totalEnergy_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.totalEnergy_total

/-- info: 'Max.CheckedRefinementAdjoint.adjointStages_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.adjointStages_total

/-- info: 'Max.CheckedRefinementAdjoint.primalStages_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.primalStages_decides

/-- info: 'Max.CheckedRefinementAdjoint.primalStages_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.primalStages_sound

/-- info: 'Max.CheckedRefinementAdjoint.primalStages_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementAdjoint.primalStages_total
