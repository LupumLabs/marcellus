import Max.Heat.BranchHeatBoundedReplay
import Batteries.Tactic.OpenPrivate

/-!
# Transcript controls for bounded heat replay

The fixture uses a single closed baseline reading and the exact reference
compiler. The root kernel takes cardinalities from finite real root sets
and computes signs by rational evaluation. The raw isolators come from the
independent root-cover existence theorem.
-/

namespace Max.BranchHeatBoundedReplay.TranscriptRegression

open BranchHeatCoveredDecision (columnList)
open BranchHeatProjection (Endpoints)
open BranchHeatRealProjection (Transcript floorPower heat rise)
open BranchHeatRealDecision (requirements)
open BranchHeatRootCover (Cell Columns Isolator VerifiedCover intervalRoots realEval realRoots)
open BranchHeatVirtualSubstitution.Param (Column Family Requirement Selector emit queriedColumns
  queriedColumns_bound selector_bound)
open Polynomial
open scoped BigOperators

open private compileWithFloorSlopes multiplyFloorSlope withDenseArena coverWalk decode adjacent inspect
  Counts.localCount
  SizedIsolator SizedIsolator.mk scan signWalk testCell foldCounts_correct
  IndexedExpression.compile IndexedExpression.slots from Max.Heat.BranchHeatBoundedReplay

open private affine geometry from Max.Heat.BranchHeatRealDecision

open private collectFrom checkFrom CheckedPrefix CheckedPrefix.empty CheckedPrefix.push
  CheckedPrefix.get CheckedPrefix.values CheckedPrefix.size_eq from Max.Heat.BranchHeatBoundedReplay

set_option autoImplicit false

variable {α β : Type}

@[local simp] private theorem reference_pure (value : α) :
    (pure value : Plan α).reference = .ok value := rfl

@[local simp] private theorem reference_inArena (plan : Plan α) (live : ℕ) :
    (plan.inArena live).reference = plan.reference := by
  induction plan <;> simp [Plan.inArena, Plan.reference, *]

@[local simp] private theorem reference_bind (plan : Plan α) (next : α → Plan β) :
    (plan >>= next).reference = plan.reference.bind (fun a => (next a).reference) := by
  induction plan with
  | done value => rfl
  | invalid reason => rfl
  | step charge more ih => exact ih ()

@[local simp] private theorem reference_perform (charge : Charge) (action : Unit → α) :
    (Plan.perform charge action).reference = .ok (action ()) := rfl

@[local simp] private theorem reference_step (charge : Charge) (next : Unit → Plan α) :
    (Plan.step charge next).reference = (next ()).reference := rfl

private theorem reference_bind_ok (plan : Plan α) (next : α → Plan β) {value : α}
    (success : plan.reference = .ok value) :
    (plan >>= next).reference = (next value).reference := by
  rw [reference_bind, success]
  rfl

private theorem reference_require (p : Prop) [Decidable p] (reason : Invalid) (h : p) :
    (Plan.require p reason).reference = .ok ⟨h⟩ := by
  simp [Plan.require, Plan.reference, h]

private theorem reference_collectFrom {n : ℕ} {ok : Fin n → α → Prop}
    (steps : (i : Fin n) → Plan {x : α // ok i x}) (values : (i : Fin n) → {x : α // ok i x})
    (success : ∀ i, (steps i).reference = .ok (values i)) (left used : ℕ) (size : used + left = n)
    (filled : CheckedPrefix α ok used)
    (agrees : ∀ (i : Fin n) (bound : i.val < (CheckedPrefix.values filled).size),
      (CheckedPrefix.values filled)[i.val]'bound = (values i).val) :
    (collectFrom steps left used size filled).reference = .ok values := by
  induction left generalizing used with
  | zero =>
    obtain rfl : used = n := by omega
    simp only [collectFrom, reference_pure, Except.ok.injEq]
    funext i
    exact Subtype.ext (agrees i _)
  | succ left ih =>
    let i : Fin n := ⟨used, by omega⟩
    rw [collectFrom, reference_bind_ok _ _ (success i)]
    apply ih
    intro j bound
    simp only [CheckedPrefix.push] at bound ⊢
    by_cases earlier : j.val < (CheckedPrefix.values filled).size
    · rw [Array.getElem_push_lt earlier]
      exact agrees j earlier
    · have atEnd : j.val = (CheckedPrefix.values filled).size := by
        rw [Array.size_push] at bound
        omega
      have same : j = i := Fin.ext (atEnd.trans (CheckedPrefix.size_eq filled))
      subst j
      rw [Array.getElem_push, dif_neg earlier]

private theorem reference_collect {n : ℕ} {ok : Fin n → α → Prop}
    (steps : (i : Fin n) → Plan {x : α // ok i x}) (values : (i : Fin n) → {x : α // ok i x})
    (success : ∀ i, (steps i).reference = .ok (values i)) :
    (Plan.collect steps).reference = .ok values := by
  rw [Plan.collect, reference_step]
  apply reference_collectFrom _ _ success
  simp [CheckedPrefix.empty]

private theorem reference_checkAll {n : ℕ} {ok : Fin n → Prop}
    (steps : (i : Fin n) → Plan (PLift (ok i))) (holds : ∀ i, ok i)
    (success : ∀ i, (steps i).reference = .ok ⟨holds i⟩) :
    (Plan.checkAll steps).reference = .ok ⟨holds⟩ := by
  have loop (left used : ℕ) (size : used + left = n) (known : ∀ i : Fin n, i.val < used → ok i) :
      (checkFrom steps left used size known).reference = .ok ⟨holds⟩ := by
    induction left generalizing used with
    | zero => rfl
    | succ left ih =>
      let i : Fin n := ⟨used, by omega⟩
      rw [checkFrom, reference_bind_ok _ _ (success i)]
      exact ih _ _ _
  exact loop n 0 _ _

private def baseline : Transcript 0 where
  scale := ⟨1, by norm_num⟩
  reading := fun _ => ⟨0, by norm_num, 0, 0, .closed, .closed, le_rfl⟩
  baseline := rfl
  edited := Fin.elim0

private def baselineWidths : TranscriptWidths baseline where
  scale := ⟨1, rfl⟩
  change _ := ⟨1, rfl⟩

private theorem baselineFits : Fit baseline .commonFit := by
  refine ⟨1, 0, 0, ⟨by norm_num, le_rfl, by norm_num⟩, ?_, trivial⟩
  simp [Transcript.Fits, baseline, floorPower, rise, heat, Endpoints.allows]

private noncomputable def exactKernel : RootKernel where
  total stage p _ := Plan.perform { stage := stage } (fun () => ⟨(realRoots p).card, rfl⟩)
  localCount stage p _ r := Plan.perform { stage := stage } (fun () => ⟨(intervalRoots p r).card, rfl⟩)
  gcdCount stage p q _ _ r :=
    Plan.perform { stage := stage } (fun () => ⟨(intervalRoots (EuclideanDomain.gcd p q) r).card, rfl⟩)
  sign stage p sample := Plan.perform { stage := stage } (fun () => ⟨SignType.sign (p.eval sample.value), rfl⟩)

/-- Exact endpoint widths for the noncomputable reference cover. -/
private noncomputable def exactWidth (q : ℚ) : RationalWidth q := ⟨rationalBits q, rfl⟩

private noncomputable abbrev sizedRecord {k : ℕ} (row : Isolator k) : SizedIsolator k :=
  SizedIsolator.mk row (exactWidth row.lo) (exactWidth row.hi)

private noncomputable abbrev evidenceOf {k r : ℕ} {p : Columns k} (cover : VerifiedCover p r) : Evidence :=
  ⟨r, fun i =>
    let row := cover.records i
    some ⟨row.seed.val, row.lo, row.hi, exactWidth row.lo, exactWidth row.hi⟩⟩

private theorem reference_decode {k r : ℕ} {p : Columns k} (cover : VerifiedCover p r) (i : Fin r) :
    (decode k (evidenceOf cover) i).reference = .ok (sizedRecord (cover.records i)) := by
  unfold decode
  rw [Plan.reference]
  simp only [evidenceOf, reference_bind, reference_require _ _ (cover.records i).seed.isLt,
    Except.bind, Plan.reference, reference_require _ _ (cover.records i).proper, reference_pure]

private theorem reference_adjacent {k r : ℕ} {p : Columns k} (cover : VerifiedCover p r) (j : Fin r) :
    (adjacent (fun i => sizedRecord (cover.records i)) j).reference =
      .ok ⟨fun i next => cover.ordered (by change i.val < j.val; omega)⟩ := by
  unfold adjacent
  split
  · rfl
  · rename_i head
    have ordered : (cover.records ⟨j.val - 1, (Nat.sub_le ..).trans_lt j.isLt⟩).hi ≤
        (cover.records j).lo := cover.ordered (by change j.val - 1 < j.val; omega)
    simp only [Plan.reference, reference_bind, reference_require _ _ ordered, Except.bind,
      reference_pure]

private theorem reference_inspect {k r : ℕ} {p : Columns k} (cover : VerifiedCover p r)
    (i : Fin r) (j : Fin k) :
    ∃ checked, (inspect exactKernel p cover.nonzero (cover.records i) i.val j).reference =
      .ok checked ∧ Counts.localCount checked.val = cover.localCount i j := by
  have clear : SignType.sign ((p j).eval (cover.records i).lo) ≠ 0 ∧
      SignType.sign ((p j).eval (cover.records i).hi) ≠ 0 := by
    simpa only [sign_ne_zero] using cover.endpoints i j
  have limited : (intervalRoots (p j) (cover.records i)).card ≤ 1 :=
    cover.local_correct i j ▸ cover.local_le_one i j
  by_cases present : (intervalRoots (p j) (cover.records i)).card = 1
  · have count := (cover.local_correct i j).trans present
    have common := (cover.gcd_correct i j count).symm.trans (cover.gcd_count i j count)
    simp only [inspect, Plan.reference, reference_bind, exactKernel, reference_perform, Except.bind,
      Sample.value, reference_require _ _ clear, reference_require _ _ limited, dif_pos present,
      reference_require _ _ common, reference_pure]
    exact ⟨_, rfl, (cover.local_correct i j).symm⟩
  · simp only [inspect, Plan.reference, reference_bind, exactKernel, reference_perform, Except.bind,
      Sample.value, reference_require _ _ clear, reference_require _ _ limited, dif_neg present,
      reference_pure]
    exact ⟨_, rfl, (cover.local_correct i j).symm⟩

private theorem reference_coverWalk {k r : ℕ} {p : Columns k} (cover : VerifiedCover p r) :
    ∃ checked, (coverWalk p cover.nonzero exactKernel (evidenceOf cover)).reference = .ok checked := by
  classical
  choose table readTable count using reference_inspect cover
  have recordsOk := reference_collect
    (fun i => do
      let row ← decode k (evidenceOf cover) i
      pure (⟨row, trivial⟩ : {x : SizedIsolator k // True}))
    (fun i => ⟨sizedRecord (cover.records i), trivial⟩) fun i => by
      rw [reference_bind_ok _ _ (reference_decode cover i)]
      rfl
  have adjacentOk := reference_checkAll (adjacent fun i => sizedRecord (cover.records i)) _
    (reference_adjacent cover)
  have totalsOk :
      (Plan.collect fun j : Fin k => .step ⟨.total j.val, 0, 0, 0⟩ fun () =>
        exactKernel.total (.total j.val) (p j) (cover.nonzero j)).reference =
        .ok (fun j => ⟨cover.total j, cover.total_correct j⟩) := by
    apply reference_collect
    intro j
    simp only [Plan.reference, exactKernel, reference_perform, Except.ok.injEq, Subtype.mk.injEq]
    exact (cover.total_correct j).symm
  have rowOk (i : Fin r) := reference_collect
    (inspect exactKernel p cover.nonzero (cover.records i) i.val) (table i) (readTable i)
  unfold coverWalk
  rw [reference_bind_ok _ _ recordsOk, reference_bind_ok _ _ adjacentOk,
    reference_bind_ok _ _ totalsOk]
  rw [reference_bind_ok _ _ (reference_collect _ _ (fun i => by
    rw [reference_step, reference_bind_ok _ _ (rowOk i)]
    rfl))]
  rw [reference_bind_ok _ _ (reference_checkAll _ (fun i => (count i _).trans (cover.seed_count i))
    (fun i => by
      rw [reference_step]
      exact reference_require _ _ ((count i _).trans (cover.seed_count i))))]
  have complete (j : Fin k) : (∑ i, Counts.localCount (table i j).val) = cover.total j := by
    simp_rw [count]
    exact cover.count_sum j
  rw [reference_bind_ok _ _ (reference_checkAll _ complete (fun j => by
    rw [reference_step]
    have equal : Fin.foldl r (fun total i => total + Counts.localCount (table i j).val) 0 =
        cover.total j := by simpa only [foldCounts_correct, Nat.zero_add] using complete j
    rw [reference_bind_ok _ _ (reference_require _ _ equal)]
    rfl))]
  exact ⟨_, rfl⟩

private theorem reference_signWalk {k r : ℕ} {p : Columns k} (cover : VerifiedCover p r)
    (i : Cell r) (stage : Stage) (j : Fin k) :
    ∃ sign, (signWalk exactKernel cover i stage j).reference = .ok sign := by
  cases i with
  | inl root =>
    by_cases hit : cover.localCount root j = 1
    · simp only [signWalk, dif_pos hit]
      exact ⟨_, rfl⟩
    · simp only [signWalk, dif_neg hit]
      exact ⟨_, rfl⟩
  | inr sector => exact ⟨_, rfl⟩

private theorem reference_testCell {k r : ℕ} {p : Columns k} (cover : VerifiedCover p r)
    (accept : (Fin k → SignType) → Bool) (cost : PredicateCost)
    (i : Cell r) (index : ℕ) :
    (testCell exactKernel cover accept cost i index).reference = .ok ⟨accept (cover.cellSigns i), rfl⟩ := by
  classical
  choose signs signOk using reference_signWalk cover i (.cell index)
  have signVector : (Plan.collect (signWalk exactKernel cover i (.cell index))).reference = .ok signs :=
    reference_collect _ _ signOk
  unfold testCell
  simp only [reference_step, reference_inArena, reference_bind, signVector, Except.bind, reference_perform,
    Except.ok.injEq]
  exact Subtype.ext (congrArg accept (funext fun j => (signs j).property))

private theorem reference_scan {k r : ℕ} {p : Columns k} (cover : VerifiedCover p r)
    (accept : (Fin k → SignType) → Bool) (cost : PredicateCost) :
    ∃ checked, (scan exactKernel cover accept cost).reference = .ok checked := by
  have sectors := reference_collect (fun s : Fin (r + 1) => testCell exactKernel cover accept cost
    (.inr s) (2 * s.val)) _ (fun s => reference_testCell cover accept cost (.inr s) (2 * s.val))
  have sections := reference_collect (fun i : Fin r => testCell exactKernel cover accept cost
    (.inl i) (2 * i.val + 1)) _ (fun i => reference_testCell cover accept cost (.inl i) (2 * i.val + 1))
  unfold scan
  simp only [reference_bind, sectors, sections, Except.bind, reference_perform]
  exact ⟨_, rfl⟩

private noncomputable def compiled : Compilation baseline .commonFit :=
  Compilation.exact baseline .commonFit

private noncomputable abbrev columns : Columns compiled.columns.size :=
  fun i => compiled.columns[i.val]'i.isLt

private theorem fixture_columns_le : compiled.columns.size ≤ 1375 := by
  let program := requirements baseline .commonFit
  have length : program.length = 6 := rfl
  rw [compiled.columns_eq, List.size_toArray]
  change (columnList program).length ≤ 1375
  calc
    _ ≤ (queriedColumns program).length := by
      unfold columnList
      simpa only [List.length_map] using
        (List.length_filter_le _ ((queriedColumns program).map Subtype.val))
    _ ≤ _ := by simpa only [length] using queriedColumns_bound program

private theorem foldl_cost_le {γ : Type} (values : List γ) (step : ℕ → γ → ℕ)
    (cost : ℕ) (bounded : ∀ x ∈ values, ∀ n, step n x ≤ n + cost) (start : ℕ) :
    values.foldl step start ≤ start + values.length * cost := by
  induction values generalizing start with
  | nil => simp
  | cons head tail ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have first := bounded head (List.mem_cons_self ..) start
    have rest := ih (fun x hx => bounded x (List.mem_cons_of_mem _ hx)) (step start head)
    omega

private theorem indexed_expression_slots_le {k : ℕ} (cols : Columns k)
    (selector : Selector) (family : Family) :
    IndexedExpression.slots (IndexedExpression.compile cols (selector.code family)) ≤ 21 := by
  cases selector with
  | leftTail => exact (by decide : 7 ≤ (21 : ℕ))
  | linear _ right =>
    cases right
    · exact (by decide : 2 ≤ (21 : ℕ))
    · exact (by decide : 7 ≤ (21 : ℕ))
  | quadratic _ _ right =>
    cases right
    · exact (by decide : 9 ≤ (21 : ℕ))
    · exact le_rfl

private theorem indexed_tests_slots_le {k : ℕ} (cols : Columns k) (selector : Selector)
    (program : List Requirement) :
    (program.map fun p => IndexedTest.mk p.strict (IndexedExpression.compile cols (selector.code p.q))).foldl
      (fun count test => count + 2 + IndexedExpression.slots test.expression) 0 ≤ program.length * 23 := by
  let tests := program.map fun p => IndexedTest.mk p.strict (IndexedExpression.compile cols (selector.code p.q))
  have bound (test : IndexedTest k) (used : test ∈ tests) (count : ℕ) :
      count + 2 + IndexedExpression.slots test.expression ≤ count + 23 := by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp used
    have cost := indexed_expression_slots_le cols selector p.q
    dsimp only
    omega
  have total := foldl_cost_le tests _ 23 bound 0
  simpa only [tests, List.length_map, Nat.zero_add] using total

private theorem fixture_code_le : compiled.codeSlots ≤ 3525 := by
  let program := requirements baseline .commonFit
  have length : program.length = 6 := rfl
  let selectors := IndexedProgram.compile columns program
  have count : selectors.length ≤ 25 := by
    simpa only [selectors, IndexedProgram.compile, List.length_map, length] using selector_bound program
  change selectors.slots ≤ 3525
  unfold IndexedProgram.slots
  refine (foldl_cost_le selectors _ 141 ?_ 0).trans ?_
  · intro s used live
    unfold selectors IndexedProgram.compile at used
    obtain ⟨selector, _, rfl⟩ := List.mem_map.mp used
    have cost := indexed_tests_slots_le columns selector program
    rw [length] at cost
    dsimp only
    omega
  · omega

private theorem fixture_capacity_exact :
    (UInt64.ofNat compiled.outputSlots).toNat = compiled.outputSlots := by
  apply UInt64.toNat_ofNat_of_lt'
  have slots := fixture_code_le
  have columns := fixture_columns_le
  have bound : compiled.outputSlots ≤ 17275 := by
    unfold Compilation.outputSlots
    omega
  exact bound.trans_lt (by decide)

/-- The output capacity is fixed fixture metadata supplied before the metered run. -/
private noncomputable def compiler : Compiler baseline .commonFit where
  outputSlots := UInt64.ofNat compiled.outputSlots
  build slopes :=
    if (slopes 0).val = 0 then pure ⟨compiled, fixture_capacity_exact.ge⟩
    else .invalid (.rejected .reconstruction)

private theorem baseline_edits_admitted : 0 < denseDimensionLimit := by decide

private theorem reference_reconstruction :
    (compileWithFloorSlopes baselineWidths compiler).reference = .ok compiled := by
  -- The baseline change is zero, so the computed floor coefficient is zero.
  rw [compileWithFloorSlopes, if_pos baseline_edits_admitted]
  simp only [reference_step, reference_inArena, Plan.collect, collectFrom, reference_bind,
    multiplyFloorSlope, reference_perform, reference_pure, Except.bind, compiler]
  simp [CheckedPrefix.get, CheckedPrefix.push, CheckedPrefix.empty, baseline]

private noncomputable def coverFixture : Σ r, VerifiedCover columns r := by
  have nonzero : ∀ i, columns i ≠ 0 := by
    change ∀ i : Fin compiled.columns.size, compiled.columns[i.val]'i.isLt ≠ 0
    rw [compiled.columns_eq]
    intro i
    exact BranchHeatCoveredDecision.columnList_nonzero _ ⟨i.val, by simpa using i.isLt⟩
  let existsCover := BranchHeatRootCover.exists_verifiedCover columns nonzero
  exact ⟨existsCover.choose, Classical.choice existsCover.choose_spec⟩

private theorem column_degree (i : Fin compiled.columns.size) : (columns i).natDegree ≤ 4 := by
  let listed := columnList (requirements baseline .commonFit)
  have size : compiled.columns.size = listed.length := by rw [compiled.columns_eq, List.size_toArray]
  have member : columns i ∈ listed := by
    change listed.toArray[i.val] ∈ listed
    rw [List.getElem_toArray]
    exact List.get_mem listed ⟨i.val, size ▸ i.isLt⟩
  obtain ⟨column, _, eq⟩ := List.mem_map.mp (List.mem_filter.mp member).1
  rw [← eq]
  exact column.property

private theorem cover_rows_le_total {k r : ℕ} {p : Columns k} (cover : VerifiedCover p r) :
    r ≤ ∑ j, cover.total j := by
  calc
    r = ∑ i : Fin r, 1 := by simp
    _ ≤ ∑ i : Fin r, ∑ j, cover.localCount i j := by
      apply Finset.sum_le_sum
      intro i _
      rw [← cover.seed_count i]
      exact Finset.single_le_sum (f := cover.localCount i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (cover.records i).seed)
    _ = ∑ j, cover.total j := by
      rw [Finset.sum_comm]
      simp only [cover.count_sum]

private theorem fixture_rows_le : coverFixture.1 ≤ 4 * compiled.columns.size := by
  apply (cover_rows_le_total coverFixture.2).trans
  calc
    (∑ j, coverFixture.2.total j) ≤ ∑ _ : Fin compiled.columns.size, 4 := by
      apply Finset.sum_le_sum
      intro j _
      rw [coverFixture.2.total_correct j]
      calc
        (realRoots (columns j)).card ≤ ((columns j).map (Rat.castHom ℝ)).roots.card :=
          Multiset.toFinset_card_le _
        _ ≤ ((columns j).map (Rat.castHom ℝ)).natDegree := card_roots' _
        _ ≤ (columns j).natDegree := natDegree_map_le
        _ ≤ 4 := column_degree j
    _ = _ := by simp [Nat.mul_comm]

private theorem fixture_columns_admitted : compiled.columns.size < denseDimensionLimit :=
  fixture_columns_le.trans_lt (by decide)

private theorem fixture_rows_admitted : coverFixture.1 < denseDimensionLimit := by
  calc
    _ ≤ 4 * compiled.columns.size := fixture_rows_le
    _ ≤ 5500 := Nat.mul_le_mul_left 4 fixture_columns_le
    _ < _ := by decide

private noncomputable def replay : Plan (Completion baseline .commonFit) :=
  verifyHeat baselineWidths compiler exactKernel (evidenceOf coverFixture.2)

private theorem reference_replay : ∃ checked, replay.reference = .ok checked := by
  unfold replay verifyHeat
  rw [if_pos baseline_edits_admitted, if_pos fixture_rows_admitted,
    reference_bind_ok _ _ reference_reconstruction]
  simp only [reference_inArena, withDenseArena, if_pos fixture_columns_admitted,
    if_pos fixture_rows_admitted, reference_step]
  obtain ⟨covered, coveredOk⟩ := reference_coverWalk coverFixture.2
  rw [reference_bind_ok _ _ coveredOk]
  obtain ⟨tested, testedOk⟩ := reference_scan covered compiled.indexed.run
    { extraWork := compiled.codeSlots }
  rw [reference_bind_ok _ _ testedOk]
  exact ⟨_, rfl⟩

/-- With its exact required profile, the transcript replay finishes with a typed real fit. -/
theorem baseline_replay_realFit :
    ∃ completed, replay.run replay.required = .ok (completed, 0) ∧
      completed.decision = .realFit baselineFits := by
  obtain ⟨completed, success⟩ := reference_replay
  have adequate : replay.required.Admits replay.required := ⟨le_rfl, le_rfl, le_rfl⟩
  refine ⟨completed, ?_, ?_⟩
  · simp only [replay.run_of_admits _ adequate, success, Nat.sub_self]
  · cases completed.decision with
    | realFit fit => rfl
    | realExclusion impossible => exact (impossible baselineFits).elim

private theorem run_bind_ok (first : Plan α) (next : α → Plan β) (budget : Profile)
    {value : α} {remaining : ℕ} (ok : first.run budget = .ok (value, remaining)) :
    (first >>= next).run budget = (next value).run {budget with work := remaining} := by
  induction first generalizing budget with
  | done head =>
    change Except.ok (head, budget.work) = Except.ok (value, remaining) at ok
    rw [Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    cases budget
    rfl
  | invalid reason => simp [Plan.run] at ok
  | step charge more ih =>
    change (match budget.debit charge with
      | .error reason => Except.error reason
      | .ok rest => (more ()).run rest) = .ok (value, remaining) at ok
    change (match budget.debit charge with
      | .error reason => Except.error reason
      | .ok rest => ((more () >>= next).run rest)) =
        (next value).run {budget with work := remaining}
    cases debit : budget.debit charge with
    | error reason => simp [debit] at ok
    | ok rest =>
      have same := ((Profile.debit_eq_ok_iff budget rest charge).mp debit).2.2.2
      simpa only [same] using ih () rest (by simpa only [debit] using ok)

private theorem foldl_ge_start {γ : Type} (values : List γ) (step : ℕ → γ → ℕ)
    (increases : ∀ n x, n ≤ step n x) (start : ℕ) : start ≤ values.foldl step start := by
  induction values generalizing start with
  | nil => exact le_rfl
  | cons head tail ih =>
    exact (increases start head).trans (ih (step start head))

private theorem compiled_code_pos : 0 < compiled.codeSlots := by
  change 0 < (IndexedProgram.compile columns (requirements baseline .commonFit)).slots
  simp only [IndexedProgram.compile, emit, List.map_cons, IndexedProgram.slots, List.foldl_cons]
  refine lt_of_lt_of_le ?_ (foldl_ge_start _ _ ?_ _)
  · omega
  · intro slots selector
    omega

private theorem cover_has_section : 0 < coverFixture.1 := by
  let requirement : Requirement := ⟨affine 0 (-X) (by simp), true⟩
  let column : Column := ⟨-X, by simp⟩
  have queried : column ∈ queriedColumns (requirements baseline .commonFit) := by
    unfold queriedColumns
    refine List.mem_flatMap.mpr ⟨.leftTail, by simp [emit], ?_⟩
    change column ∈ List.flatMap _ _
    refine List.mem_flatMap.mpr ⟨requirement, ?_, ?_⟩
    · simp [requirements, geometry, requirement]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self column))
  obtain ⟨index, found⟩ := BranchHeatCoveredDecision.columnList_binds _ column queried
    (by simp [column])
  let i : Fin compiled.columns.size :=
    ⟨index.val, by simpa only [compiled, Compilation.exact, List.size_toArray] using index.isLt⟩
  have same : columns i = column.val := by
    change (columnList (requirements baseline .commonFit)).toArray[index.val] = column.val
    rw [List.getElem_toArray]
    exact found
  have zero : realEval (columns i) 0 = 0 := by simp [same, column, realEval]
  obtain ⟨row, _⟩ := coverFixture.2.root_of_zero zero
  exact (Nat.zero_le _).trans_lt row.isLt

private noncomputable abbrev reconstruction : Plan (Compilation baseline .commonFit) :=
  compileWithFloorSlopes baselineWidths compiler

private theorem bind_pure (value : α) (next : α → Plan β) :
    (pure value : Plan α).bind next = next value := rfl

private theorem reconstruction_slots :
    reconstruction.required.slots = compiled.outputSlots + 2 + slopeScratchSlots := by
  unfold reconstruction compileWithFloorSlopes
  rw [if_pos baseline_edits_admitted]
  simp [Plan.inArena, Plan.required, Plan.collect, collectFrom, multiplyFloorSlope, Plan.perform,
    Bind.bind, Plan.bind, bind_pure, compiler, CheckedPrefix.get, CheckedPrefix.push,
    CheckedPrefix.empty, baseline]
  change max (2 + (UInt64.ofNat compiled.outputSlots).toNat + slopeScratchSlots) 0 =
    compiled.outputSlots + 2 + slopeScratchSlots
  rw [fixture_capacity_exact]
  omega

/-- The profile funds reconstruction and the dense working arrays with live coefficients. -/
private noncomputable def reconstructionAndDense : Profile :=
  let cost := reconstruction.required
  let shape := 10 * compiled.columns.size + denseSlots compiled.columns.size coverFixture.1
  ⟨cost.work + 1, cost.bits, max cost.slots shape⟩

/-- Shape admission accounts for the indexed program alongside those live allocations. -/
theorem baseline_refuses_unfunded_code :
    replay.run reconstructionAndDense =
      .error (.storage .shape (compiled.outputSlots + denseSlots compiled.columns.size coverFixture.1)
        reconstructionAndDense.slots) := by
  have adequate : reconstructionAndDense.Admits reconstruction.required :=
    ⟨Nat.le_add_right _ _, le_rfl, Nat.le_max_left _ _⟩
  have prepared := reconstruction.run_of_admits _ adequate
  rw [reference_reconstruction] at prepared
  unfold replay verifyHeat
  rw [if_pos baseline_edits_admitted, if_pos fixture_rows_admitted, run_bind_ok _ _ _ prepared]
  have short :
      reconstructionAndDense.slots <
        compiled.outputSlots + denseSlots compiled.columns.size coverFixture.1 := by
    have rows := cover_has_section
    have columns : 0 < compiled.columns.size :=
      (Nat.zero_le _).trans_lt (coverFixture.2.records ⟨0, rows⟩).seed.isLt
    have counts := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) columns) rows
    have code := compiled_code_pos
    simp only [reconstructionAndDense, reconstruction_slots, Compilation.outputSlots, denseSlots,
      slopeScratchSlots, max_lt_iff]
    constructor <;> omega
  simp only [withDenseArena, if_pos fixture_columns_admitted, if_pos fixture_rows_admitted,
    Plan.inArena, Plan.run, Profile.debit, Nat.not_lt_zero, short, if_false, if_true]

end Max.BranchHeatBoundedReplay.TranscriptRegression

/-- info: 'Max.BranchHeatBoundedReplay.TranscriptRegression.baseline_replay_realFit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatBoundedReplay.TranscriptRegression.baseline_replay_realFit

/-- info: 'Max.BranchHeatBoundedReplay.TranscriptRegression.baseline_refuses_unfunded_code' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BranchHeatBoundedReplay.TranscriptRegression.baseline_refuses_unfunded_code
