import Navier.Semantics.RadauReserveTail.BenchmarkTail
import Navier.Semantics.RadauTank

/-! The rational scalar benchmark executes on the funded ratio-two publication
contract. Its matrix recurrence agrees with the two successive fine solves, the
coarse solve, and the history update at the tied common boundary. -/

open Matrix
open scoped BigOperators

namespace Navier.Semantics.RadauReserveTail.Benchmark

set_option autoImplicit false

open RadauTank

def coarseHistory (x : Vec) : History := ⟨x 0, x 2, x 4⟩

def fineHistory (x : Vec) : History := ⟨x 1, x 3, x 5⟩

private theorem step_positive : 0 < step := by decide +kernel

/-- Both publication cuts use stage inputs from the same common-boundary history. -/
def frozenPlan (x : Vec) : Plan :=
  Plan.predict step step_positive (coarseHistory x) (fineHistory x)

def coarseStages (v : Vec) : StageWaves := ![v 0, v 1]

def firstFineStages (v : Vec) : StageWaves := ![v 2, v 3]

def secondFineStages (v : Vec) : StageWaves := ![v 4, v 5]

private theorem cons_val_five {α : Type*} {n : ℕ} (a : α) (v : Fin (n + 5) → α) :
    vecCons a v 5 = vecHead (vecTail (vecTail (vecTail (vecTail v)))) := rfl

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four
  Matrix.head_cons Matrix.tail_cons cons_val_five

private theorem sum_stages (v : Vec) :
    ∑ i, v i = v 0 + v 1 + v 2 + v 3 + v 4 + v 5 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change v 0 + (v 1 + (v 2 + (v 3 + (v 4 + (v 5 + 0))))) = _
  ring

private theorem incoming_eq_predict (x : Vec) :
    incoming x = ![(fineHistory x).predict (offsets 0), (fineHistory x).predict (offsets 1),
      (coarseHistory x).predict (offsets 2), (coarseHistory x).predict (offsets 3),
      (coarseHistory x).predict (offsets 4), (coarseHistory x).predict (offsets 5)] := by
  funext i
  simp only [incoming, Matrix.mulVec, dotProduct, sum_stages]
  fin_cases i <;>
    norm_num [incomingMap, lagrange, coarseHistory, fineHistory, History.predict, offsets] <;>
    ring

theorem frozenPlan_eq (x : Vec) :
    frozenPlan x = ⟨step, step_positive, firstFineStages (incoming x),
      ⟨coarseStages (incoming x), secondFineStages (incoming x)⟩⟩ := by
  rw [incoming_eq_predict]
  have coarse : (fun i => (fineHistory x).predict (MultirateWork.radauFullAtNodes.time i)) =
      coarseStages ![(fineHistory x).predict (offsets 0), (fineHistory x).predict (offsets 1),
        (coarseHistory x).predict (offsets 2), (coarseHistory x).predict (offsets 3),
        (coarseHistory x).predict (offsets 4), (coarseHistory x).predict (offsets 5)] := by
    funext i
    fin_cases i <;> rfl
  simp only [frozenPlan, Plan.predict, ← coarse]
  rfl

private theorem stage_energy (v : Vec) :
    energy (step / 2) (firstFineStages v) +
      (energy step (coarseStages v) + energy (step / 2) (secondFineStages v)) =
        step * ∑ i, weights i * (v i) ^ 2 := by
  rw [sum_stages]
  norm_num [energy, MultirateWork.radauFullAtNodes, coarseStages, firstFineStages,
    secondFineStages, weights]
  ring

theorem frozenPlan_due (x : Vec) : (frozenPlan x).due .midpoint = source.reserve x := by
  rw [frozenPlan_eq]
  exact stage_energy (incoming x)

/-- The scalar local equation is the two-stage Radau tableau for `z' = -2*z + v`. -/
def ScalarSolves (h z : ℚ) (v u : StageWaves) : Prop :=
  ∀ i, u i = z + h * (localTableau *ᵥ (v - (2 : ℚ) • u)) i

private def localDet (h : ℚ) : ℚ := 1 + (4 / 3) * h + (2 / 3) * h ^ 2

private theorem localDet_pos {h : ℚ} (hh : 0 < h) : 0 < localDet h := by
  unfold localDet
  positivity

/-- Solve the two local equations from their own initial state and inputs. The
last stage is the stiffly accurate endpoint, and both stages are outgoing waves. -/
def scalarBatch (h z : ℚ) (v : StageWaves) : Publication ℚ StageWaves :=
  let r := fun i => z + h * (localTableau *ᵥ v) i
  let u : StageWaves :=
    ![((1 + h / 2) * r 0 + (h / 6) * r 1) / localDet h,
      ((1 + 5 * h / 6) * r 1 - (3 * h / 2) * r 0) / localDet h]
  ⟨u 1, u⟩

theorem scalarBatch_of_solves {h z : ℚ} {v u : StageWaves} (hh : 0 < h)
    (solved : ScalarSolves h z v u) : scalarBatch h z v = ⟨u 1, u⟩ := by
  have row₀ := solved 0
  have row₁ := solved 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, localTableau] at row₀ row₁
  have stages : u = (scalarBatch h z v).waves := by
    funext i
    fin_cases i
    · change u 0 = _
      simp [scalarBatch, Matrix.mulVec, dotProduct, Fin.sum_univ_two, localTableau]
      apply (eq_div_iff (localDet_pos hh).ne').2
      unfold localDet
      linear_combination (1 + h / 2) * row₀ + (h / 6) * row₁
    · change u 1 = _
      simp [scalarBatch, Matrix.mulVec, dotProduct, Fin.sum_univ_two, localTableau]
      apply (eq_div_iff (localDet_pos hh).ne').2
      unfold localDet
      linear_combination (1 + 5 * h / 6) * row₁ - (3 * h / 2) * row₀
  rw [stages]
  rfl

/-- The same scalar local solver is used at both step lengths. -/
def scalarSolvers : LocalSolvers ℚ ℚ where
  coarse := fun h z v => some (scalarBatch h z v)
  fine := fun h z v => some (scalarBatch h z v)

private theorem outgoing_row (x : Vec) (i : Fin 6) :
    outgoing x i = (initialStageMap *ᵥ x) i +
      step * ∑ j, macroTableau i j * (incoming x j - 2 * outgoing x j) := by
  simpa [Matrix.mulVec, dotProduct] using congrFun (outgoing_equations x) i

private theorem coarse_solves (x : Vec) :
    ScalarSolves step (x 0) (coarseStages (incoming x)) (coarseStages (outgoing x)) := by
  intro i
  fin_cases i
  · have row := outgoing_row x 0
    norm_num [Matrix.mulVec, dotProduct, sum_stages, Fin.sum_univ_two, initialStageMap,
      macroTableau, localTableau, coarseStages] at row ⊢
    linear_combination row
  · have row := outgoing_row x 1
    norm_num [Matrix.mulVec, dotProduct, sum_stages, Fin.sum_univ_two, initialStageMap,
      macroTableau, localTableau, coarseStages] at row ⊢
    linear_combination row

private theorem first_fine_solves (x : Vec) :
    ScalarSolves (step / 2) (x 1) (firstFineStages (incoming x)) (firstFineStages (outgoing x)) := by
  intro i
  fin_cases i
  · have row := outgoing_row x 2
    norm_num [Matrix.mulVec, dotProduct, sum_stages, Fin.sum_univ_two, initialStageMap,
      macroTableau, localTableau, firstFineStages] at row ⊢
    linear_combination row
  · have row := outgoing_row x 3
    norm_num [Matrix.mulVec, dotProduct, sum_stages, Fin.sum_univ_two, initialStageMap,
      macroTableau, localTableau, firstFineStages] at row ⊢
    linear_combination row

private theorem second_fine_solves (x : Vec) :
    ScalarSolves (step / 2) (outgoing x 3) (secondFineStages (incoming x))
      (secondFineStages (outgoing x)) := by
  intro i
  have midpoint := outgoing_row x 3
  norm_num [Matrix.mulVec, dotProduct, sum_stages, initialStageMap, macroTableau, localTableau]
    at midpoint
  fin_cases i
  · have row := outgoing_row x 4
    norm_num [Matrix.mulVec, dotProduct, sum_stages, Fin.sum_univ_two, initialStageMap,
      macroTableau, localTableau, secondFineStages] at row ⊢
    linear_combination row - midpoint
  · have row := outgoing_row x 5
    norm_num [Matrix.mulVec, dotProduct, sum_stages, Fin.sum_univ_two, initialStageMap,
      macroTableau, localTableau, secondFineStages] at row ⊢
    linear_combination row - midpoint

/-- The matrix history at boundary `n`, starting with the Taylor extension. -/
def historyAt (n : ℕ) : Vec := source.state startup n

theorem startup_history : historyAt 0 = ![1, 0, 165 / 128, -5 / 32, 53 / 32, -3 / 8] := by
  apply funext
  decide +kernel

/-- The boundary snapshot carries the signed prefix balance independently of
the history values, including the virtual samples at startup. -/
def snapshotAt (n : ℕ) : Snapshot ℚ ℚ .commonBoundary :=
  ⟨historyAt n 0, historyAt n 1, source.balance startup opening n,
    (source.reserve_nonneg _).trans (all_boundaries_funded.2 n (Set.mem_univ n))⟩

theorem startup_snapshot :
    snapshotAt 0 = ⟨1, 0, opening, all_boundaries_funded.1⟩ := by
  simp only [snapshotAt, startup_history, cons_val_zero, cons_val_one,
    Source.balance, Source.prefixWork_zero, add_zero]

theorem startup_prepare_refuses (s : Snapshot ℚ ℚ .commonBoundary)
    (small : s.storage < opening) :
    prepare scalarSolvers (frozenPlan (historyAt 0)) s = .error s := by
  apply prepare_refuses
  rw [frozenPlan_due]
  change s.storage < source.reserve startup
  rwa [startup_reservation]

theorem window_funded (n : ℕ) :
    (frozenPlan (historyAt n)).due .midpoint ≤ (snapshotAt n).storage := by
  rw [frozenPlan_due]
  exact all_boundaries_funded.2 n (Set.mem_univ n)

def preparedWindow (n : ℕ) : Checkpoint scalarSolvers .midpoint :=
  .prepared ⟨frozenPlan (historyAt n), snapshotAt n, window_funded n⟩

def midpointResult (n : ℕ) : (preparedWindow n).MidpointResult := by
  let x := historyAt n
  refine ⟨⟨outgoing x 3, firstFineStages (outgoing x)⟩, ?_⟩
  change some (scalarBatch (step / 2) (x 1) (frozenPlan x).midpoint) = _
  rw [frozenPlan_eq]
  exact congrArg some (scalarBatch_of_solves (half_pos step_positive) (first_fine_solves x))

def endpointCheckpoint (n : ℕ) : Checkpoint scalarSolvers .endpoint :=
  (preparedWindow n).publishMidpoint (midpointResult n)

theorem midpoint_snapshot (n : ℕ) :
    (endpointCheckpoint n).accepted.coarse = (snapshotAt n).coarse ∧
      (endpointCheckpoint n).accepted.fine = outgoing (historyAt n) 3 ∧
      (endpointCheckpoint n).accepted.storage =
        (snapshotAt n).storage + (preparedWindow n).midpointWork (midpointResult n) :=
  ⟨rfl, rfl, rfl⟩

theorem midpoint_keeps_frozen_plan (n : ℕ) :
    (endpointCheckpoint n).plan = frozenPlan (historyAt n) := rfl

def endpointResult (n : ℕ) : (endpointCheckpoint n).EndpointResult := by
  let x := historyAt n
  refine ⟨⟨outgoing x 1, coarseStages (outgoing x)⟩,
    ⟨outgoing x 5, secondFineStages (outgoing x)⟩, ?_, ?_⟩
  · change some (scalarBatch step (x 0) (frozenPlan x).endpoint.coarse) = _
    rw [frozenPlan_eq]
    exact congrArg some (scalarBatch_of_solves step_positive (coarse_solves x))
  · change some (scalarBatch (step / 2) (outgoing x 3) (frozenPlan x).endpoint.fine) = _
    rw [frozenPlan_eq]
    exact congrArg some (scalarBatch_of_solves (half_pos step_positive) (second_fine_solves x))

private theorem solve_endpoint_eq_some (pending : Checkpoint scalarSolvers .endpoint)
    (finish : pending.EndpointResult) : pending.solveEndpoint = some finish := by
  cases finish with
  | mk coarse fine coarseSolved fineSolved =>
    unfold Checkpoint.solveEndpoint
    split
    · rename_i solvedCoarse solvedFine hc hf
      have sameCoarse : solvedCoarse = coarse := Option.some.inj (hc.symm.trans coarseSolved)
      have sameFine : solvedFine = fine := Option.some.inj (hf.symm.trans fineSolved)
      cases sameCoarse
      cases sameFine
      rfl
    · rename_i failed
      exact (failed coarse fine coarseSolved fineSolved).elim

/-- The two actual receipts add to deposit minus reserve for the accepted waves. -/
theorem window_work (n : ℕ) :
    (preparedWindow n).midpointWork (midpointResult n) +
      (endpointCheckpoint n).endpointWork (endpointResult n) = source.work (historyAt n) := by
  let x := historyAt n
  change (energy (step / 2) (firstFineStages (outgoing x)) - (frozenPlan x).midCharge) +
      ((energy step (coarseStages (outgoing x)) + energy (step / 2) (secondFineStages (outgoing x))) -
        (frozenPlan x).endCharge) = source.deposit x - source.reserve x
  have due := frozenPlan_due x
  change (frozenPlan x).midCharge + (frozenPlan x).endCharge = source.reserve x at due
  have accepted := stage_energy (outgoing x)
  change _ = source.deposit x at accepted
  rw [← due, ← accepted]
  ring

def publishedEndpoint (n : ℕ) : Snapshot ℚ ℚ .commonBoundary :=
  (endpointCheckpoint n).publishEndpoint (endpointResult n)

theorem published_storage (n : ℕ) :
    (publishedEndpoint n).storage = source.balance startup opening (n + 1) := by
  have receipt := (preparedWindow n).window_receipt (midpointResult n) (endpointResult n)
  change (preparedWindow n).midpointWork (midpointResult n) +
    (endpointCheckpoint n).endpointWork (endpointResult n) =
      (publishedEndpoint n).storage - (snapshotAt n).storage at receipt
  rw [window_work] at receipt
  change source.work (historyAt n) =
    (publishedEndpoint n).storage - (opening + source.prefixWork startup n) at receipt
  simp only [Source.balance, Source.prefixWork_succ]
  change (publishedEndpoint n).storage =
    opening + (source.prefixWork startup n + source.work (historyAt n))
  linarith only [receipt]

/-- Shift the common-endpoint samples only after accepting the tied publication. -/
def advanceHistory (x : Vec) (s : Snapshot ℚ ℚ .commonBoundary) : Vec :=
  ![s.coarse, s.fine, x 0, x 1, x 2, x 3]

private theorem source_next (x : Vec) :
    source.next x = ![outgoing x 1, outgoing x 5, x 0, x 1, x 2, x 3] := by
  funext i
  fin_cases i <;> simp [source, transition, outgoing, Matrix.mulVec, dotProduct, sum_stages]

theorem published_history (n : ℕ) :
    advanceHistory (historyAt n) (publishedEndpoint n) = historyAt (n + 1) := by
  change ![outgoing (historyAt n) 1, outgoing (historyAt n) 5, historyAt n 0, historyAt n 1,
    historyAt n 2, historyAt n 3] = source.next (historyAt n)
  exact (source_next _).symm

theorem published_snapshot (n : ℕ) : publishedEndpoint n = snapshotAt (n + 1) := by
  have history := published_history n
  have coarse : (publishedEndpoint n).coarse = (snapshotAt (n + 1)).coarse := congrFun history 0
  have fine : (publishedEndpoint n).fine = (snapshotAt (n + 1)).fine := congrFun history 1
  have storage : (publishedEndpoint n).storage = (snapshotAt (n + 1)).storage :=
    published_storage n
  generalize publishedEndpoint n = accepted at *
  generalize snapshotAt (n + 1) = next at *
  cases accepted
  cases next
  simp_all

/-- The original frozen plan is accepted at every indexed benchmark boundary.
The resolved midpoint feeds the second fine solve, and the tied publication
produces the next boundary snapshot and its common-endpoint history. -/
theorem window_publishes (n : ℕ) :
    prepare scalarSolvers (frozenPlan (historyAt n)) (snapshotAt n) = .ok (preparedWindow n) ∧
      (preparedWindow n).resolveMidpoint (preparedWindow n).solveMidpoint =
        .ok (endpointCheckpoint n) ∧
      (endpointCheckpoint n).resolveEndpoint (endpointCheckpoint n).solveEndpoint =
        .ok (snapshotAt (n + 1)) ∧
      advanceHistory (historyAt n) (snapshotAt (n + 1)) = historyAt (n + 1) := by
  refine ⟨prepare_accepts _ _ _ (window_funded n), ?_, ?_, ?_⟩
  · rw [(preparedWindow n).solveMidpoint_eq_some (midpointResult n)]
    rfl
  · rw [solve_endpoint_eq_some _ (endpointResult n)]
    exact congrArg Except.ok (published_snapshot n)
  · rw [← published_snapshot]
    exact published_history n

/-- info: 'Navier.Semantics.RadauReserveTail.Benchmark.frozenPlan_due' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frozenPlan_due

/-- info: 'Navier.Semantics.RadauReserveTail.Benchmark.startup_prepare_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms startup_prepare_refuses

/-- info: 'Navier.Semantics.RadauReserveTail.Benchmark.window_publishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_publishes

end Navier.Semantics.RadauReserveTail.Benchmark
