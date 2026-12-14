import Navier.Semantics.RadauNeutralLeaf
import Navier.Semantics.QuantizedWork.Ledger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A scalar controller at macro length `1/2`. Its three integer
batches decode to exact rational stages for `z' = v - z`, with outgoing wave
`z`. A dyadic wave unit gives dyadic states and receipts. The finite ledger
settles the frozen-input debits and checked publication credits at each cut. -/

namespace Navier.Semantics.QuantizedWork.ScalarControl

set_option autoImplicit false

open RadauTank (StageWaves Snapshot Publication LocalSolvers Checkpoint)

def next (j : ℤ) : ℤ := j.tdiv 2

def difference (j : ℤ) : ℤ := j - next j

def decode (ε : ℚ) (word : ℤ) : ℚ := ε * word

def deviation (ε : ℚ) (j : ℤ) : ℚ := decode ε (6 * j)

def decrement (ε : ℚ) (j : ℤ) : ℚ := deviation ε j - deviation ε (next j)

/-- An integer batch records its start, the two stage outputs, and their common derivative. -/
structure Batch where
  start : ℤ
  first : ℤ
  last : ℤ
  slope : ℤ

def coarse (m j : ℤ) : Batch :=
  ⟨m + 6 * j, m + 6 * j - 2 * difference j, m + 6 * next j, -12 * difference j⟩

def firstFine (m j : ℤ) : Batch :=
  ⟨m - 6 * j, m - 6 * j + difference j, m - 6 * j + 3 * difference j, 12 * difference j⟩

def secondFine (m j : ℤ) : Batch :=
  ⟨m - 6 * j + 3 * difference j, m - 6 * j + 4 * difference j,
    m - 6 * next j, 12 * difference j⟩

def Batch.outputs (b : Batch) (ε : ℚ) : StageWaves :=
  ![decode ε b.first, decode ε b.last]

def Batch.inputs (b : Batch) (ε : ℚ) : StageWaves :=
  ![decode ε (b.first + b.slope), decode ε (b.last + b.slope)]

def Batch.publication (b : Batch) (ε : ℚ) : Publication ℚ StageWaves :=
  ⟨decode ε b.last, b.outputs ε⟩

structure Batch.ConstantAt (b : Batch) (h : ℚ) : Prop where
  first : (b.first : ℚ) = b.start + h * b.slope / 3
  last : (b.last : ℚ) = b.start + h * b.slope

theorem coarse_constant (m j : ℤ) : (coarse m j).ConstantAt (1 / 2) := by
  constructor <;> simp only [coarse, difference] <;> push_cast <;> ring

theorem firstFine_constant (m j : ℤ) : (firstFine m j).ConstantAt (1 / 4) := by
  constructor <;> simp only [firstFine] <;> push_cast <;> ring

theorem secondFine_constant (m j : ℤ) : (secondFine m j).ConstantAt (1 / 4) := by
  constructor <;> simp only [secondFine, difference] <;> push_cast <;> ring

theorem Batch.input_sub_output (b : Batch) (ε : ℚ) (i : Fin 2) :
    b.inputs ε i - b.outputs ε i = decode ε b.slope := by
  fin_cases i
  · change decode ε (b.first + b.slope) - decode ε b.first = decode ε b.slope
    simp only [decode, Int.cast_add]
    ring
  · change decode ε (b.last + b.slope) - decode ε b.last = decode ε b.slope
    simp only [decode, Int.cast_add]
    ring

/-- The exact two rows of the implicit Radau IIA solve with frozen incoming waves. -/
def StageEquations (h x : ℚ) (v z : StageWaves) : Prop :=
  z 0 = x + h * (5 / 12 * (v 0 - z 0) - 1 / 12 * (v 1 - z 1)) ∧
  z 1 = x + h * (3 / 4 * (v 0 - z 0) + 1 / 4 * (v 1 - z 1))

theorem Batch.ConstantAt.stageEquations {b : Batch} {h : ℚ} (valid : b.ConstantAt h) (ε : ℚ) :
    StageEquations h (decode ε b.start) (b.inputs ε) (b.outputs ε) := by
  unfold StageEquations
  rw [b.input_sub_output ε 0, b.input_sub_output ε 1]
  constructor
  · change decode ε b.first = _
    unfold decode
    rw [valid.first]
    ring
  · change decode ε b.last = _
    unfold decode
    rw [valid.last]
    ring

/-- Solve on the actual predecessor and supplied inputs. The last Radau node is the endpoint. -/
def localSolve (h x : ℚ) (v : StageWaves) : Option (Publication ℚ StageWaves) :=
  if 0 < h then
    let last := RadauNeutralLeaf.localEndpoint h x (v 0) (v 1)
    let first := (x + h * (5 / 12 * v 0 - 1 / 12 * (v 1 - last))) / (1 + 5 * h / 12)
    some ⟨last, ![first, last]⟩
  else none

theorem localSolve_eq_of_stages {h x : ℚ} {v z : StageWaves} (hh : 0 < h)
    (equations : StageEquations h x v z) : localSolve h x v = some ⟨z 1, z⟩ := by
  obtain ⟨first, last⟩ := equations
  have last_eq : z 1 = RadauNeutralLeaf.localEndpoint h x (v 0) (v 1) :=
    RadauNeutralLeaf.localEndpoint_of_stages hh.le
      (by simpa only [sub_eq_add_neg, add_comm (v 0), add_comm (v 1)] using first)
      (by simpa only [sub_eq_add_neg, add_comm (v 0), add_comm (v 1)] using last)
  have first_eq :
      (x + h * (5 / 12 * v 0 - 1 / 12 * (v 1 - z 1))) / (1 + 5 * h / 12) = z 0 := by
    apply (div_eq_iff (show (1 + 5 * h / 12) ≠ 0 by positivity)).mpr
    linear_combination -first
  simp only [localSolve, hh, if_true, ← last_eq, first_eq]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem Batch.ConstantAt.solved {b : Batch} {h : ℚ} (valid : b.ConstantAt h) (hh : 0 < h) (ε : ℚ) :
    localSolve h (decode ε b.start) (b.inputs ε) = some (b.publication ε) :=
  localSolve_eq_of_stages hh (valid.stageEquations ε)

def solvers : LocalSolvers ℚ ℚ := ⟨localSolve, localSolve⟩

private theorem energy_eq (h : ℚ) (u : StageWaves) :
    RadauTank.energy h u = h * (3 / 4 * u 0 ^ 2 + 1 / 4 * u 1 ^ 2) := rfl

def Batch.work (b : Batch) (ε h : ℚ) : ℚ :=
  RadauTank.energy h (b.outputs ε) - RadauTank.energy h (b.inputs ε)

theorem Batch.ConstantAt.passivity_balance {b : Batch} {h : ℚ} (valid : b.ConstantAt h) (ε : ℚ) :
    (b.publication ε).state ^ 2 - (decode ε b.start) ^ 2 + b.work ε h =
      -(h * (decode ε b.slope) ^ 2) := by
  simp only [publication, work, energy_eq, inputs, outputs, Matrix.cons_val_zero,
    Matrix.cons_val_one, decode, Int.cast_add]
  rw [valid.first, valid.last]
  ring

theorem Batch.ConstantAt.passive {b : Batch} {h : ℚ} (valid : b.ConstantAt h)
    (hh : 0 ≤ h) (ε : ℚ) :
    (b.publication ε).state ^ 2 - (decode ε b.start) ^ 2 + b.work ε h ≤ 0 := by
  rw [valid.passivity_balance]
  exact neg_nonpos.mpr (mul_nonneg hh (sq_nonneg _))

/-- All three wave pairs are fixed before the first local solve. -/
def plan (ε : ℚ) (m j : ℤ) : RadauTank.Plan :=
  ⟨1 / 2, by decide +kernel, (firstFine m j).inputs ε,
    ⟨(coarse m j).inputs ε, (secondFine m j).inputs ε⟩⟩

def work (ε : ℚ) (m j : ℤ) : ℚ :=
  (firstFine m j).work ε (1 / 4) + ((coarse m j).work ε (1 / 2) +
    (secondFine m j).work ε (1 / 4))

theorem work_eq (ε : ℚ) (m j : ℤ) :
    work ε m j = 2 * decrement ε j * (deviation ε j + deviation ε (next j)) -
      4 * decrement ε j ^ 2 := by
  simp only [work, Batch.work, energy_eq, Batch.inputs, Batch.outputs, Matrix.cons_val_zero,
    Matrix.cons_val_one, coarse, firstFine, secondFine, difference, decrement, deviation, decode]
  push_cast
  ring

theorem reservation_eq (ε : ℚ) (m j : ℤ) :
    (plan ε m j).due .midpoint =
      (decode ε m) ^ 2 + (deviation ε j) ^ 2 -
        5 * deviation ε j * decrement ε j + 19 / 3 * decrement ε j ^ 2 := by
  simp only [plan, RadauTank.Plan.due, RadauTank.Plan.midCharge, RadauTank.Plan.endCharge,
    RadauTank.EndpointWaves.energy, energy_eq, Batch.inputs, Matrix.cons_val_zero,
    Matrix.cons_val_one, coarse, firstFine, secondFine, difference, decrement, deviation, decode]
  push_cast
  ring

@[simp] theorem next_zero : next 0 = 0 := Int.zero_tdiv 2

@[simp] theorem next_neg (j : ℤ) : next (-j) = -next j := Int.neg_tdiv _ _

theorem next_rank (j : ℤ) : (next j).natAbs = j.natAbs / 2 := Int.natAbs_tdiv _ _

theorem next_rank_strict {j : ℤ} (moving : j ≠ 0) : (next j).natAbs < j.natAbs := by
  rw [next_rank]
  exact Nat.div_lt_self (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr moving)) (by decide)

private theorem next_of_nonneg {j : ℤ} (nonneg : 0 ≤ j) : next j = j / 2 :=
  Int.tdiv_eq_ediv_of_nonneg nonneg

private theorem work_factor (ε : ℚ) (m j : ℤ) :
    work ε m j = 72 * ε ^ 2 * ((j : ℚ) - next j) * (3 * (next j : ℚ) - j) := by
  rw [work_eq]
  simp only [decrement, deviation, decode, Int.cast_mul, Int.cast_ofNat]
  ring

theorem last_work (ε : ℚ) (m : ℤ) {j : ℤ} (last : j.natAbs = 1) :
    work ε m j = -(72 * ε ^ 2) := by
  rcases Int.natAbs_eq_iff.mp last with hj | hj
  · rw [hj, work_factor, show next ↑(1 : ℕ) = 0 by decide +kernel]
    norm_num
  · rw [hj, work_factor, show next (-↑(1 : ℕ)) = 0 by decide +kernel]
    norm_num

theorem work_zero (ε : ℚ) (m : ℤ) : work ε m 0 = 0 := by
  simp [work_factor]

private theorem work_neg (ε : ℚ) (m j : ℤ) : work ε m (-j) = work ε m j := by
  simp only [work_factor, next_neg, Int.cast_neg]
  ring

private theorem work_nonneg_of_nonneg (ε : ℚ) (m j : ℤ) (nonneg : 0 ≤ j)
    (other : j.natAbs ≠ 1) : 0 ≤ work ε m j := by
  have not_one : j ≠ 1 := by
    rintro rfl
    exact other rfl
  have first : 0 ≤ j - next j := by rw [next_of_nonneg nonneg]; omega
  have last : 0 ≤ 3 * next j - j := by rw [next_of_nonneg nonneg]; omega
  rw [work_factor]
  exact mul_nonneg (mul_nonneg (by positivity) (by exact_mod_cast first))
    (by exact_mod_cast last)

theorem work_nonneg (ε : ℚ) (m j : ℤ) (other : j.natAbs ≠ 1) : 0 ≤ work ε m j := by
  by_cases nonneg : 0 ≤ j
  · exact work_nonneg_of_nonneg ε m j nonneg other
  · rw [← work_neg ε m j]
    exact work_nonneg_of_nonneg ε m (-j) (by omega) (by simpa only [Int.natAbs_neg] using other)

theorem work_negative_iff {ε : ℚ} (nonzero : ε ≠ 0) (m j : ℤ) :
    work ε m j < 0 ↔ j.natAbs = 1 := by
  constructor
  · intro negative
    by_contra other
    exact (work_nonneg ε m j other).not_gt negative
  · intro last
    rw [last_work ε m last]
    exact neg_neg_of_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero nonzero))

/-- A moving state carries the single last-transition payment. -/
def potential (ε : ℚ) (j : ℤ) : ℚ :=
  if j = 0 then 0 else 72 * ε ^ 2

theorem potential_nonneg (ε : ℚ) (j : ℤ) : 0 ≤ potential ε j := by
  unfold potential
  split <;> positivity

theorem work_pays_potential (ε : ℚ) (m j : ℤ) :
    potential ε (next j) ≤ potential ε j + work ε m j := by
  by_cases moving : j = 0
  · subst j
    simp [potential, work_zero]
  by_cases stops : next j = 0
  · have last : j.natAbs = 1 := by
      have half := next_rank j
      rw [stops, Int.natAbs_zero] at half
      have nonzero := Int.natAbs_ne_zero.mpr moving
      omega
    rw [last_work ε m last]
    simp [potential, moving, stops]
  · have other : j.natAbs ≠ 1 := by
      intro last
      exact stops (Int.natAbs_eq_zero.mp (by rw [next_rank, last]))
    simpa only [potential, if_neg moving, if_neg stops, le_add_iff_nonneg_right] using
      work_nonneg ε m j other

private theorem reservation_neg (ε : ℚ) (m j : ℤ) :
    (plan ε m (-j)).due .midpoint = (plan ε m j).due .midpoint := by
  simp only [reservation_eq, decrement, deviation, decode, next_neg, Int.cast_mul,
    Int.cast_ofNat, Int.cast_neg]
  ring

private theorem reservation_le_of_nonneg (ε : ℚ) (m j : ℤ) (nonneg : 0 ≤ j) :
    (plan ε m j).due .midpoint ≤ (decode ε m) ^ 2 + 7 / 3 * (deviation ε j) ^ 2 := by
  have next_nonneg : 0 ≤ next j := Int.tdiv_nonneg nonneg (by decide)
  have difference_nonneg : 0 ≤ difference j := by
    unfold difference
    rw [next_of_nonneg nonneg]
    omega
  have q : (0 : ℚ) ≤ next j := by exact_mod_cast next_nonneg
  have a : (0 : ℚ) ≤ j := by exact_mod_cast nonneg
  have d : (0 : ℚ) ≤ difference j := by exact_mod_cast difference_nonneg
  apply sub_nonneg.mp
  calc
    _ = (6 * ε) ^ 2 * (next j : ℚ) * (4 / 3 * (j : ℚ) + 19 / 3 * (difference j : ℚ)) := by
      simp only [reservation_eq, decrement, deviation, decode, difference, Int.cast_mul,
        Int.cast_ofNat, Int.cast_sub]
      ring
    _ ≥ 0 := mul_nonneg (mul_nonneg (sq_nonneg _) q) (by positivity)

theorem reservation_le_deviation (ε : ℚ) (m j : ℤ) :
    (plan ε m j).due .midpoint ≤ (decode ε m) ^ 2 + 7 / 3 * (deviation ε j) ^ 2 := by
  by_cases nonneg : 0 ≤ j
  · exact reservation_le_of_nonneg ε m j nonneg
  · have bound := reservation_le_of_nonneg ε m (-j) (by omega)
    have same : (deviation ε (-j)) ^ 2 = (deviation ε j) ^ 2 := by
      simp only [deviation, decode, Int.cast_mul, Int.cast_ofNat, Int.cast_neg]
      ring
    exact reservation_neg ε m j ▸ same ▸ bound

def reservationCeiling (ε : ℚ) (m : ℤ) (bound : ℕ) : ℚ :=
  (decode ε m) ^ 2 + 7 / 3 * (deviation ε bound) ^ 2

private theorem deviation_sq_le (ε : ℚ) (j : ℤ) {bound : ℕ} (within : j.natAbs ≤ bound) :
    (deviation ε j) ^ 2 ≤ (deviation ε bound) ^ 2 := by
  have same : (j : ℚ) ^ 2 = (j.natAbs : ℚ) ^ 2 := by
    rcases Int.natAbs_eq j with positive | negative
    · have cast_eq : (j : ℚ) = (j.natAbs : ℚ) := by
        simpa only [Int.cast_natCast] using congrArg (fun i : ℤ => (i : ℚ)) positive
      exact congrArg (fun i : ℚ => i ^ 2) cast_eq
    · have cast_eq : (j : ℚ) = -(j.natAbs : ℚ) := by
        simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (fun i : ℤ => (i : ℚ)) negative
      rw [cast_eq, neg_sq]
  have square_le : (j : ℚ) ^ 2 ≤ (bound : ℚ) ^ 2 := by
    rw [same]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast within) _
  calc
    _ = (ε * 6) ^ 2 * (j : ℚ) ^ 2 := by simp only [deviation, decode, Int.cast_mul, Int.cast_ofNat]; ring
    _ ≤ (ε * 6) ^ 2 * (bound : ℚ) ^ 2 := mul_le_mul_of_nonneg_left square_le (sq_nonneg _)
    _ = _ := by simp only [deviation, decode, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]; ring

theorem reservation_le_ceiling (ε : ℚ) (m j : ℤ) {bound : ℕ} (within : j.natAbs ≤ bound) :
    (plan ε m j).due .midpoint ≤ reservationCeiling ε m bound := by
  have bounded := deviation_sq_le ε j within
  have reservation := reservation_le_deviation ε m j
  unfold reservationCeiling
  linarith only [bounded, reservation]

theorem reservation_zero (ε : ℚ) (m : ℤ) :
    (plan ε m 0).due .midpoint = (decode ε m) ^ 2 := by
  simp [reservation_eq, decrement, deviation, decode]

/-- The common-boundary state after a specified number of completed windows. -/
def orbit (j : ℤ) : ℕ → ℤ
  | 0 => j
  | n + 1 => next (orbit j n)

theorem orbit_rank (j : ℤ) (n : ℕ) : (orbit j n).natAbs = j.natAbs / 2 ^ n := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    rw [orbit, next_rank, ih, Nat.div_div_eq_div_mul, pow_succ]

theorem orbit_rank_le (j : ℤ) (n : ℕ) : (orbit j n).natAbs ≤ j.natAbs := by
  rw [orbit_rank]
  exact Nat.div_le_self _ _

theorem orbit_zero_of_lt_power {j : ℤ} {n : ℕ} (small : j.natAbs < 2 ^ n) :
    orbit j n = 0 :=
  Int.natAbs_eq_zero.mp (by rw [orbit_rank, Nat.div_eq_of_lt small])

theorem orbit_eventually_zero (j : ℤ) : ∃ n, orbit j n = 0 :=
  ⟨j.natAbs, orbit_zero_of_lt_power Nat.lt_two_pow_self⟩

def boundary (ε : ℚ) (m j : ℤ) (storage : ℚ) (nonneg : 0 ≤ storage) :
    Snapshot ℚ ℚ .commonBoundary :=
  ⟨decode ε (coarse m j).start, decode ε (firstFine m j).start, storage, nonneg⟩

theorem boundary_sum (ε : ℚ) (m j : ℤ) (storage : ℚ) (nonneg : 0 ≤ storage) :
    (boundary ε m j storage nonneg).coarse + (boundary ε m j storage nonneg).fine =
      2 * decode ε m := by
  simp only [boundary, coarse, firstFine, decode]
  push_cast
  ring

private theorem fineStep_eq : (1 / 2 : ℚ) / 2 = 1 / 4 := by decide +kernel

section Window

variable {ε : ℚ} {m j : ℤ} {storage : ℚ} (funded : (plan ε m j).due .midpoint ≤ storage)

def start : Checkpoint solvers .midpoint :=
  .prepared ⟨plan ε m j, boundary ε m j storage ((plan ε m j).due_nonneg .midpoint |>.trans funded),
    funded⟩

def midpointResult : (start funded).MidpointResult :=
  ⟨(firstFine m j).publication ε, by
    change localSolve ((1 / 2 : ℚ) / 2) (decode ε (firstFine m j).start) ((firstFine m j).inputs ε) = _
    rw [fineStep_eq]
    exact (firstFine_constant m j).solved (by decide +kernel) ε⟩

def pending : Checkpoint solvers .endpoint :=
  (start funded).publishMidpoint (midpointResult funded)

def endpointResult : (pending funded).EndpointResult :=
  ⟨(coarse m j).publication ε, (secondFine m j).publication ε,
    (coarse_constant m j).solved (by decide +kernel) ε,
    by
      change localSolve ((1 / 2 : ℚ) / 2) (decode ε (secondFine m j).start)
        ((secondFine m j).inputs ε) = _
      rw [fineStep_eq]
      exact (secondFine_constant m j).solved (by decide +kernel) ε⟩

def settled : Snapshot ℚ ℚ .commonBoundary :=
  (pending funded).publishEndpoint (endpointResult funded)

/-- Each cut has its gross debit before its outgoing waves enter the tank. -/
theorem precredit_funding :
    (plan ε m j).midCharge + (plan ε m j).endCharge ≤ (start funded).accepted.storage ∧
    (plan ε m j).endCharge ≤ (pending funded).accepted.storage :=
  ⟨funded, (pending funded).funded⟩

/-- The midpoint spends its allocation and leaves the tied debit held even before midpoint credit. -/
theorem reservation_retains_endpoint :
    (plan ε m j).due .midpoint - (plan ε m j).midCharge = (pending funded).plan.due .endpoint ∧
    (pending funded).plan.due .endpoint ≤ (start funded).accepted.storage - (plan ε m j).midCharge := by
  change (plan ε m j).midCharge + (plan ε m j).endCharge - (plan ε m j).midCharge =
    (plan ε m j).endCharge ∧ (plan ε m j).endCharge ≤ storage - (plan ε m j).midCharge
  have opening : (plan ε m j).midCharge + (plan ε m j).endCharge ≤ storage := funded
  constructor <;> linarith only [opening]

theorem midpoint_accepts :
    (start funded).resolveMidpoint (start funded).solveMidpoint = .ok (pending funded) := by
  rw [(start funded).solveMidpoint_eq_some (midpointResult funded)]
  rfl

theorem endpoint_solved : (pending funded).solveEndpoint = some (endpointResult funded) := by
  have coarseSolved := (endpointResult funded).coarseSolved
  have fineSolved := (endpointResult funded).fineSolved
  unfold Checkpoint.solveEndpoint
  split
  · rename_i coarse fine hc hf
    cases Option.some.inj (hc.symm.trans coarseSolved)
    cases Option.some.inj (hf.symm.trans fineSolved)
    rfl
  · simp [coarseSolved, fineSolved] at *

theorem endpoint_accepts :
    (pending funded).resolveEndpoint (pending funded).solveEndpoint = .ok (settled funded) := by
  rw [endpoint_solved]
  rfl

theorem prepare_accepts :
    RadauTank.prepare solvers (plan ε m j) (start funded).accepted = .ok (start funded) :=
  RadauTank.prepare_accepts _ _ _ funded

theorem midpoint_state :
    (pending funded).accepted.coarse = decode ε (m + 6 * j) ∧
    (pending funded).accepted.fine = decode ε (m - 6 * j + 3 * difference j) :=
  ⟨rfl, rfl⟩

theorem midpoint_balance :
    (pending funded).accepted.storage = storage + (firstFine m j).work ε (1 / 4) := by
  change storage + (firstFine m j).work ε ((1 / 2 : ℚ) / 2) = _
  rw [fineStep_eq]

/-- Stopping at the asynchronous midpoint returns its published fine state and the old coarse state. -/
theorem stop_at_midpoint :
    (pending funded).cancel.coarse = decode ε (m + 6 * j) ∧
    (pending funded).cancel.fine = decode ε (m - 6 * j + 3 * difference j) ∧
    (pending funded).cancel.storage = storage + (firstFine m j).work ε (1 / 4) :=
  ⟨(midpoint_state funded).1, (midpoint_state funded).2, midpoint_balance funded⟩

theorem settled_balance : (settled funded).storage = storage + work ε m j := by
  change (pending funded).accepted.storage + (pending funded).endpointWork (endpointResult funded) = _
  rw [midpoint_balance]
  change storage + (firstFine m j).work ε (1 / 4) +
    (RadauTank.energy (1 / 2) ((coarse m j).outputs ε) +
      RadauTank.energy ((1 / 2 : ℚ) / 2) ((secondFine m j).outputs ε) -
      (RadauTank.energy (1 / 2) ((coarse m j).inputs ε) +
        RadauTank.energy ((1 / 2 : ℚ) / 2) ((secondFine m j).inputs ε))) = _
  rw [fineStep_eq]
  unfold work Batch.work
  ring

theorem settled_boundary (nonneg : 0 ≤ storage + work ε m j) :
    settled funded = boundary ε m (next j) (storage + work ε m j) nonneg := by
  have balance := settled_balance funded
  change (⟨decode ε (m + 6 * next j), decode ε (m - 6 * next j), _, _⟩ :
    Snapshot ℚ ℚ .commonBoundary) = ⟨decode ε (m + 6 * next j), decode ε (m - 6 * next j), _, _⟩
  congr 1

theorem settled_invariant :
    (settled funded).coarse + (settled funded).fine = 2 * decode ε m := by
  rw [settled_boundary funded (settled_balance funded ▸ (settled funded).storage_nonneg)]
  exact boundary_sum _ _ _ _ _

theorem midpoint_passive :
    (pending funded).accepted.storage + (pending funded).accepted.coarse ^ 2 +
        (pending funded).accepted.fine ^ 2 ≤
      storage + (start funded).accepted.coarse ^ 2 + (start funded).accepted.fine ^ 2 := by
  have physical := (firstFine_constant m j).passive (by decide +kernel) ε
  rw [midpoint_balance]
  change _ + (decode ε (coarse m j).start) ^ 2 + ((firstFine m j).publication ε).state ^ 2 ≤
    storage + (decode ε (coarse m j).start) ^ 2 + (decode ε (firstFine m j).start) ^ 2
  linarith only [physical]

theorem settled_energy :
    (settled funded).storage + (settled funded).coarse ^ 2 + (settled funded).fine ^ 2 +
        4 * decrement ε j ^ 2 =
      storage + (start funded).accepted.coarse ^ 2 + (start funded).accepted.fine ^ 2 := by
  rw [settled_balance, work_eq]
  change _ + (decode ε (m + 6 * next j)) ^ 2 + (decode ε (m - 6 * next j)) ^ 2 + _ =
    storage + (decode ε (m + 6 * j)) ^ 2 + (decode ε (m - 6 * j)) ^ 2
  simp only [decrement, deviation, decode, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  ring

end Window

/-- The gross reservation ceiling and the entire transient loss. -/
def safeDeposit (ε : ℚ) (m : ℤ) (bound : ℕ) : ℚ :=
  reservationCeiling ε m bound + 72 * ε ^ 2

def balanceAt (ε : ℚ) (m j : ℤ) (initial : ℚ) (n : ℕ) : ℚ :=
  RadauTank.storageAt initial (fun i => work ε m (orbit j i)) n

theorem balanceAt_succ (ε : ℚ) (m j : ℤ) (initial : ℚ) (n : ℕ) :
    balanceAt ε m j initial (n + 1) =
      balanceAt ε m j initial n + work ε m (orbit j n) := by
  simp only [balanceAt, RadauTank.storageAt, Finset.sum_range_succ, add_assoc]

theorem balance_pays_potential {ε : ℚ} {m j : ℤ} {initial : ℚ} {bound : ℕ}
    (deposited : safeDeposit ε m bound ≤ initial) (n : ℕ) :
    reservationCeiling ε m bound + potential ε (orbit j n) ≤ balanceAt ε m j initial n := by
  induction n with
  | zero =>
    have cap : potential ε j ≤ 72 * ε ^ 2 := by
      unfold potential
      split
      · positivity
      · exact le_rfl
    simp only [safeDeposit] at deposited
    simp only [orbit, balanceAt, RadauTank.storageAt, Finset.range_zero, Finset.sum_empty, add_zero]
    linarith only [cap, deposited]
  | succ n ih =>
    rw [balanceAt_succ, orbit]
    linarith only [ih, work_pays_potential ε m (orbit j n)]

theorem balance_physical_bound (ε : ℚ) (m j : ℤ) (initial : ℚ) (n : ℕ) :
    balanceAt ε m j initial n + 2 * deviation ε (orbit j n) ^ 2 ≤
      initial + 2 * deviation ε j ^ 2 := by
  induction n with
  | zero => simp [balanceAt, RadauTank.storageAt, orbit]
  | succ n ih =>
    rw [balanceAt_succ, orbit, work_eq]
    unfold decrement
    nlinarith only [ih, sq_nonneg (deviation ε (orbit j n) - deviation ε (next (orbit j n)))]

private theorem boundary_physical_energy (ε : ℚ) (m j : ℤ) (storage : ℚ) (nonneg : 0 ≤ storage) :
    (boundary ε m j storage nonneg).coarse ^ 2 + (boundary ε m j storage nonneg).fine ^ 2 =
      2 * (decode ε m) ^ 2 + 2 * (deviation ε j) ^ 2 := by
  simp only [boundary, coarse, firstFine, deviation, decode, Int.cast_add, Int.cast_sub,
    Int.cast_mul, Int.cast_ofNat]
  ring

def acceptedBalanceCeiling (ε : ℚ) (m : ℤ) (bound : ℕ) (initial : ℚ) : ℚ :=
  initial + 2 * (decode ε m) ^ 2 + 2 * (deviation ε bound) ^ 2

section Trace

variable {ε : ℚ} {m j : ℤ} {initial : ℚ} {bound : ℕ}
theorem traceFunding (within : j.natAbs ≤ bound)
    (deposited : safeDeposit ε m bound ≤ initial) (n : ℕ) :
    (plan ε m (orbit j n)).due .midpoint ≤ balanceAt ε m j initial n := by
  have ceiling := reservation_le_ceiling ε m (orbit j n) ((orbit_rank_le j n).trans within)
  exact ceiling.trans (le_trans (le_add_of_nonneg_right (potential_nonneg ε (orbit j n)))
    (balance_pays_potential (j := j) deposited n))

private theorem boundary_eq_of_balance {ε : ℚ} {m j : ℤ} {a b : ℚ}
    {ha : 0 ≤ a} {hb : 0 ≤ b} (same : a = b) :
    boundary ε m j a ha = boundary ε m j b hb := by
  cases same
  rfl

variable (within : j.natAbs ≤ bound) (deposited : safeDeposit ε m bound ≤ initial)

theorem trace_continues (n : ℕ) :
    settled (traceFunding within deposited n) =
      (start (traceFunding within deposited (n + 1))).accepted := by
  let funded := traceFunding within deposited n
  have nonneg := settled_balance funded ▸ (settled funded).storage_nonneg
  refine (settled_boundary funded nonneg).trans ?_
  apply boundary_eq_of_balance
  exact (balanceAt_succ ε m j initial n).symm

/-- The actual midpoint and grouped endpoint solves accept at every finite prefix.
The grouped endpoint is the next window's common predecessor. -/
theorem trace_accepts (n : ℕ) :
    let ready := start (traceFunding within deposited n)
    let midway := pending (traceFunding within deposited n)
    let successor := start (traceFunding within deposited (n + 1))
    RadauTank.prepare solvers ready.plan ready.accepted = .ok ready ∧
      ready.resolveMidpoint ready.solveMidpoint = .ok midway ∧
      midway.resolveEndpoint midway.solveEndpoint = .ok successor.accepted := by
  dsimp only
  refine ⟨prepare_accepts _, midpoint_accepts _, ?_⟩
  rw [← trace_continues within deposited n]
  exact endpoint_accepts _

theorem trace_midpoint_balance_le (n : ℕ) :
    (pending (traceFunding within deposited n)).accepted.storage ≤
      acceptedBalanceCeiling ε m bound initial := by
  let funded := traceFunding within deposited n
  have previous := balance_physical_bound ε m j initial n
  have start_energy :
      (start funded).accepted.coarse ^ 2 + (start funded).accepted.fine ^ 2 =
        2 * (decode ε m) ^ 2 + 2 * (deviation ε (orbit j n)) ^ 2 :=
    boundary_physical_energy _ _ _ _ _
  have passivity := midpoint_passive funded
  have coarse_nonneg := sq_nonneg (pending funded).accepted.coarse
  have fine_nonneg := sq_nonneg (pending funded).accepted.fine
  have bounded := deviation_sq_le ε j within
  unfold acceptedBalanceCeiling
  linarith only [previous, start_energy, passivity, coarse_nonneg, fine_nonneg, bounded]

theorem trace_common_balance_le (n : ℕ) :
    (start (traceFunding within deposited n)).accepted.storage ≤
      initial + 2 * (deviation ε bound) ^ 2 := by
  change balanceAt ε m j initial n ≤ _
  linarith only [balance_physical_bound ε m j initial n, sq_nonneg (deviation ε (orbit j n)),
    deviation_sq_le ε j within]

end Trace

theorem stationary_batches (m : ℤ) :
    coarse m 0 = ⟨m, m, m, 0⟩ ∧ firstFine m 0 = ⟨m, m, m, 0⟩ ∧
      secondFine m 0 = ⟨m, m, m, 0⟩ := by
  simp [coarse, firstFine, secondFine, difference]

theorem orbit_stays_zero {j : ℤ} {n : ℕ} (zero : orbit j n = 0) (extra : ℕ) :
    orbit j (n + extra) = 0 := by
  induction extra with
  | zero => exact zero
  | succ k ih => rw [Nat.add_succ, orbit, ih, next_zero]

theorem stationary_balance (ε : ℚ) (m j : ℤ) (initial : ℚ) {n : ℕ}
    (zero : orbit j n = 0) (extra : ℕ) :
    balanceAt ε m j initial (n + extra) = balanceAt ε m j initial n := by
  induction extra with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, balanceAt_succ, orbit_stays_zero zero k, work_zero, add_zero, ih]

section EnergyUnits

/-- Exact energy unit induced by the two Radau step lengths. -/
def energyUnit (ε : ℚ) : ℚ := ε ^ 2 / 16

theorem energyUnit_pos {ε : ℚ} (nonzero : ε ≠ 0) : 0 < energyUnit ε :=
  div_pos (sq_pos_of_ne_zero nonzero) (by norm_num)

def decodeEnergy (ε : ℚ) (units : ℕ) : ℚ := energyUnit ε * units

private theorem decodeEnergy_add (ε : ℚ) (a b : ℕ) :
    decodeEnergy ε (a + b) = decodeEnergy ε a + decodeEnergy ε b := by
  simp only [decodeEnergy, Nat.cast_add, mul_add]

private theorem decodeEnergy_sub (ε : ℚ) {a b : ℕ} (funded : b ≤ a) :
    decodeEnergy ε (a - b) = decodeEnergy ε a - decodeEnergy ε b := by
  simp only [decodeEnergy, Nat.cast_sub funded, mul_sub]

private theorem decodeEnergy_le {ε : ℚ} (positive : 0 < energyUnit ε) {a b : ℕ} :
    decodeEnergy ε a ≤ decodeEnergy ε b ↔ a ≤ b := by
  rw [decodeEnergy, decodeEnergy, mul_le_mul_iff_right₀ positive, Nat.cast_le]

private theorem decodeEnergy_lt {ε : ℚ} (positive : 0 < energyUnit ε) {a b : ℕ} :
    decodeEnergy ε a < decodeEnergy ε b ↔ a < b := by
  rw [decodeEnergy, decodeEnergy, mul_lt_mul_iff_right₀ positive, Nat.cast_lt]

/-- Return the exact nonnegative unit count when the amount lies on the energy grid. -/
def meterEnergy (ε amount : ℚ) : Option ℕ :=
  let units := (amount / energyUnit ε).num.toNat
  if 0 < energyUnit ε ∧ decodeEnergy ε units = amount then some units else none

theorem meterEnergy_eq_some_iff {ε amount : ℚ} {units : ℕ} (positive : 0 < energyUnit ε) :
    meterEnergy ε amount = some units ↔ decodeEnergy ε units = amount := by
  constructor
  · intro metered
    unfold meterEnergy at metered
    dsimp only at metered
    split at metered
    next exactAmount => exact (Option.some.inj metered) ▸ exactAmount.2
    next => cases metered
  · intro exactAmount
    have division : amount / energyUnit ε = (units : ℚ) := by
      apply (div_eq_iff (ne_of_gt positive)).2
      rw [← exactAmount, decodeEnergy, mul_comm]
    simp [meterEnergy, division, positive, exactAmount]

/-- Exact receipt decoding for the coarse weights `(6, 2)` in units `ε²/16`. -/
theorem coarse_energy_units (ε : ℚ) (a b : ℤ) :
    RadauTank.energy (1 / 2) ![decode ε a, decode ε b] =
      ε ^ 2 / 16 * ((6 * a ^ 2 + 2 * b ^ 2 : ℤ) : ℚ) := by
  simp only [energy_eq, decode, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

/-- Exact receipt decoding for either fine batch, using weights `(3, 1)`. -/
theorem fine_energy_units (ε : ℚ) (a b : ℤ) :
    RadauTank.energy (1 / 4) ![decode ε a, decode ε b] =
      ε ^ 2 / 16 * ((3 * a ^ 2 + b ^ 2 : ℤ) : ℚ) := by
  simp only [energy_eq, decode, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

private def coarseCount (a b : ℤ) : ℕ := (6 * a ^ 2 + 2 * b ^ 2).toNat

private def fineCount (a b : ℤ) : ℕ := (3 * a ^ 2 + b ^ 2).toNat

private theorem coarseCount_decode (ε : ℚ) (a b : ℤ) :
    decodeEnergy ε (coarseCount a b) = RadauTank.energy (1 / 2) ![decode ε a, decode ε b] := by
  have nonneg : (0 : ℤ) ≤ 6 * a ^ 2 + 2 * b ^ 2 := by positivity
  rw [coarse_energy_units, decodeEnergy, energyUnit, coarseCount, ← Int.cast_natCast,
    Int.toNat_of_nonneg nonneg]

private theorem fineCount_decode (ε : ℚ) (a b : ℤ) :
    decodeEnergy ε (fineCount a b) = RadauTank.energy (1 / 4) ![decode ε a, decode ε b] := by
  have nonneg : (0 : ℤ) ≤ 3 * a ^ 2 + b ^ 2 := by positivity
  rw [fine_energy_units, decodeEnergy, energyUnit, fineCount, ← Int.cast_natCast,
    Int.toNat_of_nonneg nonneg]

private def midpointDebit (m j : ℤ) : ℕ :=
  let b := firstFine m j
  fineCount (b.first + b.slope) (b.last + b.slope)

private def endpointDebit (m j : ℤ) : ℕ :=
  let c := coarse m j
  let f := secondFine m j
  coarseCount (c.first + c.slope) (c.last + c.slope) +
    fineCount (f.first + f.slope) (f.last + f.slope)

private def midpointCredit (m j : ℤ) : ℕ :=
  let b := firstFine m j
  fineCount b.first b.last

private def endpointCredit (m j : ℤ) : ℕ :=
  let c := coarse m j
  let f := secondFine m j
  coarseCount c.first c.last + fineCount f.first f.last

private theorem midpointDebit_decode (ε : ℚ) (m j : ℤ) :
    decodeEnergy ε (midpointDebit m j) = (plan ε m j).midCharge := by
  change _ = RadauTank.energy ((1 / 2 : ℚ) / 2) _
  rw [fineStep_eq, midpointDebit, fineCount_decode]
  rfl

private theorem endpointDebit_decode (ε : ℚ) (m j : ℤ) :
    decodeEnergy ε (endpointDebit m j) = (plan ε m j).endCharge := by
  change _ = RadauTank.energy (1 / 2) _ + RadauTank.energy ((1 / 2 : ℚ) / 2) _
  rw [fineStep_eq, endpointDebit, decodeEnergy_add, coarseCount_decode, fineCount_decode]
  rfl

variable {ε : ℚ} {m j : ℤ} {storage : ℚ} (funded : (plan ε m j).due .midpoint ≤ storage)

private theorem midpointCredit_decode :
    decodeEnergy ε (midpointCredit m j) =
      RadauTank.energy ((start funded).plan.h / 2) (midpointResult funded).fine.waves := by
  change _ = RadauTank.energy ((1 / 2 : ℚ) / 2) _
  rw [fineStep_eq, midpointCredit, fineCount_decode]
  rfl

private theorem endpointCredit_decode :
    decodeEnergy ε (endpointCredit m j) =
      (endpointResult funded).waves.energy (pending funded).plan.h := by
  change _ = RadauTank.energy (1 / 2) _ + RadauTank.energy ((1 / 2 : ℚ) / 2) _
  rw [fineStep_eq, endpointCredit, decodeEnergy_add, coarseCount_decode, fineCount_decode]
  rfl

end EnergyUnits

/-- Meter both gross debits from the frozen plan before the first solve. -/
def meterPlan (ε : ℚ) (p : RadauTank.Plan) : Option (ℕ × ℕ) := do
  let midpoint ← meterEnergy ε p.midCharge
  let endpoint ← meterEnergy ε p.endCharge
  pure (midpoint, endpoint)

private def meterReceipt (ε debit credit : ℚ) : Option Ledger.Receipt := do
  let charge ← meterEnergy ε debit
  let refund ← meterEnergy ε credit
  pure ⟨charge, 0, refund⟩

/-- The checked midpoint publication supplies the credit at this cut. -/
def midpointLedgerReceipt (ε : ℚ) (ready : Checkpoint solvers .midpoint)
    (checked : ready.MidpointResult) : Option Ledger.Receipt :=
  meterReceipt ε ready.plan.midCharge (RadauTank.energy (ready.plan.h / 2) checked.fine.waves)

/-- Both checked endpoint publications supply one tied credit. -/
def endpointLedgerReceipt (ε : ℚ) (midpoint : Checkpoint solvers .endpoint)
    (checked : midpoint.EndpointResult) : Option Ledger.Receipt :=
  meterReceipt ε midpoint.plan.endCharge (checked.waves.energy midpoint.plan.h)

section PairedPublication

variable {f : Ledger.Format} {ε : ℚ}

/-- The prepared physical window and the ledger at its common opening cut. -/
structure PairedOpening (ε : ℚ) (f : Ledger.Format) where
  physical : Checkpoint solvers .midpoint
  ledger : Ledger.Checkpoint f .available
  balanceExact : decodeEnergy ε ledger.balance.decode = physical.accepted.storage

private def publishedMidpointResult : (c : Checkpoint solvers .endpoint) →
    (Checkpoint.prepared (solvers := solvers) c.preparation).MidpointResult
  | .midpointAccepted _ checked => checked

/-- The two accepted midpoint states share the balance, hold, and metered publication. -/
structure PairedMidpoint (ε : ℚ) (f : Ledger.Format) where
  private mk ::
  physical : Checkpoint solvers .endpoint
  ledger : Ledger.Checkpoint f .endpoint
  balanceExact : decodeEnergy ε ledger.balance.decode = physical.accepted.storage
  heldExact : decodeEnergy ε ledger.endpointHold.held = physical.plan.endCharge
  receiptExact : midpointLedgerReceipt ε (.prepared physical.preparation) (publishedMidpointResult physical) =
    some ledger.endpointHold.midpointReceipt
  reservedExact : meterPlan ε physical.plan =
    some (ledger.endpointHold.reservation.held, ledger.endpointHold.reservation.otherHeld)

/-- The physical and ledger states jointly published at a common boundary. -/
structure PairedBoundary (ε : ℚ) (f : Ledger.Format) where
  private mk ::
  physical : Snapshot ℚ ℚ .commonBoundary
  ledger : Ledger.Checkpoint f .available
  balanceExact : decodeEnergy ε ledger.balance.decode = physical.storage

inductive PublicationRefusal where
  | offEnergyGrid
  | insufficientReserve
  | solverFailed
  | ledger (reason : Ledger.Refusal)
  | inconsistentPost

private def preserveOnFailure {α β : Type} (before : α) (candidate : Except PublicationRefusal β) :
    Except (PublicationRefusal × α) β := candidate.mapError (fun reason => (reason, before))

private theorem preserveOnFailure_error {α β : Type} {before retained : α}
    {candidate : Except PublicationRefusal β} {reason : PublicationRefusal}
    (refused : preserveOnFailure before candidate = .error (reason, retained)) : retained = before := by
  cases candidate <;> simp [preserveOnFailure, Except.mapError] at refused
  exact refused.2.symm

private theorem publishedMidpoint_metered (start : Checkpoint solvers .midpoint) (solved : start.MidpointResult) :
    let midpoint := start.publishMidpoint solved
    midpointLedgerReceipt ε (.prepared midpoint.preparation) (publishedMidpointResult midpoint) =
      midpointLedgerReceipt ε start solved := by
  cases start
  rfl

private theorem postedMidpoint_authority (ledger : Ledger.Checkpoint f .available)
    (reserve : Ledger.Reservation ledger.balance) {receipt : Ledger.Receipt}
    {midpoint : Ledger.Checkpoint f .endpoint}
    (posted : ledger.postMidpoint reserve receipt = .ok midpoint) :
    midpoint.endpointHold.midpointReceipt = receipt ∧
      midpoint.endpointHold.reservation.held = reserve.held ∧
      midpoint.endpointHold.reservation.otherHeld = reserve.otherHeld := by
  unfold Ledger.Checkpoint.postMidpoint at posted
  split at posted
  · cases Except.ok.inj posted
    exact ⟨rfl, rfl, rfl⟩
  · cases posted

private def PairedOpening.reserveMetered (before : PairedOpening ε f) (charges : ℕ × ℕ) :
    Except PublicationRefusal { r : Ledger.Reservation before.ledger.balance //
      (r.held, r.otherHeld) = charges } :=
  match reserved : before.ledger.reserve charges.1 charges.2 with
  | .error _ => .error .insufficientReserve
  | .ok r => .ok ⟨r, by
      have funded : charges.1 + charges.2 ≤ before.ledger.balance.decode := by
        by_contra! short
        rw [before.ledger.reserve_refuses _ _ short] at reserved
        cases reserved
      cases Except.ok.inj (reserved.symm.trans (before.ledger.reserve_accepts _ _ funded))
      rfl⟩

private def PairedOpening.postCheckedMidpoint (before : PairedOpening ε f)
    (reservation : Ledger.Reservation before.ledger.balance) (solved : before.physical.MidpointResult)
    (receipt : Ledger.Receipt) (metered : midpointLedgerReceipt ε before.physical solved = some receipt)
    (frozen : meterPlan ε before.physical.plan = some (reservation.held, reservation.otherHeld)) :
    Except PublicationRefusal (PairedMidpoint ε f) :=
  match posted : before.ledger.postMidpoint reservation receipt with
  | .error (reason, _) => .error (.ledger reason)
  | .ok ledger =>
    let physical := before.physical.publishMidpoint solved
    if exact : decodeEnergy ε ledger.balance.decode = physical.accepted.storage ∧
        decodeEnergy ε ledger.endpointHold.held = physical.plan.endCharge then
      have authority := postedMidpoint_authority before.ledger reservation posted
      .ok ⟨physical, ledger, exact.1, exact.2,
        (publishedMidpoint_metered before.physical solved).trans <|
          metered.trans (congrArg some authority.1.symm), by
            rw [Checkpoint.midpoint_keeps_plan, authority.2.1, authority.2.2]
            exact frozen⟩
    else .error .inconsistentPost

/-- Reserve the frozen charges and publish the checked midpoint and ledger as one result. -/
def PairedOpening.tryMidpoint (before : PairedOpening ε f) :
    Except (PublicationRefusal × PairedOpening ε f) (PairedMidpoint ε f) := preserveOnFailure before do
  let some ⟨charges, frozen⟩ := (meterPlan ε before.physical.plan).attach | throw .offEnergyGrid
  let ⟨reserve, reserved⟩ ← before.reserveMetered charges
  let some solved := before.physical.solveMidpoint | throw .solverFailed
  let some ⟨receipt, metered⟩ := (midpointLedgerReceipt ε before.physical solved).attach | throw .offEnergyGrid
  before.postCheckedMidpoint reserve solved receipt metered (frozen.trans (congrArg some reserved.symm))

/-- Publish the checked tied endpoint only when its exact receipt posts against the retained hold.
Capacity exhaustion repeats on the returned checkpoint at the same format.
Cancellation preserves the accepted midpoint and releases the hold. -/
def PairedMidpoint.tryEndpoint (before : PairedMidpoint ε f) :
    Except (PublicationRefusal × PairedMidpoint ε f) (PairedBoundary ε f) := preserveOnFailure before do
  let some solved := before.physical.solveEndpoint | throw .solverFailed
  let some receipt := endpointLedgerReceipt ε before.physical solved | throw .offEnergyGrid
  let ledger ← (before.ledger.postEndpoint receipt).mapError (fun refused => .ledger refused.1)
  let physical := before.physical.publishEndpoint solved
  if exact : decodeEnergy ε ledger.balance.decode = physical.storage then
    return ⟨physical, ledger, exact⟩
  else throw .inconsistentPost

theorem PairedOpening.tryMidpoint_preserves {before retained : PairedOpening ε f}
    {reason : PublicationRefusal} (refused : before.tryMidpoint = .error (reason, retained)) :
    retained = before := preserveOnFailure_error refused

theorem PairedMidpoint.tryEndpoint_preserves {before retained : PairedMidpoint ε f}
    {reason : PublicationRefusal} (refused : before.tryEndpoint = .error (reason, retained)) :
    retained = before := preserveOnFailure_error refused

theorem PairedMidpoint.repeat_capacity_refusal {before retained : PairedMidpoint ε f}
    (refused : before.tryEndpoint = .error (.ledger .capacityExhausted, retained)) :
    retained.tryEndpoint = .error (.ledger .capacityExhausted, retained) := by
  have same := PairedMidpoint.tryEndpoint_preserves refused
  cases same
  exact refused

/-- The canceled pair retains the asynchronous physical cut and releases the ledger hold. -/
structure CanceledMidpoint (ε : ℚ) (f : Ledger.Format) where
  physical : Snapshot ℚ ℚ .fineMidpoint
  ledger : Ledger.Checkpoint f .canceledMidpoint
  balanceExact : decodeEnergy ε ledger.balance.decode = physical.storage

def PairedMidpoint.cancel (before : PairedMidpoint ε f) : CanceledMidpoint ε f :=
  ⟨before.physical.cancel, before.ledger.cancel, by
    simpa only [Ledger.Checkpoint.cancel_balance, Checkpoint.cancel] using before.balanceExact⟩

theorem PairedMidpoint.cancel_releases (before : PairedMidpoint ε f) :
    before.cancel.physical = before.physical.accepted ∧
      before.cancel.ledger.balance = before.ledger.balance ∧
      before.cancel.ledger.availableUnits = before.ledger.balance.decode :=
  ⟨rfl, before.ledger.cancel_balance, before.ledger.cancel_availableUnits⟩

/-- Extract the actual checked result after proving the rejection branch impossible. -/
private def acceptedResult {α β : Type} (attempt : Except α β)
    (accepted : attempt.isOk) : { result : β // attempt = .ok result } := by
  cases attempt with
  | ok result => exact ⟨result, rfl⟩
  | error _ => cases accepted

end PairedPublication

section LedgerWindow

variable {f : Ledger.Format} {ε : ℚ} {m j : ℤ} {storage : ℚ}

/-- A scalar window settles the checked solves against the opening hold and its retained portion. -/
structure LedgerWindow (funded : (plan ε m j).due .midpoint ≤ storage)
    (opening : Ledger.Checkpoint f .available) where
  reservation : Ledger.Reservation opening.balance
  midpoint : PairedMidpoint ε f
  endpoint : PairedBoundary ε f
  midpointReceipt : Ledger.Receipt
  endpointReceipt : Ledger.Receipt
  openingExact : decodeEnergy ε opening.balance.decode = (start funded).accepted.storage
  frozenCharges : meterPlan ε (start funded).plan = some (reservation.held, reservation.otherHeld)
  reserved : opening.reserve reservation.held reservation.otherHeld = .ok reservation
  midpointMetered : ((start funded).solveMidpoint.bind (midpointLedgerReceipt ε (start funded))) =
    some midpointReceipt
  endpointMetered : ((pending funded).solveEndpoint.bind (endpointLedgerReceipt ε (pending funded))) =
    some endpointReceipt
  midpointPublished : (PairedOpening.mk (start funded) opening openingExact).tryMidpoint = .ok midpoint
  endpointPublished : midpoint.tryEndpoint = .ok endpoint
  midpointPhysical : midpoint.physical = pending funded
  endpointPhysical : endpoint.physical = settled funded
  midpointPosted : opening.postMidpoint reservation midpointReceipt = .ok midpoint.ledger
  endpointPosted : midpoint.ledger.postEndpoint endpointReceipt = .ok endpoint.ledger

variable {funded : (plan ε m j).due .midpoint ≤ storage} {opening : Ledger.Checkpoint f .available}

def LedgerWindow.midway (window : LedgerWindow funded opening) : Ledger.Checkpoint f .endpoint :=
  window.midpoint.ledger

def LedgerWindow.closing (window : LedgerWindow funded opening) : Ledger.Checkpoint f .available :=
  window.endpoint.ledger

theorem LedgerWindow.midwayExact (window : LedgerWindow funded opening) :
    decodeEnergy ε window.midway.balance.decode = (pending funded).accepted.storage := by
  rw [← window.midpointPhysical]
  exact window.midpoint.balanceExact

theorem LedgerWindow.endpointHeld (window : LedgerWindow funded opening) :
    decodeEnergy ε window.midway.endpointHold.held = (pending funded).plan.endCharge := by
  rw [← window.midpointPhysical]
  exact window.midpoint.heldExact

theorem LedgerWindow.closingExact (window : LedgerWindow funded opening) :
    decodeEnergy ε window.closing.balance.decode = (settled funded).storage := by
  rw [← window.endpointPhysical]
  exact window.endpoint.balanceExact

def settleLedgerWindow (funded : (plan ε m j).due .midpoint ≤ storage)
    (opening : Ledger.Checkpoint f .available) (positive : 0 < energyUnit ε)
    (openingExact : decodeEnergy ε opening.balance.decode = (start funded).accepted.storage)
    (midpointFits : (pending funded).accepted.storage < decodeEnergy ε f.limit)
    (endpointFits : (settled funded).storage < decodeEnergy ε f.limit) :
    LedgerWindow funded opening := by
  let mid : Ledger.Receipt := ⟨midpointDebit m j, 0, midpointCredit m j⟩
  let finish : Ledger.Receipt := ⟨endpointDebit m j, 0, endpointCredit m j⟩
  have midCharge : decodeEnergy ε mid.charge = (start funded).plan.midCharge :=
    midpointDebit_decode ε m j
  have endCharge : decodeEnergy ε finish.charge = (start funded).plan.endCharge :=
    endpointDebit_decode ε m j
  have midCredit : decodeEnergy ε mid.credit =
      RadauTank.energy ((start funded).plan.h / 2) (midpointResult funded).fine.waves :=
    midpointCredit_decode funded
  have endCredit : decodeEnergy ε finish.credit =
      (endpointResult funded).waves.energy (pending funded).plan.h := endpointCredit_decode funded
  have enough : mid.charge + finish.charge ≤ opening.balance.decode :=
    (decodeEnergy_le positive).mp (by
      rw [decodeEnergy_add, midCharge, endCharge, openingExact]
      exact (start funded).funded)
  let reserved : Ledger.Reservation opening.balance := ⟨mid.charge, finish.charge, enough⟩
  let midUnits := opening.balance.decode - mid.charge + mid.credit
  have midDebitCovered : mid.charge ≤ opening.balance.decode := by omega
  have midExact : decodeEnergy ε midUnits = (pending funded).accepted.storage := by
    dsimp only [midUnits]
    rw [decodeEnergy_add, decodeEnergy_sub ε midDebitCovered, openingExact, midCharge, midCredit]
    change _ = (start funded).accepted.storage +
      (RadauTank.energy ((start funded).plan.h / 2) (midpointResult funded).fine.waves -
        (start funded).plan.midCharge)
    ring
  have midInRange : midUnits < f.limit := (decodeEnergy_lt positive).mp (midExact ▸ midpointFits)
  let midBalance := Ledger.Balance.encode midUnits midInRange
  have midDecode : midBalance.decode = midUnits := Ledger.Balance.decode_encode midInRange
  have midPosted : reserved.post mid = .ok midBalance :=
    (reserved.post_ok_iff mid midBalance).mpr ⟨le_rfl, midDecode⟩
  let midway : Ledger.Checkpoint f .endpoint :=
    .endpointHeld ⟨opening.balance, reserved, mid, midBalance, midPosted⟩
  have midwayExact : decodeEnergy ε midway.balance.decode = (pending funded).accepted.storage := by
    change decodeEnergy ε midBalance.decode = _
    rw [midDecode, midExact]
  let endUnits := midway.balance.decode - finish.charge + finish.credit
  have endDebitCovered : finish.charge ≤ midway.balance.decode := midway.endpointHold.held_le_balance
  have endExact : decodeEnergy ε endUnits = (settled funded).storage := by
    dsimp only [endUnits]
    rw [decodeEnergy_add, decodeEnergy_sub ε endDebitCovered, midwayExact, endCredit]
    change _ = (pending funded).accepted.storage +
      ((endpointResult funded).waves.energy (pending funded).plan.h - (start funded).plan.endCharge)
    rw [endCharge]
    ring
  have endInRange : endUnits < f.limit := (decodeEnergy_lt positive).mp (endExact ▸ endpointFits)
  let endBalance := Ledger.Balance.encode endUnits endInRange
  have endDecode : endBalance.decode = endUnits := Ledger.Balance.decode_encode endInRange
  have meterMidCharge := (meterEnergy_eq_some_iff positive).mpr midCharge
  have meterEndCharge := (meterEnergy_eq_some_iff positive).mpr endCharge
  have meterMidCredit := (meterEnergy_eq_some_iff positive).mpr midCredit
  have meterEndCredit := (meterEnergy_eq_some_iff positive).mpr endCredit
  let pairedOpening : PairedOpening ε f := ⟨start funded, opening, openingExact⟩
  have frozenCharges : meterPlan ε pairedOpening.physical.plan = some (reserved.held, reserved.otherHeld) := by
    change meterPlan ε (start funded).plan = _
    simp [meterPlan, meterMidCharge, meterEndCharge, reserved]
  have reserveAccepted : pairedOpening.ledger.reserve reserved.held reserved.otherHeld = .ok reserved :=
    opening.reserve_accepts _ _ enough
  have midSolved : pairedOpening.physical.solveMidpoint = some (midpointResult funded) :=
    (start funded).solveMidpoint_eq_some (midpointResult funded)
  have checkedMidReceipt : midpointLedgerReceipt ε pairedOpening.physical (midpointResult funded) = some mid := by
    change midpointLedgerReceipt ε (start funded) (midpointResult funded) = _
    simp [midpointLedgerReceipt, meterReceipt, meterMidCharge, meterMidCredit, mid, Ledger.Receipt.charge]
  have checkedEndReceipt : endpointLedgerReceipt ε (pending funded) (endpointResult funded) = some finish := by
    have charge : meterEnergy ε (pending funded).plan.endCharge = some finish.charge := meterEndCharge
    simp [endpointLedgerReceipt, meterReceipt, charge, meterEndCredit, finish, Ledger.Receipt.charge]
  have midLedgerPosted : pairedOpening.ledger.postMidpoint reserved mid = .ok midway :=
    opening.postMidpoint_accepts reserved mid midBalance midPosted
  have heldExact : decodeEnergy ε midway.endpointHold.held = (pending funded).plan.endCharge := endCharge
  let expectedMidpoint : PairedMidpoint ε f := ⟨pending funded, midway, midwayExact, heldExact,
    (publishedMidpoint_metered (start funded) (midpointResult funded)).trans checkedMidReceipt, frozenCharges⟩
  have midpointAccepted : pairedOpening.tryMidpoint = .ok expectedMidpoint := by
    have attached := Option.attach_eq_some _ ⟨mid, checkedMidReceipt⟩
    have frozen := Option.attach_eq_some _ ⟨(reserved.held, reserved.otherHeld), frozenCharges⟩
    have meteredReserve : pairedOpening.reserveMetered (reserved.held, reserved.otherHeld) =
        .ok ⟨reserved, rfl⟩ := by
      unfold PairedOpening.reserveMetered
      split
      · rename_i retained refused
        cases refused.symm.trans reserveAccepted
      · rename_i hold accepted
        cases Except.ok.inj (accepted.symm.trans reserveAccepted)
        rfl
    simp only [PairedOpening.tryMidpoint, frozen, meteredReserve, bind, Except.bind, midSolved, attached]
    unfold PairedOpening.postCheckedMidpoint
    split
    · rename_i reason retained refused
      cases refused.symm.trans midLedgerPosted
    · rename_i ledger posted
      cases Except.ok.inj (posted.symm.trans midLedgerPosted)
      dsimp only
      rw [dif_pos ⟨midwayExact, heldExact⟩]
      rfl
  have endLedgerPosted : midway.postEndpoint finish = .ok (.available endBalance) :=
    (midway.postEndpoint_ok_iff finish endBalance).mpr ⟨le_rfl, endDecode⟩
  have endpointExact : decodeEnergy ε endBalance.decode = (settled funded).storage := by
    rw [endDecode, endExact]
  let expectedEndpoint : PairedBoundary ε f := ⟨settled funded, .available endBalance, endpointExact⟩
  have endpointAccepted : expectedMidpoint.tryEndpoint = .ok expectedEndpoint := by
    have endSolved : expectedMidpoint.physical.solveEndpoint = some (endpointResult funded) := endpoint_solved funded
    have metered : endpointLedgerReceipt ε expectedMidpoint.physical (endpointResult funded) = some finish :=
      checkedEndReceipt
    have posted : expectedMidpoint.ledger.postEndpoint finish = .ok expectedEndpoint.ledger := endLedgerPosted
    have exactBalance : decodeEnergy ε expectedEndpoint.ledger.balance.decode =
        (expectedMidpoint.physical.publishEndpoint (endpointResult funded)).storage := endpointExact
    simp [PairedMidpoint.tryEndpoint, endSolved, metered, posted, exactBalance, preserveOnFailure,
      Except.mapError, bind, Except.bind, pure, Except.pure]
    rfl
  let midpoint := acceptedResult pairedOpening.tryMidpoint (by rw [midpointAccepted]; rfl)
  have midpointEq : midpoint.val = expectedMidpoint := Except.ok.inj (midpoint.property.symm.trans midpointAccepted)
  have endpointAccepted : midpoint.val.tryEndpoint = .ok expectedEndpoint := midpointEq.symm ▸ endpointAccepted
  let endpoint := acceptedResult midpoint.val.tryEndpoint (by rw [endpointAccepted]; rfl)
  have endpointEq : endpoint.val = expectedEndpoint := Except.ok.inj (endpoint.property.symm.trans endpointAccepted)
  refine
    { reservation := reserved
      midpoint := midpoint.val
      endpoint := endpoint.val
      midpointReceipt := mid
      endpointReceipt := finish
      openingExact := openingExact
      frozenCharges := frozenCharges
      reserved := reserveAccepted
      midpointMetered := ?_
      endpointMetered := ?_
      midpointPublished := midpoint.property
      endpointPublished := endpoint.property
      midpointPhysical := congrArg PairedMidpoint.physical midpointEq
      endpointPhysical := congrArg PairedBoundary.physical endpointEq
      midpointPosted := by rw [midpointEq]; exact midLedgerPosted
      endpointPosted := by rw [endpointEq, midpointEq]; exact endLedgerPosted }
  · change pairedOpening.physical.solveMidpoint.bind _ = _
    rw [midSolved]
    exact checkedMidReceipt
  · rw [endpoint_solved]
    exact checkedEndReceipt

theorem LedgerWindow.acceptedMidpoint (window : LedgerWindow funded opening) :
    Ledger.AcceptedPosts opening [window.midpointReceipt] window.midway :=
  .cons (.midpoint window.reservation window.midpointPosted) (.nil _)

theorem LedgerWindow.acceptedWindow (window : LedgerWindow funded opening) :
    Ledger.AcceptedPosts opening [window.midpointReceipt, window.endpointReceipt] window.closing :=
  .cons (.midpoint window.reservation window.midpointPosted) (.cons (.endpoint window.endpointPosted) (.nil _))

end LedgerWindow

/-- The report's delivered parameter choice, computed with exact rationals. -/
theorem delivered_reserve :
    safeDeposit (1 / 64) 64 32 = 11273 / 512 := by decide +kernel

theorem delivered_accepted_cap :
    acceptedBalanceCeiling (1 / 64) 64 32 (safeDeposit (1 / 64) 64 32) = 21513 / 512 := by
  decide +kernel

theorem delivered_funds_prefix {j : ℤ} (within : j.natAbs ≤ 32) (n : ℕ) :
    let opening := safeDeposit (1 / 64) 64 32
    let funded := traceFunding within (show safeDeposit (1 / 64) 64 32 ≤ opening from le_rfl) n
    let ready := start funded
    let midway := pending funded
    ready.resolveMidpoint ready.solveMidpoint = .ok midway ∧
      midway.resolveEndpoint midway.solveEndpoint = .ok (settled funded) ∧
      midway.accepted.storage ≤ 21513 / 512 ∧ (settled funded).storage ≤ 21513 / 512 := by
  dsimp only
  refine ⟨midpoint_accepts _, endpoint_accepts _, ?_, ?_⟩
  · rw [← delivered_accepted_cap]
    exact trace_midpoint_balance_le within le_rfl n
  · rw [trace_continues within (show safeDeposit (1 / 64) 64 32 ≤ _ from le_rfl) n]
    exact (trace_common_balance_le (ε := 1 / 64) (m := 64) within le_rfl (n + 1)).trans
      (by decide +kernel)

/-- A 14-bit coarse field and an 8-bit remainder give 22 bits of exact units. -/
def deliveredFormat : Ledger.Format := ⟨256, by decide, 2 ^ 14⟩

theorem delivered_format_limit : deliveredFormat.limit = 2 ^ 22 := by decide +kernel

theorem delivered_energy_unit : energyUnit (1 / 64) = 1 / 65536 := by decide +kernel

theorem delivered_reporting_unit : decodeEnergy (1 / 64) deliveredFormat.modulus = 1 / 256 := by
  decide +kernel

theorem delivered_capacity : (21513 : ℚ) / 512 < decodeEnergy (1 / 64) deliveredFormat.limit := by
  decide +kernel

theorem deliveredFunding {j : ℤ} (within : j.natAbs ≤ 32) (n : ℕ) :
    (plan (1 / 64) 64 (orbit j n)).due .midpoint ≤
      balanceAt (1 / 64) 64 j (safeDeposit (1 / 64) 64 32) n :=
  traceFunding within le_rfl n

def deliveredLedgerOpening : Ledger.Checkpoint deliveredFormat .available :=
  .available (Ledger.Balance.encode 1442944 (by decide +kernel))

private def DeliveredBoundary {j : ℤ} (within : j.natAbs ≤ 32) (n : ℕ) : Type :=
  { opening : Ledger.Checkpoint deliveredFormat .available //
    decodeEnergy (1 / 64) opening.balance.decode = (start (deliveredFunding within n)).accepted.storage }

private def deliveredLedgerWindowFrom {j : ℤ} (within : j.natAbs ≤ 32) (n : ℕ)
    (opening : DeliveredBoundary within n) : LedgerWindow (deliveredFunding within n) opening.val :=
  let caps := (delivered_funds_prefix within n).2.2
  settleLedgerWindow (deliveredFunding within n) opening.val (energyUnit_pos (by decide +kernel))
    opening.property (caps.1.trans_lt delivered_capacity) (caps.2.trans_lt delivered_capacity)

private def deliveredLedgerState {j : ℤ} (within : j.natAbs ≤ 32) :
    (n : ℕ) → DeliveredBoundary within n
  | 0 => ⟨deliveredLedgerOpening, by
      change decodeEnergy (1 / 64) deliveredLedgerOpening.balance.decode = balanceAt _ _ j _ 0
      simp only [balanceAt, RadauTank.storageAt, Finset.range_zero, Finset.sum_empty, add_zero]
      decide +kernel⟩
  | n + 1 =>
    let window := deliveredLedgerWindowFrom within n (deliveredLedgerState within n)
    ⟨window.closing, window.closingExact.trans (congrArg Snapshot.storage (trace_continues within le_rfl n))⟩

/-- The finite balance at the common boundary after `n` accepted windows. -/
def deliveredLedgerAt {j : ℤ} (within : j.natAbs ≤ 32) (n : ℕ) :
    Ledger.Checkpoint deliveredFormat .available :=
  (deliveredLedgerState within n).val

/-- At every window the finite reserve and both posts succeed on the actual checked receipts. -/
def deliveredLedgerWindow {j : ℤ} (within : j.natAbs ≤ 32) (n : ℕ) :
    LedgerWindow (deliveredFunding within n) (deliveredLedgerAt within n) :=
  deliveredLedgerWindowFrom within n (deliveredLedgerState within n)

theorem delivered_ledger_continues {j : ℤ} (within : j.natAbs ≤ 32) (n : ℕ) :
    (deliveredLedgerWindow within n).closing = deliveredLedgerAt within (n + 1) := rfl

theorem delivered_paired_continues {j : ℤ} (within : j.natAbs ≤ 32) (n : ℕ) :
    let endpoint := (deliveredLedgerWindow within n).endpoint
    endpoint.physical = (start (deliveredFunding within (n + 1))).accepted ∧
      endpoint.ledger = deliveredLedgerAt within (n + 1) :=
  ⟨(deliveredLedgerWindow within n).endpointPhysical.trans (trace_continues within le_rfl n), rfl⟩

/-- The receipts in the specification prefix of `n` completed windows. -/
def deliveredReceipts {j : ℤ} (within : j.natAbs ≤ 32) : ℕ → List Ledger.Receipt
  | 0 => []
  | n + 1 =>
    let window := deliveredLedgerWindow within n
    deliveredReceipts within n ++ [window.midpointReceipt, window.endpointReceipt]

theorem delivered_ledger_prefix {j : ℤ} (within : j.natAbs ≤ 32) (n : ℕ) :
    Ledger.AcceptedPosts deliveredLedgerOpening (deliveredReceipts within n) (deliveredLedgerAt within n) ∧
      decodeEnergy (1 / 64) (deliveredLedgerAt within n).balance.decode =
        (start (deliveredFunding within n)).accepted.storage := by
  refine ⟨?_, (deliveredLedgerState within n).property⟩
  induction n with
  | zero => exact .nil _
  | succ n ih => exact ih.append (deliveredLedgerWindow within n).acceptedWindow

theorem delivered_ledger_midpoint_prefix {j : ℤ} (within : j.natAbs ≤ 32) (n : ℕ) :
    let window := deliveredLedgerWindow within n
    Ledger.AcceptedPosts deliveredLedgerOpening (deliveredReceipts within n ++ [window.midpointReceipt])
        window.midway ∧
      decodeEnergy (1 / 64) window.midway.balance.decode =
        (pending (deliveredFunding within n)).accepted.storage :=
  ⟨(delivered_ledger_prefix within n).1.append (deliveredLedgerWindow within n).acceptedMidpoint,
    (deliveredLedgerWindow within n).midwayExact⟩

theorem delivered_stationary {j : ℤ} (within : j.natAbs ≤ 32) : orbit j 6 = 0 :=
  orbit_zero_of_lt_power (lt_of_le_of_lt within (by decide +kernel))

namespace Controls

private def smallerFormat : Ledger.Format := ⟨256, by decide, 6144⟩

private def windowAt32 := deliveredLedgerWindow (j := 32) (by decide +kernel) 0

private def smallerOpening : PairedOpening (1 / 64) smallerFormat :=
  ⟨start (deliveredFunding (j := 32) (by decide +kernel) 0),
    .available (Ledger.Balance.encode 1442944 (by decide +kernel)), by decide +kernel⟩

private def smallerMidpoint := acceptedResult smallerOpening.tryMidpoint (by decide +kernel)

private def smallerEndpointSolve : smallerMidpoint.val.physical.EndpointResult :=
  smallerMidpoint.val.physical.solveEndpoint.get (by decide +kernel)

private def capacityRefused {α β : Type} : Except (PublicationRefusal × α) β → Bool
  | .error (.ledger .capacityExhausted, _) => true
  | _ => false

private theorem smallerEndpointRefused :
    smallerMidpoint.val.tryEndpoint = .error (.ledger .capacityExhausted, smallerMidpoint.val) := by
  have tag : capacityRefused smallerMidpoint.val.tryEndpoint = true := by decide +kernel
  cases attempted : smallerMidpoint.val.tryEndpoint with
  | ok _ => simp [attempted, capacityRefused] at tag
  | error refused =>
    obtain ⟨reason, retained⟩ := refused
    cases reason with
    | offEnergyGrid | insufficientReserve | solverFailed | inconsistentPost =>
      simp [attempted, capacityRefused] at tag
    | ledger reason =>
      cases reason with
      | chargeExceedsHold => simp [attempted, capacityRefused] at tag
      | capacityExhausted => rw [PairedMidpoint.tryEndpoint_preserves attempted]

/-- The smaller ledger refuses the checked tied endpoint. Repeating the call at
the retained checkpoint gives the same refusal. Cancellation releases the hold
at the exact accepted midpoint. -/
theorem smaller_capacity_refuses_delivered_endpoint :
    let midpoint := smallerMidpoint.val
    smallerFormat.limit = 1572864 ∧ smallerOpening.ledger.balance.decode = 1442944 ∧
      smallerOpening.tryMidpoint = .ok midpoint ∧ midpoint.ledger.balance.decode = 1455232 ∧
      windowAt32.closing.balance.decode = 1737856 ∧
      midpoint.physical.solveEndpoint = some smallerEndpointSolve ∧
      (midpoint.physical.publishEndpoint smallerEndpointSolve).coarse = 5 / 2 ∧
      (midpoint.physical.publishEndpoint smallerEndpointSolve).fine = -1 / 2 ∧
      (midpoint.physical.publishEndpoint smallerEndpointSolve).storage = decodeEnergy (1 / 64) 1737856 ∧
      midpoint.tryEndpoint = .error (.ledger .capacityExhausted, midpoint) ∧
      midpoint.cancel.physical = midpoint.physical.accepted ∧
      midpoint.cancel.ledger.balance = midpoint.ledger.balance ∧
      midpoint.cancel.ledger.availableUnits = midpoint.ledger.balance.decode :=
  ⟨by decide +kernel, by decide +kernel, smallerMidpoint.property, by decide +kernel,
    by decide +kernel, Option.eq_some_of_isSome (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel, smallerEndpointRefused, smallerMidpoint.val.cancel_releases⟩

private def alternativeReceipt : Ledger.Receipt := ⟨0, 0, 12288⟩

private def smallerHold : Ledger.Reservation smallerOpening.ledger.balance :=
  ⟨31744, 82944, by decide +kernel⟩

private theorem alternativePosted :
    smallerHold.post alternativeReceipt = .ok smallerMidpoint.val.ledger.balance :=
  (smallerHold.post_ok_iff _ _).mpr (by decide +kernel)

private def alternativeMidpoint : Ledger.Checkpoint smallerFormat .endpoint :=
  .endpointHeld ⟨smallerOpening.ledger.balance, smallerHold, alternativeReceipt,
    smallerMidpoint.val.ledger.balance, alternativePosted⟩

/-- A different receipt can have the same ledger effect while failing to match
the checked midpoint that authorizes the tied endpoint. -/
theorem same_net_receipt_cannot_pair_midpoint :
    let midpoint := smallerMidpoint.val
    smallerOpening.ledger.postMidpoint smallerHold alternativeReceipt = .ok alternativeMidpoint ∧
      alternativeMidpoint.balance = midpoint.ledger.balance ∧
      alternativeMidpoint.endpointHold.held = midpoint.ledger.endpointHold.held ∧
      ¬ ∃ pair : PairedMidpoint (1 / 64) smallerFormat,
        pair.physical = midpoint.physical ∧ pair.ledger = alternativeMidpoint := by
  refine ⟨smallerOpening.ledger.postMidpoint_accepts _ _ _ alternativePosted, rfl, by decide +kernel, ?_⟩
  rintro ⟨pair, samePhysical, sameLedger⟩
  have receipt := pair.receiptExact
  rw [samePhysical, sameLedger, smallerMidpoint.val.receiptExact] at receipt
  have debit := congrArg Ledger.Receipt.ordinaryDebit (Option.some.inj receipt)
  exact (by decide +kernel : smallerMidpoint.val.ledger.endpointHold.midpointReceipt.ordinaryDebit ≠
    alternativeMidpoint.endpointHold.midpointReceipt.ordinaryDebit) debit

end Controls

end Navier.Semantics.QuantizedWork.ScalarControl
