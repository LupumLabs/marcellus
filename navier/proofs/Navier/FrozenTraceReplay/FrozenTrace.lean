import Init.Data.Vector.OfFn
import Mathlib.Data.Matrix.Mul
import Navier.FrozenTraceReplay.Anchors
import Navier.FrozenTraceReplay.RowCertificate

/-! Exact prefix replay and local charges for a frozen affine trace on interior sites. -/

namespace Navier.FrozenTraceReplay.FrozenTrace

open Matrix
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

variable {K ι : Type*}

private def materialize {α : Type*} {n : ℕ} (index : ι ≃ Fin n) (f : ι → α) :
    Vector α n :=
  Vector.ofFn fun i => f (index.symm i)

@[simp]
private theorem materialize_get {α : Type*} {n : ℕ} (index : ι ≃ Fin n) (f : ι → α) (i : ι) :
    (materialize index f).get (index i) = f i := by
  simp [Vector.get, materialize]

private def readState {n : ℕ} (index : ι ≃ Fin n) (entries : Vector K n) : ι → K :=
  fun i => entries.get (index i)

@[simp]
private theorem readState_materialize {n : ℕ} (index : ι ≃ Fin n) (state : ι → K) :
    readState index (materialize index state) = state :=
  funext (materialize_get index state)

/-- The computed state with lookup in the caller's site coordinates. -/
structure ReplayState {n : ℕ} (index : ι ≃ Fin n) (K : Type*) where
  entries : Vector K n

instance {n : ℕ} (index : ι ≃ Fin n) : CoeFun (ReplayState index K) (fun _ => ι → K) where
  coe state := readState index state.entries

private def readMatrix {n : ℕ} (index : ι ≃ Fin n) (entries : Vector (Vector K n) n) :
    Matrix ι ι K :=
  fun i j => (entries.get (index i)).get (index j)

@[simp]
private theorem readMatrix_materialize {n : ℕ} (index : ι ≃ Fin n) (matrix : Matrix ι ι K) :
    readMatrix index (materialize index fun i => materialize index (matrix i)) = matrix := by
  funext i j
  simp only [readMatrix, materialize_get]

variable [Field K] [LinearOrder K] [Fintype ι]

def Substochastic (matrix : Matrix ι ι K) : Prop :=
  (∀ i j, 0 ≤ matrix i j) ∧ ∀ i, (∑ j, matrix i j) ≤ 1

/-- A stage first applies its interior matrix, then inserts its known forcing, and reads
the new trace with its signed observation and any known observation offset. -/
structure Stage (K ι : Type*) [Field K] [LinearOrder K] [Fintype ι] where
  matrix : Matrix ι ι K
  forcing : ι → K
  observation : AffineRow K ι
  substochastic : Substochastic matrix

/-- The affine state map from the original cut is stored in finite arrays. The index
orders both axes of the matrix and the forcing vector for the entire replay. -/
structure Prefix (K ι : Type*) [Field K] [LinearOrder K] [Fintype ι] where
  size : ℕ
  index : ι ≃ Fin size
  matrixEntries : Vector (Vector K size) size
  forcingEntries : Vector K size
  observation : AffineRow K ι
  substochastic : Substochastic (readMatrix index matrixEntries)

def Prefix.matrix (current : Prefix K ι) : Matrix ι ι K :=
  readMatrix current.index current.matrixEntries

def Prefix.forcing (current : Prefix K ι) (i : ι) : K :=
  current.forcingEntries.get (current.index i)

private def Prefix.ofAffine {n : ℕ} (index : ι ≃ Fin n) (matrix : Matrix ι ι K)
    (forcing : ι → K) (observation : AffineRow K ι) (substochastic : Substochastic matrix) :
    Prefix K ι where
  size := n
  index := index
  matrixEntries := materialize index fun i => materialize index (matrix i)
  forcingEntries := materialize index forcing
  observation := observation
  substochastic := by simpa only [readMatrix_materialize] using substochastic

def Stage.apply (stage : Stage K ι) (state : ι → K) : ι → K :=
  stage.matrix *ᵥ state + stage.forcing

def Stage.localIncrement (stage : Stage K ι) (previous : AffineRow K ι) : ι → K :=
  stage.observation.coefficient ᵥ* stage.matrix - previous.coefficient

/-- Compute a charge from the two observations on either side of this very stage. -/
def Stage.localCharge (stage : Stage K ι) (previous : AffineRow K ι) : K :=
  ∑ i, |stage.localIncrement previous i|

def Prefix.apply (current : Prefix K ι) (input : ι → K) : ι → K :=
  current.matrix *ᵥ input + current.forcing

/-- Pull the current observation back to the original cut. The emitted row stores
its own coefficient vector so it can release the prefix matrix. -/
def Prefix.affineRow (current : Prefix K ι) : AffineRow K ι :=
  let index := current.index
  let entries := materialize index (current.observation.coefficient ᵥ* current.matrix)
  { coefficient := fun i => entries.get (index i)
    offset := current.observation.coefficient ⬝ᵥ current.forcing + current.observation.offset }

@[simp]
theorem Prefix.affineRow_coefficient (current : Prefix K ι) :
    current.affineRow.coefficient = current.observation.coefficient ᵥ* current.matrix := by
  funext i
  simp only [Prefix.affineRow, materialize_get]

@[simp]
theorem Prefix.affineRow_offset (current : Prefix K ι) :
    current.affineRow.offset =
      current.observation.coefficient ⬝ᵥ current.forcing + current.observation.offset :=
  rfl

theorem Prefix.affineRow_eval (current : Prefix K ι) (input : ι → K) :
    current.affineRow.eval input = current.observation.eval (current.apply input) := by
  change current.affineRow.coefficient ⬝ᵥ input + current.affineRow.offset =
    current.observation.coefficient ⬝ᵥ (current.matrix *ᵥ input + current.forcing) +
      current.observation.offset
  rw [Prefix.affineRow_coefficient, Prefix.affineRow_offset, dotProduct_add, dotProduct_mulVec,
    add_assoc]

private def replayEntries {n : ℕ} (index : ι ≃ Fin n) :
    Vector K n → List (Stage K ι) → Vector K n
  | state, [] => state
  | state, stage :: remaining =>
    replayEntries index (materialize index (stage.apply (readState index state))) remaining

/-- Apply the stages in chronological order, storing each state before the next stage.
The result shares the final vector across all coordinate reads. -/
def replay {n : ℕ} (index : ι ≃ Fin n) (state : ι → K) (stages : List (Stage K ι)) :
    ReplayState index K :=
  ⟨replayEntries index (materialize index state) stages⟩

@[simp]
theorem replay_nil {n : ℕ} (index : ι ≃ Fin n) (state : ι → K) :
    (replay index state [] : ι → K) = state :=
  readState_materialize index state

@[simp]
theorem replay_cons {n : ℕ} (index : ι ≃ Fin n) (state : ι → K) (stage : Stage K ι)
    (remaining : List (Stage K ι)) :
    replay index state (stage :: remaining) = replay index (stage.apply state) remaining := by
  simp only [replay, replayEntries, readState_materialize]

/-- The local observation at the end of the list, including its known offset. -/
def observationAfter : AffineRow K ι → List (Stage K ι) → AffineRow K ι
  | observation, [] => observation
  | _, stage :: remaining => observationAfter stage.observation remaining

variable [IsStrictOrderedRing K]

theorem Substochastic.one [DecidableEq ι] : Substochastic (1 : Matrix ι ι K) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · rw [Matrix.one_apply]
    split <;> simp
  · simp [Matrix.one_apply]

theorem Substochastic.mul {A B : Matrix ι ι K} (hA : Substochastic A) (hB : Substochastic B) :
    Substochastic (A * B) := by
  refine ⟨fun i j => Finset.sum_nonneg fun k _ => mul_nonneg (hA.1 i k) (hB.1 k j), fun i => ?_⟩
  calc
    (∑ j, (A * B) i j) = ∑ k, A i k * ∑ j, B k j := by
      simp only [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ k, A i k * 1 :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hB.2 k) (hA.1 i k)
    _ ≤ 1 := by simpa only [mul_one] using hA.2 i

/-- Interior mass loss only decreases the one-norm of a signed row. -/
theorem Substochastic.vecMul_oneNorm_le {A : Matrix ι ι K} (hA : Substochastic A) (row : ι → K) :
    (∑ j, |(row ᵥ* A) j|) ≤ ∑ i, |row i| := by
  calc
    _ ≤ ∑ j, ∑ i, |row i * A i j| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, ∑ i, |row i| * A i j := by
      simp only [abs_mul, abs_of_nonneg (hA.1 _ _)]
    _ = ∑ i, |row i| * ∑ j, A i j := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ i, |row i| * 1 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hA.2 i) (abs_nonneg _)
    _ = ∑ i, |row i| := by simp only [mul_one]

/-- Start with the input at the outgoing cut and its initial observation. -/
def Prefix.initial [DecidableEq ι] {n : ℕ} (index : ι ≃ Fin n)
    (observation : AffineRow K ι) : Prefix K ι :=
  Prefix.ofAffine index 1 0 observation Substochastic.one

/-- Compose the next stage on the left and insert its forcing after its own matrix. -/
def Prefix.advance (current : Prefix K ι) (stage : Stage K ι) : Prefix K ι :=
  Prefix.ofAffine current.index (stage.matrix * current.matrix)
    (stage.matrix *ᵥ current.forcing + stage.forcing) stage.observation
    (stage.substochastic.mul current.substochastic)

@[simp]
theorem Prefix.initial_matrix [DecidableEq ι] {n : ℕ} (index : ι ≃ Fin n)
    (observation : AffineRow K ι) : (Prefix.initial index observation).matrix = 1 := by
  simp only [Prefix.initial, Prefix.ofAffine, Prefix.matrix, readMatrix_materialize]

@[simp]
theorem Prefix.initial_forcing [DecidableEq ι] {n : ℕ} (index : ι ≃ Fin n)
    (observation : AffineRow K ι) : (Prefix.initial index observation).forcing = 0 := by
  funext i
  exact materialize_get index (0 : ι → K) i

@[simp]
theorem Prefix.initial_observation [DecidableEq ι] {n : ℕ} (index : ι ≃ Fin n)
    (observation : AffineRow K ι) : (Prefix.initial index observation).observation = observation :=
  rfl

@[simp]
theorem Prefix.advance_matrix (current : Prefix K ι) (stage : Stage K ι) :
    (current.advance stage).matrix = stage.matrix * current.matrix := by
  simp only [Prefix.advance, Prefix.ofAffine, Prefix.matrix, readMatrix_materialize]

@[simp]
theorem Prefix.advance_forcing (current : Prefix K ι) (stage : Stage K ι) :
    (current.advance stage).forcing = stage.matrix *ᵥ current.forcing + stage.forcing := by
  funext i
  exact materialize_get current.index (stage.matrix *ᵥ current.forcing + stage.forcing) i

@[simp]
theorem Prefix.advance_observation (current : Prefix K ι) (stage : Stage K ι) :
    (current.advance stage).observation = stage.observation :=
  rfl

def Prefix.after : Prefix K ι → List (Stage K ι) → Prefix K ι
  | current, [] => current
  | current, stage :: remaining => (current.advance stage).after remaining

@[simp]
theorem Prefix.initial_apply [DecidableEq ι] {n : ℕ} (index : ι ≃ Fin n)
    (observation : AffineRow K ι) (input : ι → K) :
    (Prefix.initial index observation).apply input = input := by
  simp [Prefix.apply]

@[simp]
theorem Prefix.advance_apply (current : Prefix K ι) (stage : Stage K ι) (input : ι → K) :
    (current.advance stage).apply input = stage.apply (current.apply input) := by
  simp [Prefix.apply, Stage.apply, Matrix.mulVec_add, add_assoc]

@[simp]
theorem Prefix.after_append (current : Prefix K ι) (before stages : List (Stage K ι)) :
    current.after (before ++ stages) = (current.after before).after stages := by
  induction before generalizing current with
  | nil => rfl
  | cons stage before ih => exact ih (current.advance stage)

theorem Prefix.after_apply (current : Prefix K ι) (stages : List (Stage K ι)) (input : ι → K) :
    (current.after stages).apply input = (replay current.index (current.apply input) stages : ι → K) := by
  induction stages generalizing current with
  | nil => exact (replay_nil current.index (current.apply input)).symm
  | cons stage remaining ih =>
    simp only [Prefix.after, replay_cons, ih, Prefix.advance_apply]
    rfl

theorem Prefix.after_observation (current : Prefix K ι) (stages : List (Stage K ι)) :
    (current.after stages).observation = observationAfter current.observation stages := by
  induction stages generalizing current with
  | nil => rfl
  | cons stage remaining ih => exact ih (current.advance stage)

/-- The pulled-back increment is the local signed increment through the common earlier prefix. -/
theorem Prefix.advance_affineRow_coefficient_sub (current : Prefix K ι) (stage : Stage K ι) :
    (current.advance stage).affineRow.coefficient - current.affineRow.coefficient =
      stage.localIncrement current.observation ᵥ* current.matrix := by
  simp only [Prefix.affineRow_coefficient, Prefix.advance_observation, Prefix.advance_matrix,
    Stage.localIncrement, Matrix.sub_vecMul, Matrix.vecMul_vecMul]

theorem Prefix.advance_affineRow_oneNorm_le (current : Prefix K ι) (stage : Stage K ι) :
    (∑ i, |current.affineRow.coefficient i - (current.advance stage).affineRow.coefficient i|) ≤
      stage.localCharge current.observation := by
  calc
    _ = ∑ i, |((current.advance stage).affineRow.coefficient - current.affineRow.coefficient) i| := by
      simp only [Pi.sub_apply, abs_sub_comm]
    _ ≤ stage.localCharge current.observation := by
      rw [Prefix.advance_affineRow_coefficient_sub]
      exact current.substochastic.vecMul_oneNorm_le (stage.localIncrement current.observation)

/-- Scan successors of a prefix, deriving each charge and row from the same stage.
An earlier uncharged history can be represented by `Prefix.after` before this scan. -/
def chargedEdges : Prefix K ι → List (Stage K ι) → List (K × AffineRow K ι)
  | _, [] => []
  | current, stage :: remaining =>
    let next := current.advance stage
    (stage.localCharge current.observation, next.affineRow) :: chargedEdges next remaining

/-- The local charge list depends just on the entering observation and the scanned stages. -/
def localCharges : AffineRow K ι → List (Stage K ι) → List K
  | _, [] => []
  | observation, stage :: remaining =>
    stage.localCharge observation :: localCharges stage.observation remaining

theorem chargedEdges_charges (current : Prefix K ι) (stages : List (Stage K ι)) :
    (chargedEdges current stages).map Prod.fst = localCharges current.observation stages := by
  induction stages generalizing current with
  | nil => rfl
  | cons stage remaining ih =>
    exact congrArg (stage.localCharge current.observation :: ·) (ih (current.advance stage))

theorem totalCharge_chargedEdges (current : Prefix K ι) (stages : List (Stage K ι)) :
    totalCharge (chargedEdges current stages) = (localCharges current.observation stages).sum := by
  rw [totalCharge, chargedEdges_charges]

theorem chargedEdges_bound (current : Prefix K ι) (stages : List (Stage K ι)) :
    EdgeChargesBound (fun a b => ∑ i, |a.coefficient i - b.coefficient i|)
      current.affineRow (chargedEdges current stages) := by
  induction stages generalizing current with
  | nil => trivial
  | cons stage remaining ih =>
    exact ⟨current.advance_affineRow_oneNorm_le stage, ih (current.advance stage)⟩

@[simp]
theorem chargedEdges_length (current : Prefix K ι) (stages : List (Stage K ι)) :
    (chargedEdges current stages).length = stages.length := by
  induction stages generalizing current with
  | nil => rfl
  | cons stage remaining ih => simp only [chargedEdges, List.length_cons, ih]

theorem chargedEdges_take (current : Prefix K ι) (stages : List (Stage K ι)) (k : ℕ) :
    (chargedEdges current stages).take k = chargedEdges current (stages.take k) := by
  induction k generalizing current stages with
  | zero => rfl
  | succ k ih => cases stages <;> simp [chargedEdges, ih]

@[simp]
theorem traceAfter_chargedEdges (current : Prefix K ι) (stages : List (Stage K ι)) :
    traceAfter current.affineRow (chargedEdges current stages) = (current.after stages).affineRow := by
  induction stages generalizing current with
  | nil => rfl
  | cons stage remaining ih => exact ih (current.advance stage)

/-- At position `k` of the charged bracket, the actual row evaluates by replay from the
original cut through the uncharged history and the first `k` bracket stages. -/
theorem traceAfter_chargedEdges_take_eval [DecidableEq ι] {n : ℕ} (index : ι ≃ Fin n)
    (initial : AffineRow K ι)
    (before stages : List (Stage K ι)) (k : ℕ) (input : ι → K) :
    let current := (Prefix.initial index initial).after before
    (traceAfter current.affineRow ((chargedEdges current stages).take k)).eval input =
      (observationAfter initial (before ++ stages.take k)).eval
        (replay index input (before ++ stages.take k)) := by
  dsimp only
  rw [chargedEdges_take, traceAfter_chargedEdges, ← Prefix.after_append, Prefix.affineRow_eval,
    Prefix.after_observation, Prefix.after_apply, Prefix.initial_apply, Prefix.initial_observation]
  rfl

def traceRows (current : Prefix K ι) (stages : List (Stage K ι)) : List (AffineRow K ι) :=
  current.affineRow :: (chargedEdges current stages).map Prod.snd

end Navier.FrozenTraceReplay.FrozenTrace
