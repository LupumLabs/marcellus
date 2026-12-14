import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.PowersetCard

/-! # Neutral-return memory of a finite relay grid

An integer extremum denotes two monotone legs from zero to that level and back to zero.
The upward threshold of row `i` is `i + 1`, and the downward threshold of column `j`
is `-(j + 1)`. Reaching a threshold switches its relay. Initially all relays are off.
-/

namespace Max.RelayMemory

open scoped BigOperators

set_option autoImplicit false

/-- The active cells in each row form a right suffix. Suffix lengths are nonincreasing. -/
@[ext] structure Staircase (m n : ℕ) where
  rowLength : Fin m → ℕ
  bounded : ∀ i, rowLength i ≤ n
  antitone : Antitone rowLength

abbrev Cells (m n : ℕ) := Fin m → Fin n → Bool

/-- The binary relay update for a complete excursion, with inclusive thresholds. -/
def cellStep {m n : ℕ} (cells : Cells m n) (extremum : ℤ) : Cells m n := fun i j =>
  if (i.val : ℤ) + 1 ≤ extremum then true
  else if extremum ≤ -((j.val : ℤ) + 1) then false
  else cells i j

/-- Replay the registered excursions starting with every relay off. -/
def replayCells (m n : ℕ) (history : List ℤ) : Cells m n :=
  history.foldl cellStep (fun _ _ => false)

namespace Staircase

variable {m n : ℕ}

def empty (m n : ℕ) : Staircase m n where
  rowLength _ := 0
  bounded _ := Nat.zero_le _
  antitone := fun _ _ _ => le_rfl

/-- A positive peak fills every row whose upward threshold is reached. -/
def fill (s : Staircase m n) (peak : ℕ) : Staircase m n where
  rowLength i := if i.val < peak then n else s.rowLength i
  bounded i := by
    split
    · exact le_rfl
    · exact s.bounded i
  antitone := by
    intro i j hij
    change i.val ≤ j.val at hij
    by_cases hi : i.val < peak
    · simp only [hi, if_true]
      split
      · exact le_rfl
      · exact s.bounded j
    · have hj : ¬j.val < peak := by omega
      simpa only [hi, hj, if_false] using s.antitone (show i ≤ j from hij)

/-- A negative excursion removes the columns to the left of the retained suffix. -/
def crop (s : Staircase m n) (retained : ℕ) : Staircase m n where
  rowLength i := min (s.rowLength i) retained
  bounded i := (min_le_left _ _).trans (s.bounded i)
  antitone := fun _ _ hij => min_le_min_right _ (s.antitone hij)

@[simp] theorem fill_zero (s : Staircase m n) : s.fill 0 = s := by
  apply Staircase.ext
  funext i
  simp [fill]

@[simp] theorem crop_full (s : Staircase m n) : s.crop n = s := by
  apply Staircase.ext
  funext i
  simp [crop, min_eq_left (s.bounded i)]

/-- The positive or negative part of the signed extremum determines the update. -/
def step (s : Staircase m n) (extremum : ℤ) : Staircase m n :=
  (s.fill extremum.toNat).crop (n - (-extremum).toNat)

@[simp] theorem step_natCast (s : Staircase m n) (k : ℕ) : s.step (k : ℤ) = s.fill k := by
  have h : (-(k : ℤ)).toNat = 0 := by omega
  simp [step, h]

@[simp] theorem step_neg_natCast (s : Staircase m n) (l : ℕ) :
    s.step (-(l : ℤ)) = s.crop (n - l) := by
  have h : (-(l : ℤ)).toNat = 0 := by omega
  simp [step, h]

def replay (s : Staircase m n) (history : List ℤ) : Staircase m n := history.foldl step s

@[simp] theorem replay_nil (s : Staircase m n) : s.replay [] = s := rfl

@[simp] theorem replay_cons (s : Staircase m n) (peak : ℤ) (history : List ℤ) :
    s.replay (peak :: history) = (s.step peak).replay history := rfl

/-- A replayed staircase suffices to continue the exact evolution at the next return. -/
theorem replay_append (s : Staircase m n) (past future : List ℤ) :
    s.replay (past ++ future) = (s.replay past).replay future :=
  List.foldl_append

def fromHistory (m n : ℕ) (history : List ℤ) : Staircase m n := (empty m n).replay history

/-- Check the claimed state against replay of a supplied excursion log. -/
def matchesHistory (history : List ℤ) (s : Staircase m n) : Bool :=
  decide (∀ i, (fromHistory m n history).rowLength i = s.rowLength i)

@[simp] theorem matchesHistory_iff (history : List ℤ) (s : Staircase m n) :
    matchesHistory history s = true ↔ fromHistory m n history = s := by
  simp only [matchesHistory, decide_eq_true_eq]
  exact ⟨fun h => Staircase.ext (funext h), fun h i => congrFun (congrArg rowLength h) i⟩

/-- Decode each suffix into the active Boolean cells of its row. -/
def cells (s : Staircase m n) : Cells m n := fun i j => decide (n - s.rowLength i ≤ j.val)

@[simp] theorem cells_empty (m n : ℕ) : (empty m n).cells = fun _ _ => false := by
  funext i j
  simp [cells, empty, Nat.not_le_of_lt j.isLt]

private theorem crop_suffix (length depth : ℕ) (j : Fin n) :
    n - min length (n - depth) ≤ j.val ↔ n - length ≤ j.val ∧ depth ≤ j.val := by
  have hj := j.isLt
  rcases le_total length (n - depth) with h | h
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right h]
    omega

/-- The compressed update agrees cell by cell with the inclusive threshold rule. -/
theorem cells_step (s : Staircase m n) (extremum : ℤ) :
    (s.step extremum).cells = cellStep s.cells extremum := by
  funext i j
  simp only [cells, step, crop, fill, crop_suffix, cellStep]
  by_cases hup : (i.val : ℤ) + 1 ≤ extremum
  · have reached : i.val < extremum.toNat := by omega
    have noCrop : (-extremum).toNat = 0 := by omega
    simp [hup, reached, noCrop]
  · have unreached : ¬i.val < extremum.toNat := by omega
    by_cases hdown : extremum ≤ -((j.val : ℤ) + 1)
    · have cleared : ¬(-extremum).toNat ≤ j.val := by omega
      rw [if_neg hup, if_neg unreached, if_pos hdown]
      simp [cleared]
    · have survives : (-extremum).toNat ≤ j.val := by omega
      rw [if_neg hup, if_neg unreached, if_neg hdown]
      simp [survives]

theorem cells_replay (s : Staircase m n) (history : List ℤ) :
    (s.replay history).cells = history.foldl cellStep s.cells := by
  induction history generalizing s with
  | nil => rfl
  | cons peak history ih =>
    simpa only [replay_cons, List.foldl_cons, cells_step] using ih (s.step peak)

/-- In particular, every initialized cell replay preserves the staircase invariant. -/
theorem cells_fromHistory (m n : ℕ) (history : List ℤ) :
    (fromHistory m n history).cells = replayCells m n history := by
  rw [fromHistory, cells_replay, cells_empty, replayCells]

theorem cells_injective : Function.Injective (cells : Staircase m n → Cells m n) := by
  have le_of_equal (s t : Staircase m n) (same : s.cells = t.cells) (i : Fin m) :
      s.rowLength i ≤ t.rowLength i := by
    by_contra h
    have bound := s.bounded i
    let j : Fin n := ⟨n - s.rowLength i, by omega⟩
    have hCell := congrFun (congrFun same i) j
    have off : ¬n - t.rowLength i ≤ j.val := by
      dsimp [j]
      omega
    simp [cells, j, off] at hCell
  intro s t same
  apply Staircase.ext
  funext i
  exact le_antisymm (le_of_equal s t same i) (le_of_equal t s same.symm i)

private def realizePrefix (target : Staircase m n) : (k : ℕ) → k ≤ m → List ℤ
  | 0, _ => []
  | k + 1, hk =>
      (↑(k + 1) : ℤ) :: -(↑(n - target.rowLength ⟨k, by omega⟩) : ℤ) ::
        realizePrefix target k (by omega)

private theorem replay_realizePrefix (target : Staircase m n) (k : ℕ) (hk : k ≤ m)
    (s : Staircase m n) (ready : ∀ i : Fin m, k ≤ i.val → s.rowLength i = target.rowLength i) :
    s.replay (realizePrefix target k hk) = target := by
  induction k generalizing s with
  | zero =>
    apply Staircase.ext
    funext i
    exact ready i (Nat.zero_le _)
  | succ k ih =>
    rw [realizePrefix, replay_cons, replay_cons, step_natCast, step_neg_natCast]
    apply ih
    intro i hi
    let row : Fin m := ⟨k, by omega⟩
    have hBound := target.bounded row
    have hRetained : n - (n - target.rowLength row) = target.rowLength row := by omega
    change min (if i.val < k + 1 then n else s.rowLength i)
      (n - (n - target.rowLength row)) = target.rowLength i
    rw [hRetained]
    by_cases h : i.val < k + 1
    · have heq : i = row := Fin.ext (by dsimp [row]; omega)
      rw [if_pos h, heq, min_eq_right hBound]
    · have hLower := target.antitone (show row ≤ i from hi)
      rw [if_neg h, ready i (by omega), min_eq_left hLower]

/-- Construct a replay from the lowest row up. Each crop preserves the rows already set. -/
def realizingHistory (target : Staircase m n) : List ℤ := realizePrefix target m le_rfl

theorem fromHistory_realizingHistory (target : Staircase m n) :
    fromHistory m n target.realizingHistory = target := by
  apply replay_realizePrefix
  intro i hi
  exact (Nat.not_le_of_lt i.isLt hi).elim

/-- Exactly the right-suffix staircases occur under initialized cell replay. -/
theorem reachable_cells_iff (configuration : Cells m n) :
    (∃ history, replayCells m n history = configuration) ↔
      ∃ s : Staircase m n, s.cells = configuration := by
  constructor
  · rintro ⟨history, h⟩
    exact ⟨fromHistory m n history, (cells_fromHistory m n history).trans h⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s.realizingHistory, by rw [← cells_fromHistory, fromHistory_realizingHistory]⟩

section Readout

variable {R : Type*} [AddCommMonoid R]

/-- The suffix weight of one row. -/
def rowMagnetization (weights : Fin n → R) (length : ℕ) : R :=
  ∑ j : Fin n, if n - length ≤ j.val then weights j else 0

/-- The total weight of the active relays. -/
def magnetization (s : Staircase m n) (weights : Fin m → Fin n → R) : R :=
  ∑ i : Fin m, rowMagnetization (weights i) (s.rowLength i)

theorem magnetization_eq_sum_cells (s : Staircase m n) (weights : Fin m → Fin n → R) :
    s.magnetization weights = ∑ i : Fin m, ∑ j : Fin n, if s.cells i j then weights i j else 0 := by
  simp [magnetization, rowMagnetization, cells]

/-- The weight still off in one row. -/
def missingWeight (weights : Fin n → R) (length : ℕ) : R :=
  ∑ j : Fin n, if j.val < n - length then weights j else 0

private theorem row_full (weights : Fin n → R) (length : ℕ) :
    rowMagnetization weights n = rowMagnetization weights length + missingWeight weights length := by
  rw [rowMagnetization, rowMagnetization, missingWeight, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j.val < n - length <;> simp [h, not_le.mpr, not_lt.mp]

/-- Adjacent positive peaks differ by the weight still off in the newly filled row. -/
theorem adjacent_positive_reads (s : Staircase m n) (weights : Fin m → Fin n → R) (i : Fin m) :
    (s.fill (i.val + 1)).magnetization weights =
      (s.fill i.val).magnetization weights + missingWeight (weights i) (s.rowLength i) := by
  have row_step (row : Fin m) :
      rowMagnetization (weights row) ((s.fill (i.val + 1)).rowLength row) =
        rowMagnetization (weights row) ((s.fill i.val).rowLength row) +
          (if row = i then missingWeight (weights i) (s.rowLength i) else 0) := by
    by_cases heq : row = i
    · subst row
      simpa [fill] using row_full (weights i) (s.rowLength i)
    · have hpeaks : row.val < i.val + 1 ↔ row.val < i.val := by
        have hne : row.val ≠ i.val := fun h => heq (Fin.ext h)
        omega
      simp only [fill, heq, hpeaks, if_false, add_zero]
  unfold magnetization
  calc
    _ = ∑ row : Fin m, (rowMagnetization (weights row) ((s.fill i.val).rowLength row) +
          (if row = i then missingWeight (weights i) (s.rowLength i) else 0)) :=
      Finset.sum_congr rfl fun row _ => row_step row
    _ = _ := by rw [Finset.sum_add_distrib]; simp

variable [LinearOrder R] [IsOrderedCancelAddMonoid R]

private theorem missingWeight_lt (weights : Fin n → R) (positive : ∀ j, 0 < weights j)
    {a b : ℕ} (hab : a < b) (hb : b ≤ n) : missingWeight weights b < missingWeight weights a := by
  unfold missingWeight
  apply Finset.sum_lt_sum
  · intro j _
    by_cases h : j.val < n - b
    · have ha : j.val < n - a := by omega
      simp [h, ha]
    · by_cases ha : j.val < n - a
      · simpa [h, ha] using (positive j).le
      · simp [h, ha]
  · have hj : n - b < n := by omega
    refine ⟨⟨n - b, hj⟩, Finset.mem_univ _, ?_⟩
    have ha : n - b < n - a := by omega
    simpa [ha] using positive ⟨n - b, hj⟩

/-- The full family of single positive rises, including the neutral read, determines the state. -/
theorem positive_reads_injective (weights : Fin m → Fin n → R)
    (positive : ∀ i j, 0 < weights i j) : Function.Injective
      (fun (s : Staircase m n) (k : Fin (m + 1)) => (s.fill k.val).magnetization weights) := by
  intro s t same
  apply Staircase.ext
  funext i
  have low := congrFun same i.castSucc
  have high := congrFun same i.succ
  change (s.fill i.val).magnetization weights = (t.fill i.val).magnetization weights at low
  change (s.fill (i.val + 1)).magnetization weights =
    (t.fill (i.val + 1)).magnetization weights at high
  rw [adjacent_positive_reads, adjacent_positive_reads, low] at high
  have missing := add_left_cancel high
  apply le_antisymm
  · by_contra h
    exact (missingWeight_lt (weights i) (positive i) (lt_of_not_ge h) (s.bounded i)).ne missing
  · by_contra h
    exact (missingWeight_lt (weights i) (positive i) (lt_of_not_ge h) (t.bounded i)).ne missing.symm

/-- Distinct staircases give different reads after some single nonnegative excursion. -/
theorem exists_distinguishing_peak (weights : Fin m → Fin n → R)
    (positive : ∀ i j, 0 < weights i j) {s t : Staircase m n} (different : s ≠ t) :
    ∃ k : Fin (m + 1), (s.fill k.val).magnetization weights ≠ (t.fill k.val).magnetization weights := by
  classical
  by_contra h
  apply different (positive_reads_injective weights positive (funext fun k => ?_))
  by_contra unequal
  exact h ⟨k, unequal⟩

/-- An exact deterministic restart reader of history codes separates all realizing histories. -/
theorem restart_encoding_injective {Code : Type*} (weights : Fin m → Fin n → R)
    (positive : ∀ i j, 0 < weights i j) (encode : List ℤ → Code)
    (resume : Code → List ℤ → R)
    (sound : ∀ past future, resume (encode past) future =
      ((fromHistory m n past).replay future).magnetization weights) :
    Function.Injective (fun s : Staircase m n => encode s.realizingHistory) := by
  intro s t same
  apply positive_reads_injective weights positive
  funext k
  simpa only [sound, fromHistory_realizingHistory, replay_cons, replay_nil, step_natCast] using
    congrArg (fun code => resume code [(k.val : ℤ)]) same

end Readout

private def toOrderEmbedding (s : Staircase m n) : Fin m ↪o Fin (m + n) :=
  let positions (i : Fin m) : Fin (m + n) := ⟨i.val + (n - s.rowLength i), by
    have bound := i.isLt
    omega⟩
  OrderEmbedding.ofStrictMono positions (by
    intro i j hij
    have ordered := s.antitone hij.le
    change i.val < j.val at hij
    change i.val + (n - s.rowLength i) < j.val + (n - s.rowLength j)
    omega)

private theorem embedding_offsets_monotone (e : Fin m ↪o Fin (m + n)) :
    Monotone (fun i => (e i).val - i.val) := by
  cases m with
  | zero => intro i; exact i.elim0
  | succ m =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have ordered := e.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    change (e i.castSucc).val < (e i.succ).val at ordered
    change (e i.castSucc).val - i.val ≤ (e i.succ).val - (i.val + 1)
    omega

private theorem embedding_index_le (e : Fin m ↪o Fin (m + n)) (i : Fin m) :
    i.val ≤ (e i).val := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have ordered := e.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      change (e i.castSucc).val < (e i.succ).val at ordered
      change i.val ≤ (e i.castSucc).val at ih
      change i.val + 1 ≤ (e i.succ).val
      omega

private theorem embedding_offset_le (e : Fin m ↪o Fin (m + n)) (i : Fin m) :
    (e i).val - i.val ≤ n := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    have ordered := embedding_offsets_monotone e (Fin.le_last i)
    have bound := (e (Fin.last m)).isLt
    change (e i).val - i.val ≤ (e (Fin.last m)).val - m at ordered
    omega

private def ofOrderEmbedding (e : Fin m ↪o Fin (m + n)) : Staircase m n where
  rowLength i := n - ((e i).val - i.val)
  bounded _ := Nat.sub_le _ _
  antitone := fun _ _ ordered => Nat.sub_le_sub_left (embedding_offsets_monotone e ordered) n

/-- The zero-based positions of the `m` vertical steps among the `m + n` boundary steps. -/
private def orderEmbeddingEquiv (m n : ℕ) : Staircase m n ≃ (Fin m ↪o Fin (m + n)) where
  toFun := toOrderEmbedding
  invFun := ofOrderEmbedding
  left_inv s := by
    apply Staircase.ext
    funext i
    change n - ((i.val + (n - s.rowLength i)) - i.val) = s.rowLength i
    have bound := s.bounded i
    omega
  right_inv e := by
    apply RelEmbedding.ext
    intro i
    apply Fin.ext
    change i.val + (n - (n - ((e i).val - i.val))) = (e i).val
    have low := embedding_index_le e i
    have high := embedding_offset_le e i
    omega

private def embeddingEquivSubsets (m n : ℕ) :
    (Fin m ↪o Fin (m + n)) ≃ Set.powersetCard (Fin (m + n)) m where
  toFun e := Set.powersetCard.ofCard (s := Finset.univ.map e.toEmbedding) (by simp)
  invFun s := s.val.orderEmbOfFin (Set.powersetCard.card_eq s)
  left_inv e := by
    symm
    apply Finset.orderEmbOfFin_unique'
    intro i
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  right_inv s := by
    apply Subtype.ext
    exact Finset.map_orderEmbOfFin_univ s.val (Set.powersetCard.card_eq s)

instance : Finite (Staircase m n) :=
  Finite.of_equiv _ ((orderEmbeddingEquiv m n).trans (embeddingEquivSubsets m n)).symm

/-- The exact number of reachable staircase states. -/
theorem staircase_card (m n : ℕ) : Nat.card (Staircase m n) = (m + n).choose m := by
  rw [Nat.card_congr ((orderEmbeddingEquiv m n).trans (embeddingEquivSubsets m n)),
    Set.powersetCard.card, Nat.card_fin]

/-- Each staircase represents a unique reachable Boolean configuration. -/
theorem reachable_cells_card (m n : ℕ) :
    Nat.card {configuration : Cells m n // ∃ history, replayCells m n history = configuration} =
      (m + n).choose m := by
  classical
  let encode (s : Staircase m n) :
      {configuration : Cells m n // ∃ history, replayCells m n history = configuration} :=
    ⟨s.cells, (reachable_cells_iff _).mpr ⟨s, rfl⟩⟩
  have bijective : Function.Bijective encode := by
    refine ⟨fun _ _ h => cells_injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨configuration, reachable⟩
    obtain ⟨s, hs⟩ := (reachable_cells_iff configuration).mp reachable
    exact ⟨s, Subtype.ext hs⟩
  exact (Nat.card_congr (Equiv.ofBijective encode bijective)).symm.trans (staircase_card m n)

/-- Every finite exact restart encoding needs at least as many codes as staircases. -/
theorem restart_encoding_card_lower_bound {Code R : Type*} [Finite Code]
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    (weights : Fin m → Fin n → R) (positive : ∀ i j, 0 < weights i j)
    (encode : List ℤ → Code) (resume : Code → List ℤ → R)
    (sound : ∀ past future, resume (encode past) future =
      ((fromHistory m n past).replay future).magnetization weights) :
    (m + n).choose m ≤ Nat.card Code := by
  rw [← staircase_card]
  exact Nat.card_le_card_of_injective _ (restart_encoding_injective weights positive encode resume sound)

end Staircase

end Max.RelayMemory
