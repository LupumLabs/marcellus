import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Order.Interval.Set.OrdConnected

/-! At-most occupancy recurrence for compatible carrier prefixes.
The interpolation problem supplies the cut domains and local compatibility conditions. -/

namespace Navier.CarrierOccupancy.Budget

/-- The conditions at one middle cell after the cut domains have been formed.
The path supplies equality for zero occupancy and strict increase for positive occupancy. -/
structure Cell (α : Type*) where
  rightDomain : Set α
  zeroAllowed : α → Prop
  positiveAllowed : α → α → Prop

namespace Cell

variable {α : Type*}

/-- A zero transition keeps the same carrier prefix. -/
def zeroImage (cell : Cell α) (input : Set α) : Set α :=
  {y | y ∈ cell.rightDomain ∧ y ∈ input ∧ cell.zeroAllowed y}

/-- The image of compatible strict increases from the given predecessor set. -/
def positiveImage [LT α] (cell : Cell α) (input : Set α) : Set α :=
  {y | y ∈ cell.rightDomain ∧ ∃ x ∈ input, x < y ∧ cell.positiveAllowed x y}

@[simp] theorem positiveImage_empty [LT α] (cell : Cell α) : cell.positiveImage ∅ = ∅ := by
  ext y
  simp [positiveImage]

/-- The two input sets allow a transition to preserve the budget or spend one unit. -/
def advance [LT α] (cell : Cell α) (keep spend : Set α) : Set α :=
  cell.zeroImage keep ∪ cell.positiveImage spend

/-- The local condition needed to propagate interval reachability through a cell. -/
def PreservesOrdConnected [Preorder α] (cell : Cell α) (leftDomain : Set α) : Prop :=
  ∀ ⦃keep spend : Set α⦄, spend ⊆ keep → keep ⊆ leftDomain →
    keep.OrdConnected → spend.OrdConnected → (cell.advance keep spend).OrdConnected

/-- In a cell without interior pivots, the cut domains supply the node conditions.
The optional flag can disable strict increases for the whole cell. -/
def noPivot (rightDomain : Set α) (positiveEnabled : Bool := true) : Cell α where
  rightDomain := rightDomain
  zeroAllowed _ := True
  positiveAllowed _ _ := positiveEnabled = true

/-- Nesting joins the identity image to the strict-increase image. Each positive
output is justified by an actual predecessor, including for open intervals. -/
theorem noPivot_advance_ordConnected [LinearOrder α]
    {rightDomain keep spend : Set α} {positiveEnabled : Bool}
    (hRight : rightDomain.OrdConnected) (hKeep : keep.OrdConnected) (hNested : spend ⊆ keep) :
    ((noPivot rightDomain positiveEnabled).advance keep spend).OrdConnected := by
  refine ⟨fun x hx y hy z hz => ?_⟩
  have right_mem {q : α} (hq : q ∈ (noPivot rightDomain positiveEnabled).advance keep spend) :
      q ∈ rightDomain := by
    rcases hq with hq | hq
    · exact hq.1
    · exact hq.1
  have hzRight := hRight.out (right_mem hx) (right_mem hy) hz
  rcases hx with ⟨_, hxKeep, _⟩ | ⟨_, p, hpSpend, hpx, enabled⟩
  · rcases hy with ⟨_, hyKeep, _⟩ | ⟨_, p, hpSpend, _, enabled⟩
    · exact Or.inl ⟨hzRight, hKeep.out hxKeep hyKeep hz, trivial⟩
    · rcases le_or_gt z p with hzp | hpz
      · exact Or.inl ⟨hzRight, hKeep.out hxKeep (hNested hpSpend) ⟨hz.1, hzp⟩, trivial⟩
      · exact Or.inr ⟨hzRight, p, hpSpend, hpz, enabled⟩
  · exact Or.inr ⟨hzRight, p, hpSpend, lt_of_lt_of_le hpx hz.1, enabled⟩

theorem noPivot_preservesOrdConnected [LinearOrder α]
    {rightDomain : Set α} (hRight : rightDomain.OrdConnected) (leftDomain : Set α)
    (positiveEnabled : Bool := true) :
    (noPivot rightDomain positiveEnabled).PreservesOrdConnected leftDomain := by
  intro keep spend hNested _ hKeep _
  exact noPivot_advance_ordConnected hRight hKeep hNested

end Cell

/-- Cells are indexed from zero. Cell `i` connects cut `i` to cut `i + 1`. -/
structure Sweep (α : Type*) where
  initial : α
  initialDomain : Set α
  cell : ℕ → Cell α

namespace Sweep

variable {α : Type*}

/-- The admissible domain at a cut of the sweep. -/
def domainAt (sweep : Sweep α) : ℕ → Set α
  | 0 => sweep.initialDomain
  | i + 1 => (sweep.cell i).rightDomain

section Paths

variable [LT α]

/-- A compatible finite prefix indexed by its number of cells and its exact
number of positive increments. The endpoint is the carrier prefix at its last cut. -/
inductive Prefix (sweep : Sweep α) : ℕ → ℕ → α → Prop
  | start (valid : sweep.initial ∈ sweep.initialDomain) : Prefix sweep 0 0 sweep.initial
  | zero {i used : ℕ} {x : α} (path : Prefix sweep i used x)
      (mem : x ∈ (sweep.cell i).rightDomain) (allowed : (sweep.cell i).zeroAllowed x) :
      Prefix sweep (i + 1) used x
  | positive {i used : ℕ} {x y : α} (path : Prefix sweep i used x)
      (mem : y ∈ (sweep.cell i).rightDomain) (increase : x < y)
      (allowed : (sweep.cell i).positiveAllowed x y) : Prefix sweep (i + 1) (used + 1) y

theorem Prefix.mem_domainAt {sweep : Sweep α} {i used : ℕ} {x : α}
    (path : sweep.Prefix i used x) : x ∈ sweep.domainAt i := by
  cases path with
  | start valid => exact valid
  | zero _ mem _ => exact mem
  | positive _ mem _ _ => exact mem

/-- Carrier prefixes of compatible paths with at most `budget` positive increments. -/
def reachable (sweep : Sweep α) (i budget : ℕ) : Set α :=
  {x | ∃ used, used ≤ budget ∧ sweep.Prefix i used x}

theorem reachable_subset_domainAt (sweep : Sweep α) (i budget : ℕ) :
    sweep.reachable i budget ⊆ sweep.domainAt i := by
  rintro x ⟨used, _, path⟩
  exact path.mem_domainAt

theorem reachable_mono (sweep : Sweep α) (i : ℕ) : Monotone (sweep.reachable i) := by
  rintro budget larger h x ⟨used, hUsed, path⟩
  exact ⟨used, Nat.le_trans hUsed h, path⟩

/-- Predecessors with at least one unit of occupancy still available.
Budget zero gives the empty predecessor set. -/
def positivePredecessors (sweep : Sweep α) (i : ℕ) : ℕ → Set α
  | 0 => ∅
  | budget + 1 => sweep.reachable i budget

theorem positivePredecessors_subset (sweep : Sweep α) (i budget : ℕ) :
    sweep.positivePredecessors i budget ⊆ sweep.reachable i budget := by
  cases budget with
  | zero => exact Set.empty_subset _
  | succ budget => exact sweep.reachable_mono i (Nat.le_succ budget)

theorem reachable_zero (sweep : Sweep α) (budget : ℕ) :
    sweep.reachable 0 budget = {sweep.initial} ∩ sweep.initialDomain := by
  ext x
  constructor
  · rintro ⟨used, _, path⟩
    cases path with
    | start valid => exact ⟨rfl, valid⟩
  · rintro ⟨hx, valid⟩
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨0, Nat.zero_le budget, .start valid⟩

/-- The exact reachable set is the union of the zero and positive images.
Both inclusions use the last cell of the same finite path. -/
theorem reachable_succ (sweep : Sweep α) (i budget : ℕ) :
    sweep.reachable (i + 1) budget =
      (sweep.cell i).advance (sweep.reachable i budget) (sweep.positivePredecessors i budget) := by
  ext y
  constructor
  · rintro ⟨used, hUsed, path⟩
    cases path with
    | zero path hy allowed => exact Or.inl ⟨hy, ⟨used, hUsed, path⟩, allowed⟩
    | positive path hy increase allowed =>
        refine Or.inr ⟨hy, _, ?_, increase, allowed⟩
        cases budget with
        | zero => exact False.elim (Nat.not_succ_le_zero _ hUsed)
        | succ budget => exact ⟨_, Nat.le_of_succ_le_succ hUsed, path⟩
  · rintro (⟨hy, ⟨used, hUsed, path⟩, allowed⟩ | ⟨hy, x, hx, increase, allowed⟩)
    · exact ⟨used, hUsed, .zero path hy allowed⟩
    · cases budget with
      | zero => exact False.elim hx
      | succ budget =>
          obtain ⟨used, hUsed, path⟩ := hx
          exact ⟨used + 1, Nat.succ_le_succ hUsed, .positive path hy increase allowed⟩

theorem reachable_succ_zero (sweep : Sweep α) (i : ℕ) :
    sweep.reachable (i + 1) 0 = (sweep.cell i).zeroImage (sweep.reachable i 0) := by
  rw [reachable_succ, Cell.advance, positivePredecessors, Cell.positiveImage_empty,
    Set.union_empty]

end Paths

/-- Prove connectedness simultaneously for all budgets. Each processed cell
supplies the closure condition on nested predecessor sets in its left cut domain. -/
theorem reachable_ordConnected [PartialOrder α] (sweep : Sweep α) (length : ℕ)
    (preserves : ∀ i < length, (sweep.cell i).PreservesOrdConnected (sweep.domainAt i)) :
    ∀ budget, (sweep.reachable length budget).OrdConnected := by
  induction length with
  | zero =>
      intro budget
      rw [reachable_zero]
      refine ⟨fun x hx y hy z hz => ?_⟩
      obtain rfl := Set.mem_singleton_iff.mp hx.1
      obtain rfl := Set.mem_singleton_iff.mp hy.1
      have hzEq : z = sweep.initial := le_antisymm hz.2 hz.1
      exact hzEq.symm ▸ hx
  | succ length ih =>
      intro budget
      have previous := ih (fun i hi => preserves i (Nat.lt_succ_of_lt hi))
      rw [reachable_succ]
      apply preserves length (Nat.lt_succ_self length)
      · exact sweep.positivePredecessors_subset length budget
      · exact sweep.reachable_subset_domainAt length budget
      · exact previous budget
      · cases budget with
        | zero => exact Set.ordConnected_empty
        | succ budget => exact previous budget

private def exactCountControl : Sweep ℚ where
  initial := 0
  initialDomain := {0}
  cell
    | 0 => Cell.noPivot (Set.Icc 0 1)
    | 1 =>
        { rightDomain := Set.Icc 3 5
          zeroAllowed := fun _ => False
          positiveAllowed := fun x y => y = 4 - x }
    | _ => Cell.noPivot (Set.Icc 3 5)

private theorem exactCountControl_preserves (i : ℕ) :
    (exactCountControl.cell i).PreservesOrdConnected (exactCountControl.domainAt i) := by
  match i with
  | 0 => exact Cell.noPivot_preservesOrdConnected Set.ordConnected_Icc _
  | 1 =>
      intro keep spend nested inLeft _ spendConnected
      have lift {t : ℚ} (ht : t ∈ (exactCountControl.cell 1).advance keep spend) :
          t ∈ Set.Icc (3 : ℚ) 5 ∧ ∃ p ∈ spend, t = 4 - p := by
        rcases ht with ⟨_, _, impossible⟩ | ⟨htRight, p, hp, _, he⟩
        · exact False.elim impossible
        · exact ⟨htRight, p, hp, he⟩
      refine ⟨fun x hx y hy z hz => ?_⟩
      obtain ⟨hxRight, p, hp, rfl⟩ := lift hx
      obtain ⟨hyRight, q, hq, rfl⟩ := lift hy
      have hzRight : z ∈ Set.Icc (3 : ℚ) 5 :=
        ⟨le_trans hxRight.1 hz.1, le_trans hz.2 hyRight.2⟩
      have hzSpend : 4 - z ∈ spend := spendConnected.out hq hp
        ⟨by simpa only [sub_sub_cancel] using sub_le_sub_left hz.2 4,
         by simpa only [sub_sub_cancel] using sub_le_sub_left hz.1 4⟩
      have hzLeft : 4 - z ∈ Set.Icc (0 : ℚ) 1 := inLeft (nested hzSpend)
      have increase : 4 - z < z :=
        lt_of_le_of_lt hzLeft.2 (lt_of_lt_of_le (by decide : (1 : ℚ) < 3) hzRight.1)
      exact Or.inr ⟨hzRight, 4 - z, hzSpend, increase, (sub_sub_cancel 4 z).symm⟩
  | _ + 2 => exact Cell.noPivot_preservesOrdConnected Set.ordConnected_Icc _

private theorem exactCountControl_gap (path : exactCountControl.Prefix 3 2 4) : False := by
  cases path with
  | zero before _ _ =>
      cases before with
      | zero _ _ impossible => exact impossible
      | positive before _ _ allowed =>
          have hx := congrArg (fun y : ℚ => 4 - y) allowed
          simp only [sub_self, sub_sub_cancel] at hx
          obtain rfl := hx
          cases before with
          | zero initial _ _ => cases initial
          | positive initial _ increase _ =>
              cases initial
              exact (lt_irrefl 0) increase
  | positive before _ increase _ =>
      cases before with
      | zero _ _ impossible => exact impossible
      | positive before _ _ allowed =>
          cases before with
          | zero initial _ _ =>
              cases initial
              change _ = (4 : ℚ) - 0 at allowed
              rw [sub_zero] at allowed
              rw [allowed] at increase
              exact (lt_irrefl 4) increase

/-- In a local rational carrier sweep, interval preservation can coexist with a gap
at exact occupancy two. The middle cell implements the chord relation `y = 4 - x`
from `[0, 1]` to `[3, 5]`, between two no-pivot cells. -/
theorem exactCount_disconnected_atMost_ordConnected :
    ∃ sweep : Sweep ℚ,
      (∀ i, (sweep.cell i).PreservesOrdConnected (sweep.domainAt i)) ∧
      ¬ {x | sweep.Prefix 3 2 x}.OrdConnected ∧ (sweep.reachable 3 2).OrdConnected := by
  refine ⟨exactCountControl, exactCountControl_preserves, ?_,
    exactCountControl.reachable_ordConnected 3 (fun i _ => exactCountControl_preserves i) 2⟩
  have start : exactCountControl.Prefix 0 0 0 := .start rfl
  have firstPositive : exactCountControl.Prefix 1 1 1 :=
    .positive start ⟨by decide, by decide⟩ (by decide) rfl
  have firstZero : exactCountControl.Prefix 1 0 0 :=
    .zero start ⟨by decide, by decide⟩ trivial
  have secondAtThree : exactCountControl.Prefix 2 2 3 :=
    .positive firstPositive ⟨by decide, by decide⟩ (by decide)
      (show (3 : ℚ) = 4 - 1 by decide +kernel)
  have secondAtFour : exactCountControl.Prefix 2 1 4 :=
    .positive firstZero ⟨by decide, by decide⟩ (by decide) (sub_zero (4 : ℚ)).symm
  have low : exactCountControl.Prefix 3 2 3 :=
    .zero secondAtThree ⟨by decide, by decide⟩ trivial
  have high : exactCountControl.Prefix 3 2 5 :=
    .positive secondAtFour ⟨by decide, by decide⟩ (by decide) rfl
  intro connected
  exact exactCountControl_gap (connected.out low high ⟨by decide, by decide⟩)

end Sweep

end Navier.CarrierOccupancy.Budget
