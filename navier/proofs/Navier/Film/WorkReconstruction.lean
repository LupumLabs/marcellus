import Navier.Film.Coalescence
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Basic

/-! Exact reconstruction of occupied pair checks from committed deletion parents. -/

open Aeneas Aeneas.Std Result NavierFilmSource
open Navier.SourceProofs.Film.Coalescence

namespace Navier.SourceProofs.Film.WorkReconstruction

/-- Indices of occupied slots, in the original array order. -/
def live {N : Usize} (drops : Drops N) : Finset Nat :=
  (Finset.range N.val).filter fun i => (slot drops i).isSome

/-- One-based rank of an occupied index. -/
def rank (s : Finset Nat) (i : Nat) : Nat := (s.filter (· ≤ i)).card

/-- Occupied, ordered pairs strictly before the next native cursor. -/
def preceding (s : Finset Nat) (left right : Nat) : Finset (Nat × Nat) :=
  (s ×ˢ s).filter fun p => p.1 < p.2 ∧ (p.1 < left ∨ (p.1 = left ∧ p.2 < right))

private theorem mem_preceding {s : Finset Nat} {a b i j : Nat} :
    (i, j) ∈ preceding s a b ↔
      i ∈ s ∧ j ∈ s ∧ i < j ∧ (i < a ∨ (i = a ∧ j < b)) := by
  simp only [preceding, Finset.mem_filter, Finset.mem_product]
  tauto

private theorem preceding_initial (s : Finset Nat) : preceding s 0 1 = ∅ := by
  ext ⟨i, j⟩
  simp only [mem_preceding, Finset.notMem_empty, iff_false]
  omega

private theorem preceding_skip {s : Finset Nat} {a b : Nat} (absent : a ∉ s ∨ b ∉ s) :
    preceding s a (b + 1) = preceding s a b := by
  ext ⟨i, j⟩
  simp only [mem_preceding]
  grind

private theorem preceding_next {s : Finset Nat} {a b : Nat}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) :
    (preceding s a (b + 1)).card = (preceding s a b).card + 1 := by
  have step : preceding s a (b + 1) = insert (a, b) (preceding s a b) := by
    ext ⟨i, j⟩
    simp only [mem_preceding, Finset.mem_insert, Prod.mk.injEq]
    grind
  rw [step, Finset.card_insert_of_notMem]
  simp only [mem_preceding]
  omega

private theorem preceding_row {s : Finset Nat} {a b : Nat} (bounded : ∀ j ∈ s, j < b) :
    preceding s (a + 1) (a + 2) = preceding s a b := by
  ext ⟨i, j⟩
  simp only [mem_preceding]
  grind

private theorem rank_erase {s : Finset Nat} {b i : Nat} (earlier : i < b) :
    rank (s.erase b) i = rank s i := by
  unfold rank
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_erase]
  grind

/-- Removing the current target transfers exactly one comparison per survivor
through its parent from the occupied-pair prefix to the target's contribution. -/
theorem preceding_erase_target {s : Finset Nat} {a b : Nat}
    (hb : b ∈ s) (hab : a < b) :
    (preceding s a (b + 1)).card =
      (preceding (s.erase b) a (b + 1)).card + rank s a := by
  let column := (s.filter (· ≤ a)) ×ˢ {b}
  have column_mem (i j : Nat) : (i, j) ∈ column ↔ i ∈ s ∧ i ≤ a ∧ j = b := by
    simp [column, and_assoc, eq_comm]
  have split : preceding s a (b + 1) = preceding (s.erase b) a (b + 1) ∪ column := by
    ext ⟨i, j⟩
    simp only [Finset.mem_union, mem_preceding, Finset.mem_erase, column_mem]
    grind
  have disjoint : Disjoint (preceding (s.erase b) a (b + 1)) column := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ earlier in_column
    exact (Finset.mem_erase.mp (mem_preceding.mp earlier).2.1).1 ((column_mem i j).mp in_column).2.2
  rw [split, Finset.card_union_of_disjoint disjoint]
  simp [column, rank]

/-- Each two-element subset of live slots appears once in increasing order. -/
def increasingPairs {ι : Type*} [LinearOrder ι] (s : Finset ι) : Finset (ι × ι) :=
  (s ×ˢ s).filter fun p => p.1 < p.2

theorem mem_increasingPairs {ι : Type*} [LinearOrder ι] {s : Finset ι} {i j : ι} :
    (i, j) ∈ increasingPairs s ↔ i ∈ s ∧ j ∈ s ∧ i < j := by
  simp [increasingPairs, and_assoc]

theorem increasingPairs_card {ι : Type*} [LinearOrder ι] (s : Finset ι) :
    (increasingPairs s).card = s.card.choose 2 := by
  induction s using Finset.induction_on_max with
  | empty => simp [increasingPairs]
  | insert a s upper ih =>
    have fresh : a ∉ s := fun h => lt_irrefl a (upper a h)
    have partition : increasingPairs (insert a s) = increasingPairs s ∪ s ×ˢ {a} := by
      ext ⟨i, j⟩
      simp only [mem_increasingPairs, Finset.mem_union, Finset.mem_insert,
        Finset.mem_product, Finset.mem_singleton]
      grind
    have disjoint : Disjoint (increasingPairs s) (s ×ˢ {a}) := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ hij hj
      obtain rfl : j = a := Finset.mem_singleton.mp (Finset.mem_product.mp hj).2
      exact fresh (mem_increasingPairs.mp hij).2.1
    rw [partition, Finset.card_union_of_disjoint disjoint, ih, Finset.card_insert_of_notMem fresh,
      Nat.choose_succ_succ]
    simp [Nat.add_comm]

private theorem preceding_finished {s : Finset Nat} {a b : Nat} (finished : ∀ i ∈ s, i < a) :
    (preceding s a b).card = s.card.choose 2 := by
  have allPairs : preceding s a b = increasingPairs s := by
    ext ⟨i, j⟩
    simp only [mem_preceding, mem_increasingPairs]
    grind
  rw [allPairs, increasingPairs_card]

/-- The inclusive one-based lexicographic ordinal among currently occupied
pairs. The binomial difference counts all rows preceding the trigger row. -/
def ordinal (s : Finset Nat) (a b : Nat) : Nat :=
  s.card.choose 2 - (s.card + 1 - rank s a).choose 2 + (rank s b - rank s a)

theorem preceding_through_trigger {s : Finset Nat} {a b : Nat}
    (ha : a ∈ s) (hab : a < b) :
    (preceding s a (b + 1)).card = ordinal s a b := by
  let tail := s.filter (a ≤ ·)
  let below := s.filter (· < a)
  let through := s.filter (· ≤ a)
  let across := s.filter (fun j => a < j ∧ j ≤ b)
  have complete : increasingPairs s = preceding s a (a + 1) ∪ increasingPairs tail := by
    ext ⟨i, j⟩
    simp only [mem_increasingPairs, Finset.mem_union, mem_preceding, tail, Finset.mem_filter]
    grind
  have split : preceding s a (b + 1) = preceding s a (a + 1) ∪ {a} ×ˢ across := by
    ext ⟨i, j⟩
    simp only [Finset.mem_union, mem_preceding, Finset.mem_product, Finset.mem_singleton,
      across, Finset.mem_filter]
    grind
  have dj₁ : Disjoint (preceding s a (a + 1)) (increasingPairs tail) := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h g
    have hi := (Finset.mem_filter.mp (mem_increasingPairs.mp g).1).2
    have order := (mem_preceding.mp h).2.2
    omega
  have dj₂ : Disjoint (preceding s a (a + 1)) ({a} ×ˢ across) := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h g
    have hi : i = a := Finset.mem_singleton.mp (Finset.mem_product.mp g).1
    have order := (mem_preceding.mp h).2.2
    omega
  have completeCard := congrArg Finset.card complete
  rw [increasingPairs_card, Finset.card_union_of_disjoint dj₁, increasingPairs_card] at completeCard
  have tailSplit : s = below ∪ tail := by
    ext j
    simp [below, tail]
    grind
  have tailDj : Disjoint below tail := by
    rw [Finset.disjoint_left]
    intro j hj ht
    exact (Finset.mem_filter.mp hj).2.not_ge (Finset.mem_filter.mp ht).2
  have throughSplit : through = insert a below := by
    ext j
    simp [through, below]
    grind
  have fresh : a ∉ below := by simp [below]
  have hRank : rank s a = below.card + 1 := by
    change through.card = _
    rw [throughSplit, Finset.card_insert_of_notMem fresh]
  have tailCard := congrArg Finset.card tailSplit
  rw [Finset.card_union_of_disjoint tailDj] at tailCard
  have len : s.card + 1 - rank s a = tail.card := by omega
  have throughB : s.filter (· ≤ b) = through ∪ across := by
    ext j
    simp [through, across]
    grind
  have djBound : Disjoint through across := by
    rw [Finset.disjoint_left]
    intro j hj ht
    exact (Finset.mem_filter.mp ht).2.1.not_ge (Finset.mem_filter.mp hj).2
  have difference : rank s b = rank s a + across.card := by
    change (s.filter (· ≤ b)).card = through.card + across.card
    rw [throughB, Finset.card_union_of_disjoint djBound]
  rw [split, Finset.card_union_of_disjoint dj₂]
  simp only [ordinal, len, Finset.card_product, Finset.card_singleton, one_mul]
  omega

private theorem completed_rows (rows remaining : Nat) :
    (rows + remaining).choose 2 + (rows + 1).choose 2 =
      remaining.choose 2 + rows * (rows + remaining) := by
  have step (n : Nat) : (n + 1).choose 2 = n + n.choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  induction rows with
  | zero => simp
  | succ rows ih =>
    rw [Nat.succ_add, step (rows + remaining), step (rows + 1)]
    nlinarith

/-- Rank form of the inclusive ordinal, with one-based ranks for both endpoints. -/
theorem ordinal_formula {s : Finset Nat} {a : Nat} (ha : a ∈ s) (b : Nat) :
    ordinal s a b = (rank s a - 1) * s.card - rank s a * (rank s a - 1) / 2 +
      (rank s b - rank s a) := by
  have positive : 0 < rank s a := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, le_rfl⟩⟩
  have bounded : rank s a ≤ s.card := Finset.card_le_card (Finset.filter_subset _ _)
  have rows := completed_rows (rank s a - 1) (s.card + 1 - rank s a)
  have joined : rank s a - 1 + (s.card + 1 - rank s a) = s.card := by omega
  have last : rank s a - 1 + 1 = rank s a := by omega
  rw [joined, last] at rows
  have smaller : (s.card + 1 - rank s a).choose 2 ≤ s.card.choose 2 :=
    Nat.choose_le_choose 2 (by omega)
  unfold ordinal
  rw [← Nat.choose_two_right]
  omega

/-- Chronological native prefix with its committed deletion pairs, newest first.
Misses, absent slots, and row transitions leave the records untouched. -/
inductive Recorded {N : Usize} {input : Drops N} {radius : U16} {allowance arrivals moves : U32} :
    {drops : Drops N} → {work : film.Work} → {left right : Usize} →
    Prefix input radius allowance arrivals moves drops work left right → List (Nat × Nat) → Prop where
  | initial : Recorded Prefix.initial []
  | skip {drops work left right records} {next : Usize}
      {history : Prefix input radius allowance arrivals moves drops work left right}
      (prior : Recorded history records) (hl : left.val < N.val) (hr : right.val < N.val)
      (absent : slot drops left.val = none ∨ slot drops right.val = none)
      (advance : next.val = right.val + 1) :
      Recorded (.skip history hl hr absent advance) records
  | pair {drops work left right first second records} {next : Usize}
      {history : Prefix input radius allowance arrivals moves drops work left right}
      (prior : Recorded history records) (value : Pair.Value)
      (hl : left.val < N.val) (hr : right.val < N.val)
      (hlive : slot drops left.val = some first) (hrlive : slot drops right.val = some second)
      (success : Pair.Successful first second radius allowance work value)
      (advance : next.val = right.val + 1) :
      Recorded (.pair value history hl hr hlive hrlive success advance)
        (if value.2.1.isNone then (left.val, right.val) :: records else records)
  | row {drops work left right records} {nextLeft nextRight : Usize}
      {history : Prefix input radius allowance arrivals moves drops work left right}
      (prior : Recorded history records) (hl : left.val < N.val) (hr : N.val ≤ right.val)
      (advanceLeft : nextLeft.val = left.val + 1) (advanceRight : nextRight.val = nextLeft.val + 1) :
      Recorded (.row history hl hr advanceLeft advanceRight) records

theorem prefix_has_records {N : Usize} {input drops : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {work : film.Work} {left right : Usize}
    (history : Prefix input radius allowance arrivals moves drops work left right) :
    ∃ records, Recorded history records := by
  induction history with
  | initial => exact ⟨[], .initial⟩
  | skip _ hl hr absent advance ih =>
    obtain ⟨records, prior⟩ := ih
    exact ⟨records, .skip prior hl hr absent advance⟩
  | pair value _ hl hr hlive hrlive success advance ih =>
    obtain ⟨_, prior⟩ := ih
    exact ⟨_, .pair prior value hl hr hlive hrlive success advance⟩
  | row _ hl hr advanceLeft advanceRight ih =>
    obtain ⟨records, prior⟩ := ih
    exact ⟨records, .row prior hl hr advanceLeft advanceRight⟩

/-- Each deletion contributes its parent's one-based rank in the surviving slots. -/
def parentChecks (s : Finset Nat) (records : List (Nat × Nat)) : Nat :=
  (records.map fun p => rank s p.1).sum

private theorem parentChecks_erase {s : Finset Nat} {b : Nat} (records : List (Nat × Nat))
    (earlier : ∀ p ∈ records, p.1 < b) :
    parentChecks (s.erase b) records = parentChecks s records := by
  unfold parentChecks
  congr 1
  exact List.map_congr_left fun p hp => rank_erase (earlier p hp)

private theorem live_bound {N : Usize} {drops : Drops N} {i : Nat} (hi : i ∈ live drops) :
    i < N.val := Finset.mem_range.mp (Finset.mem_filter.mp hi).1

private theorem live_of_slot {N : Usize} {drops : Drops N} {i : Nat} {d : film.Drop}
    (hi : i < N.val) (at_i : slot drops i = some d) : i ∈ live drops := by
  simp [live, hi, at_i]

private theorem absent_of_slot {N : Usize} {drops : Drops N} {i : Nat}
    (at_i : slot drops i = none) : i ∉ live drops := by simp [live, at_i]

private theorem live_set {N : Usize} {drops : Drops N} {i : Usize} (hi : i.val < N.val)
    (value : Option film.Drop) (j : Nat) :
    j ∈ live (drops.set i value) ↔ if j = i.val then value.isSome = true else j ∈ live drops := by
  by_cases h : j = i.val
  · subst j
    simp [live, slot_set drops i value hi i.val, hi]
  · simp [live, slot_set drops i value hi j, h]

private theorem live_pair {N : Usize} {drops : Drops N} {i j : Usize} {a b : film.Drop}
    (hi : i.val < N.val) (hj : j.val < N.val) (ordered : i.val < j.val)
    (ha : slot drops i.val = some a) (hb : slot drops j.val = some b)
    (keeper : film.Drop) (target : Option film.Drop) :
    live ((drops.set i (some keeper)).set j target) =
      if target.isNone then (live drops).erase j.val else live drops := by
  have ilive := live_of_slot hi ha
  have jlive := live_of_slot hj hb
  ext x
  rw [live_set hj]
  cases target <;> by_cases hx : x = j.val <;> by_cases hx' : x = i.val <;>
    simp [live_set hi, hx, hx', Finset.mem_erase] <;> grind

/-- The records cover each lost, initially occupied slot once. Every parent
has reached its row and survives in the current array. -/
structure Accounts (initial current : Finset Nat) (work : film.Work) (left right : Nat)
    (records : List (Nat × Nat)) : Prop where
  parents : ∀ p ∈ records, p.1 ∈ current ∧ p.1 ≤ left ∧ p.1 < p.2
  distinctTargets : (records.map Prod.snd).Nodup
  target_iff : ∀ d, d ∈ records.map Prod.snd ↔ d ∈ initial ∧ d ∉ current
  merges : work.merges.val = records.length
  checks : work.pair_checks.val = (preceding current left right).card + parentChecks current records

private theorem account_miss {initial current : Finset Nat} {work after : film.Work} {a b : Nat}
    {records : List (Nat × Nat)} (old : Accounts initial current work a b records)
    (ha : a ∈ current) (hb : b ∈ current) (hab : a < b) (charged : Pair.WorkStep work after 0) :
    Accounts initial current after a (b + 1) records := by
  refine ⟨old.parents, old.distinctTargets, old.target_iff, ?_, ?_⟩
  · simpa only [charged.merges, Nat.add_zero] using old.merges
  · rw [charged.pairs, old.checks, preceding_next ha hb hab]
    omega

private theorem account_merge {initial current : Finset Nat} {work after : film.Work} {a b : Nat}
    {records : List (Nat × Nat)} (old : Accounts initial current work a b records)
    (ha : a ∈ current) (hb : b ∈ current) (original : b ∈ initial) (hab : a < b)
    (charged : Pair.WorkStep work after 1) :
    Accounts initial (current.erase b) after a (b + 1) ((a,b) :: records) := by
  have earlier (p : Nat × Nat) (hp : p ∈ records) : p.1 < b :=
    lt_of_le_of_lt (old.parents p hp).2.1 hab
  have fresh : b ∉ records.map Prod.snd := fun h => ((old.target_iff b).mp h).2 hb
  constructor
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨Finset.mem_erase.mpr ⟨hab.ne, ha⟩, le_rfl, hab⟩
    · exact ⟨Finset.mem_erase.mpr ⟨(earlier p hp).ne, (old.parents p hp).1⟩,
        (old.parents p hp).2⟩
  · exact List.nodup_cons.mpr ⟨fresh, old.distinctTargets⟩
  · intro d
    simp only [List.map_cons, List.mem_cons, old.target_iff, Finset.mem_erase]
    grind
  · simp only [charged.merges, old.merges, List.length_cons]
  · have retained := preceding_erase_target hb hab
    have advanced := preceding_next ha hb hab
    have contribution : parentChecks (current.erase b) ((a,b) :: records) =
        rank current a + parentChecks current records := by
      change rank (current.erase b) a + parentChecks (current.erase b) records = _
      rw [rank_erase hab, parentChecks_erase records earlier]
    rw [contribution, charged.pairs, old.checks]
    omega

/-- At every native cursor, charge each occupied comparison once, either to a
currently occupied pair in the visited prefix or to a committed deletion. -/
theorem recorded_accounts {N : Usize} {input drops : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {work : film.Work} {left right : Usize}
    {history : Prefix input radius allowance arrivals moves drops work left right}
    {records : List (Nat × Nat)} (trace : Recorded history records) :
    Accounts (live input) (live drops) work left.val right.val records := by
  induction trace with
  | initial =>
    constructor <;> simp [initialWork, preceding_initial, parentChecks]
  | @skip drops work left right records next _ _ _ _ absent advance ih =>
    have missing : left.val ∉ live drops ∨ right.val ∉ live drops :=
      absent.imp absent_of_slot absent_of_slot
    refine ⟨ih.parents, ih.distinctTargets, ih.target_iff, ih.merges, ?_⟩
    simpa only [advance, preceding_skip missing] using ih.checks
  | @row drops work left right records nextLeft nextRight _ _ _ hr advanceLeft advanceRight ih =>
    have bounded (j : Nat) (hj : j ∈ live drops) : j < right.val := lt_of_lt_of_le (live_bound hj) hr
    refine ⟨?_, ih.distinctTargets, ih.target_iff, ih.merges, ?_⟩
    · intro p hp
      obtain ⟨present, reached, ordered⟩ := ih.parents p hp
      exact ⟨present, by omega, ordered⟩
    · simpa only [advanceRight, advanceLeft, Nat.add_assoc, preceding_row bounded] using ih.checks
  | @pair drops work left right first second records next history _ value hl hr hlive hrlive success advance ih =>
    have ordered : left.val < right.val := (prefix_bounds history).ordered
    have occupancy := live_pair hl hr ordered hlive hrlive value.1 value.2.1
    have ha := live_of_slot hl hlive
    have hb := live_of_slot hr hrlive
    rw [advance, occupancy]
    rcases success with miss | merge
    · simpa only [miss.2.2.1, Option.isNone_some, Bool.false_eq_true, if_false] using
        account_miss ih ha hb ordered miss.2.2.2
    · obtain ⟨original, at_input, _, _⟩ := prefix_refines history right.val second hrlive
      simpa only [merge.2.2.1, Option.isNone_none, if_true] using
        account_merge ih ha hb (live_of_slot hr at_input) ordered merge.2.2.2.2.2.2.2

/-- The input and committed target indices determine the surviving slots even
when some entries were already empty in the original array. -/
theorem live_from_records {N : Usize} {input drops : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {work : film.Work} {left right : Usize}
    {history : Prefix input radius allowance arrivals moves drops work left right}
    {records : List (Nat × Nat)} (trace : Recorded history records) :
    live drops = live input \ (records.map Prod.snd).toFinset := by
  have accounts := recorded_accounts trace
  ext i
  simp only [Finset.mem_sdiff, List.mem_toFinset]
  constructor
  · intro present
    refine ⟨?_, fun deleted => ((accounts.target_iff i).mp deleted).2 present⟩
    cases h : slot drops i with
    | none => exact False.elim (absent_of_slot h present)
    | some d =>
      obtain ⟨_, original, _, _⟩ := prefix_refines history i d h
      exact live_of_slot (live_bound present) original
  · rintro ⟨original, kept⟩
    by_contra gone
    exact kept ((accounts.target_iff i).mpr ⟨original, gone⟩)

/-- The input rank loses precisely the committed targets at or below the query
index. All ranks and parent costs can therefore be read from the input and records. -/
theorem rank_from_records {N : Usize} {input drops : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {work : film.Work} {left right : Usize}
    {history : Prefix input radius allowance arrivals moves drops work left right}
    {records : List (Nat × Nat)} (trace : Recorded history records) (i : Nat) :
    rank (live drops) i + rank (records.map Prod.snd).toFinset i = rank (live input) i := by
  let removed := (records.map Prod.snd).toFinset
  have contained : removed ⊆ live input := fun j hj =>
    (((recorded_accounts trace).target_iff j).mp (List.mem_toFinset.mp hj)).1
  have split : ((live input \ removed).filter (· ≤ i)) =
      (live input).filter (· ≤ i) \ removed.filter (· ≤ i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [live_from_records trace]
  unfold rank
  rw [split]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ contained)

/-- At completion, all pairs of survivors have been visited. -/
theorem finished_checks {N : Usize} {input drops : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {work : film.Work} {left right : Usize}
    {history : Prefix input radius allowance arrivals moves drops work left right}
    {records : List (Nat × Nat)} (trace : Recorded history records) (finished : N.val ≤ left.val) :
    work.pair_checks.val = (live drops).card.choose 2 + parentChecks (live drops) records := by
  rw [(recorded_accounts trace).checks, preceding_finished (fun _ hj => lt_of_lt_of_le (live_bound hj) finished)]

/-- The allowance refusal charges only its comparison. Volume overflow charges
the attempted merge too. Both stop before another target is deleted. -/
def RefusalDebit (allowance : U32) (failure : film.Refusal) (records : List (Nat × Nat)) : Prop :=
  (failure.reason = .Merges ∧ records.length = allowance.val ∧
    failure.work.merges.val = records.length) ∨
  (failure.reason = .VolumeOverflow ∧ records.length < allowance.val ∧
    failure.work.merges.val = records.length + 1)

theorem refusal_checks {N : Usize} {input drops : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {work : film.Work} {left right : Usize}
    {history : Prefix input radius allowance arrivals moves drops work left right}
    {records : List (Nat × Nat)} (trace : Recorded history records)
    {a b : film.Drop} {failure : film.Refusal}
    (hl : left.val < N.val) (hr : right.val < N.val)
    (hlive : slot drops left.val = some a) (hrlive : slot drops right.val = some b)
    (refused : Pair.Refused a b radius allowance work failure) :
    failure.work.pair_checks.val =
      ordinal (live drops) left.val right.val + parentChecks (live drops) records ∧
      RefusalDebit allowance failure records := by
  have accounts := recorded_accounts trace
  have ha := live_of_slot hl hlive
  have hb := live_of_slot hr hrlive
  have hab : left.val < right.val := (prefix_bounds history).ordered
  have next := preceding_next ha hb hab
  rw [preceding_through_trigger ha hab] at next
  have checked : failure.work.pair_checks.val = work.pair_checks.val + 1 :=
    refused.elim (fun h => h.2.2.2.pairs) (fun h => h.2.2.2.2.pairs)
  refine ⟨by rw [checked, accounts.checks, next]; omega, ?_⟩
  rcases refused with budget | overflow
  · obtain ⟨_, exhausted, reason, charge⟩ := budget
    exact Or.inl ⟨reason, accounts.merges.symm.trans (congrArg UScalar.val exhausted),
      by simpa only [charge.merges, Nat.add_zero] using accounts.merges⟩
  · obtain ⟨_, available, _, reason, charge⟩ := overflow
    exact Or.inr ⟨reason, accounts.merges ▸ available, by rw [charge.merges, accounts.merges]⟩

/-- Exact checks on an ordinary success of the captured array evaluator.
The witnesses are deletion records of the same bounded native execution. -/
theorem evaluate_success {N : Usize} {input : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {value : Value N} (bounded : N.val ≤ 64)
    (actual : film.coalescence.evaluate input radius allowance arrivals moves = ok (.Ok value)) :
    ∃ left right, ∃ history : Prefix input radius allowance arrivals moves value.1 value.2 left right,
    ∃ records,
      Recorded history records ∧ N.val ≤ left.val ∧
      value.2.pair_checks.val = (live value.1).card.choose 2 + parentChecks (live value.1) records := by
  obtain ⟨left, right, history, finished⟩ : Successful input radius allowance arrivals moves value :=
    evaluate_returns input radius allowance arrivals moves bounded (.Ok value) actual
  obtain ⟨records, trace⟩ := prefix_has_records history
  exact ⟨left, right, history, records, trace, finished, finished_checks trace finished⟩

/-- Exact checks on either ordinary native refusal. The witness keeps the array
and committed records immediately before the first refusing helper call. -/
theorem evaluate_refusal {N : Usize} {input : Drops N} {radius : U16}
    {allowance arrivals moves : U32} {failure : film.Refusal} (bounded : N.val ≤ 64)
    (actual : film.coalescence.evaluate input radius allowance arrivals moves = ok (.Err failure)) :
    ∃ drops work left right, ∃ history : Prefix input radius allowance arrivals moves drops work left right,
    ∃ records first second, Recorded history records ∧ left.val < N.val ∧ right.val < N.val ∧
      slot drops left.val = some first ∧ slot drops right.val = some second ∧
      film.pair.inspect first second radius allowance work = ok (.Err failure) ∧
      failure.work.pair_checks.val =
        ordinal (live drops) left.val right.val + parentChecks (live drops) records ∧
      RefusalDebit allowance failure records := by
  obtain ⟨drops, work, left, right, first, second, history, hl, hr, ha, hb, refused⟩ :
      Refused input radius allowance arrivals moves failure :=
    evaluate_returns input radius allowance arrivals moves bounded (.Err failure) actual
  obtain ⟨records, trace⟩ := prefix_has_records history
  have called := (Pair.inspect_return_iff first second radius allowance work
    (prefix_admitted bounded history hr) (.Err failure)).mpr refused
  exact ⟨drops, work, left, right, history, records, first, second, trace, hl, hr, ha, hb, called,
    refusal_checks trace hl hr ha hb refused⟩

namespace SparseControl

private def unitDrop (x : U16) : film.Drop := ⟨x, 0#u16, 1#u32, 0#u64⟩
private def keeper : film.Drop := {unitDrop 0#u16 with volume_nl := 2#u32}
private def work (checks : U32) : film.Work := ⟨3#u32, 1#u32, 0#u32, checks⟩

/-- The leading hole precedes two coincident drops and a unit-distance neighbor. -/
def input : Drops 4#usize :=
  ⟨[none, some (unitDrop 0#u16), some (unitDrop 0#u16), some (unitDrop 1#u16)], by simp⟩

def retained : Drops 4#usize := (input.set 1#usize (some keeper)).set 2#usize none

private theorem after_first_merge (r : U16) :
    ∃ h : Prefix input r 1#u32 3#u32 0#u32 retained (work 1#u32) 1#usize 3#usize,
      Recorded h [(1, 2)] := by
  have start : Recorded (Prefix.initial (input := input) (radius := r) (allowance := 1#u32)
      (arrivals := 3#u32) (moves := 0#u32)) [] := .initial
  have skip₁ := start.skip (next := 2#usize) (by decide) (by decide) (Or.inl rfl) (by decide)
  have skip₂ := skip₁.skip (next := 3#usize) (by decide) (by decide) (Or.inl rfl) (by decide)
  have skip₃ := skip₂.skip (next := 4#usize) (by decide) (by decide) (Or.inl rfl) (by decide)
  have row := skip₃.row (nextLeft := 1#usize) (nextRight := 2#usize) (by decide) (by decide)
    (by decide) (by decide)
  let value : Pair.Value := (keeper, none, work 1#u32)
  have success : Pair.Successful (unitDrop 0#u16) (unitDrop 0#u16) r 1#u32
      (initialWork 3#u32 0#u32) value :=
    Or.inr ⟨by simp [Contact.touches, Contact.squaredDistance], by decide, rfl, rfl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl⟩⟩
  exact ⟨_, row.pair (next := 3#usize) value (by decide) (by decide) rfl rfl success (by decide)⟩

/-- At radius zero the two surviving slots incur one comparison with each other
and the deleted target incurs one comparison with its parent. -/
theorem success :
    film.coalescence.evaluate input 0#u16 1#u32 3#u32 0#u32 =
      ok (.Ok (retained, ⟨3#u32, 1#u32, 0#u32, 2#u32⟩)) ∧
      (live retained).card.choose 2 = 1 ∧ parentChecks (live retained) [(1, 2)] = 1 := by
  obtain ⟨history, _⟩ := after_first_merge 0#u16
  let value : Pair.Value := (keeper, some (unitDrop 1#u16), work 2#u32)
  have miss : Pair.Successful keeper (unitDrop 1#u16) 0#u16 1#u32 (work 1#u32) value :=
    Or.inl ⟨by decide +kernel, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
  have checked := Prefix.pair (next := 4#usize) value history (by decide) (by decide) rfl rfl miss (by decide)
  have next := checked.row (next_left := 2#usize) (next_right := 3#usize)
    (by decide) (by decide) (by decide) (by decide)
  have skip := next.skip (next := 4#usize) (by decide) (by decide) (Or.inl rfl) (by decide)
  have last := skip.row (next_left := 3#usize) (next_right := 4#usize)
    (by decide) (by decide) (by decide) (by decide)
  have finished := last.row (next_left := 4#usize) (next_right := 5#usize)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨(evaluate_return_iff _ _ _ _ _ (by decide) _).mpr ?_, by decide +kernel⟩
  exact ⟨4#usize, 5#usize, finished, by decide⟩

/-- At radius one the same prefix reaches a budget refusal. Omitting its
trigger gives one check, while the captured evaluator charges two. -/
theorem refusal_includes_trigger :
    film.coalescence.evaluate input 1#u16 1#u32 3#u32 0#u32 =
      ok (.Err ⟨.Merges, ⟨3#u32, 1#u32, 0#u32, 2#u32⟩⟩) ∧
      ordinal (live retained) 1 3 = 1 ∧ rank (live retained) 1 = 1 ∧
      (preceding (live retained) 1 3).card + parentChecks (live retained) [(1, 2)] = 1 := by
  obtain ⟨history, _⟩ := after_first_merge 1#u16
  refine ⟨(evaluate_return_iff _ _ _ _ _ (by decide) _).mpr ?_, by decide +kernel⟩
  refine ⟨retained, work 1#u32, 1#usize, 3#usize, keeper, unitDrop 1#u16,
    history, by decide, by decide, rfl, rfl, ?_⟩
  exact Or.inl ⟨by decide +kernel, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩

end SparseControl

end Navier.SourceProofs.Film.WorkReconstruction

/-- info: 'Navier.SourceProofs.Film.WorkReconstruction.preceding_erase_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.WorkReconstruction.preceding_erase_target

/-- info: 'Navier.SourceProofs.Film.WorkReconstruction.ordinal_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.WorkReconstruction.ordinal_formula

/-- info: 'Navier.SourceProofs.Film.WorkReconstruction.recorded_accounts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.WorkReconstruction.recorded_accounts

/-- info: 'Navier.SourceProofs.Film.WorkReconstruction.rank_from_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.WorkReconstruction.rank_from_records

/-- info: 'Navier.SourceProofs.Film.WorkReconstruction.evaluate_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.WorkReconstruction.evaluate_success

/-- info: 'Navier.SourceProofs.Film.WorkReconstruction.evaluate_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.WorkReconstruction.evaluate_refusal

/-- info: 'Navier.SourceProofs.Film.WorkReconstruction.SparseControl.success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.WorkReconstruction.SparseControl.success

/-- info: 'Navier.SourceProofs.Film.WorkReconstruction.SparseControl.refusal_includes_trigger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.WorkReconstruction.SparseControl.refusal_includes_trigger
