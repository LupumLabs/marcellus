import Max.Arithmetic.DirectedRedistribution
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.List.Infix

/-! Exact minimum-prefix checks for compact firing expressions. -/

namespace Max.DirectedRedistribution

set_option autoImplicit false

/-- A firing word whose repeat counts can be much larger than the expression. -/
inductive Schedule (V : Type*) where
  | empty
  | fire (v : V)
  | append (first rest : Schedule V)
  | repeat (count : ℕ) (word : Schedule V)

/-- The displacement and least prefix displacement at one coordinate. -/
structure PrefixSummary where
  displacement : ℤ
  minimum : ℤ
  deriving DecidableEq, Repr

namespace PrefixSummary

def empty : PrefixSummary := ⟨0, 0⟩

def fire (d : ℤ) : PrefixSummary := ⟨d, min 0 d⟩

def append (a b : PrefixSummary) : PrefixSummary :=
  ⟨a.displacement + b.displacement, min a.minimum (a.displacement + b.minimum)⟩

/-- The minimum over copies of a nonempty repetition occurs in its first or last copy,
depending on the sign of the body's displacement. -/
def repeated (s : PrefixSummary) : ℕ → PrefixSummary
  | 0 => empty
  | n + 1 => ⟨((n + 1 : ℕ) : ℤ) * s.displacement,
      s.minimum + min 0 ((n : ℤ) * s.displacement)⟩

private theorem repeat_succ (s : PrefixSummary) (n : ℕ) (hmin : s.minimum ≤ s.displacement) :
    s.repeated (n + 1) = s.append (s.repeated n) := by
  cases s with
  | mk d m =>
    change m ≤ d at hmin
    cases n with
    | zero => simp [repeated, append, empty, min_eq_left hmin]
    | succ n =>
      change (⟨((n + 1 + 1 : ℕ) : ℤ) * d, m + min 0 (((n + 1 : ℕ) : ℤ) * d)⟩ :
          PrefixSummary) =
        ⟨d + ((n + 1 : ℕ) : ℤ) * d, min m (d + (m + min 0 ((n : ℤ) * d)))⟩
      congr 1
      · rw [Int.natCast_succ, add_mul, one_mul, add_comm]
      · by_cases hd : 0 ≤ d
        · have hfirst : 0 ≤ (n : ℤ) * d := mul_nonneg (Int.natCast_nonneg _) hd
          have hlast : 0 ≤ ((n + 1 : ℕ) : ℤ) * d :=
            mul_nonneg (Int.natCast_nonneg _) hd
          simp only [min_eq_left hlast, min_eq_left hfirst, add_zero,
            min_eq_left (by omega : m ≤ d + m)]
        · have hd' : d ≤ 0 := le_of_not_ge hd
          have hfirst : (n : ℤ) * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hd'
          have hlast : ((n + 1 : ℕ) : ℤ) * d ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hd'
          rw [min_eq_right hlast, min_eq_right hfirst,
            min_eq_right (by omega : d + (m + (n : ℤ) * d) ≤ m)]
          rw [Int.natCast_succ, add_mul, one_mul]
          omega

end PrefixSummary

namespace Schedule

variable {V : Type*}

/-- Evaluate both scalar coordinates of the summary together in one traversal. -/
def summarizeAt (d : V → ℤ) : Schedule V → PrefixSummary
  | .empty => .empty
  | .fire v => .fire (d v)
  | .append a b => (summarizeAt d a).append (summarizeAt d b)
  | .repeat n a => (summarizeAt d a).repeated n

def expandedLength : Schedule V → ℕ
  | .empty => 0
  | .fire _ => 1
  | .append a b => a.expandedLength + b.expandedLength
  | .repeat n a => n * a.expandedLength

private def copies (word : List V) : ℕ → List V
  | 0 => []
  | n + 1 => word ++ copies word n

/-- The expanded word is the mathematical specification used by the soundness theorem. -/
def expand : Schedule V → List V
  | .empty => []
  | .fire v => [v]
  | .append a b => a.expand ++ b.expand
  | .repeat n a => copies a.expand n

private theorem length_copies (word : List V) (n : ℕ) :
    (copies word n).length = n * word.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies, ih, Nat.succ_mul, add_comm]

@[simp] theorem length_expand (w : Schedule V) : w.expand.length = w.expandedLength := by
  induction w <;> simp [expand, expandedLength, length_copies, *]

def wordDisplacement (d : V → ℤ) : List V → ℤ
  | [] => 0
  | v :: word => d v + wordDisplacement d word

@[simp] theorem wordDisplacement_append (d : V → ℤ) (a b : List V) :
    wordDisplacement d (a ++ b) = wordDisplacement d a + wordDisplacement d b := by
  induction a with
  | nil => simp [wordDisplacement]
  | cons v a ih => simp [wordDisplacement, ih, add_assoc]

/-- The lower bound is attained by some prefix, independently at each coordinate. -/
def ExactAt (d : V → ℤ) (word : List V) (s : PrefixSummary) : Prop :=
  s.displacement = wordDisplacement d word ∧
    (∀ p, p <+: word → s.minimum ≤ wordDisplacement d p) ∧
    (∃ p, p <+: word ∧ wordDisplacement d p = s.minimum)

private theorem exact_empty (d : V → ℤ) : ExactAt d [] .empty := by
  refine ⟨rfl, ?_, ⟨[], List.prefix_refl _, rfl⟩⟩
  intro p hp
  rcases List.prefix_nil.mp hp with rfl
  exact le_rfl

private theorem exact_fire (d : V → ℤ) (v : V) : ExactAt d [v] (.fire (d v)) := by
  refine ⟨by simp [PrefixSummary.fire, wordDisplacement], ?_, ?_⟩
  · intro p hp
    rcases List.prefix_cons_iff.mp hp with rfl | ⟨q, rfl, hq⟩
    · exact min_le_left _ _
    · rcases List.prefix_nil.mp hq with rfl
      simp [PrefixSummary.fire, wordDisplacement]
  · by_cases h : 0 ≤ d v
    · exact ⟨[], List.nil_prefix, by simp [wordDisplacement, PrefixSummary.fire, min_eq_left h]⟩
    · exact ⟨[v], List.prefix_refl _, by
        simp [wordDisplacement, PrefixSummary.fire, min_eq_right (le_of_not_ge h)]⟩

private theorem exact_append (d : V → ℤ) {a b : List V} {sa sb : PrefixSummary}
    (ha : ExactAt d a sa) (hb : ExactAt d b sb) : ExactAt d (a ++ b) (sa.append sb) := by
  refine ⟨by simp [PrefixSummary.append, ha.1, hb.1], ?_, ?_⟩
  · intro p hp
    rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append a b) with hleft | ⟨q, rfl⟩
    · exact (min_le_left _ _).trans (ha.2.1 p hleft)
    · have hright := (List.prefix_append_right_inj a).mp hp
      rw [wordDisplacement_append, ← ha.1]
      exact (min_le_right _ _).trans (add_le_add_right (hb.2.1 q hright) sa.displacement)
  · by_cases h : sa.minimum ≤ sa.displacement + sb.minimum
    · obtain ⟨p, hp, he⟩ := ha.2.2
      exact ⟨p, List.prefix_append_of_prefix hp, by simp [PrefixSummary.append, min_eq_left h, he]⟩
    · obtain ⟨q, hq, he⟩ := hb.2.2
      refine ⟨a ++ q, (List.prefix_append_right_inj a).mpr hq, ?_⟩
      rw [wordDisplacement_append, ← ha.1, he]
      exact (min_eq_right (le_of_not_ge h)).symm

private theorem exact_repeat (d : V → ℤ) {word : List V} {s : PrefixSummary}
    (hs : ExactAt d word s) (n : ℕ) : ExactAt d (copies word n) (s.repeated n) := by
  have hmin : s.minimum ≤ s.displacement := hs.1 ▸ hs.2.1 word (List.prefix_refl _)
  induction n with
  | zero => exact exact_empty d
  | succ n ih =>
    rw [PrefixSummary.repeat_succ s n hmin]
    exact exact_append d hs ih

theorem summarizeAt_exact (d : V → ℤ) (w : Schedule V) :
    ExactAt d w.expand (w.summarizeAt d) := by
  induction w with
  | empty => exact exact_empty d
  | fire v => exact exact_fire d v
  | append _ _ ha hb => exact exact_append d ha hb
  | «repeat» n _ ha => exact exact_repeat d ha n

end Schedule

/-- An indexed summary. Computing one coordinate supplies its displacement and minimum
together so the legality and endpoint checks share the traversal. -/
structure ScheduleSummary (V : Type*) where
  atVertex : V → PrefixSummary
  length : ℕ

namespace Network

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Network V)

def scheduleSummary (w : Schedule V) : ScheduleSummary V :=
  ⟨fun i => w.summarizeAt (fun v => G.displacement v i), w.expandedLength⟩

theorem run_apply_eq_wordDisplacement (s : V → ℤ) (word : List V) (i : V) :
    G.run s word i = s i + Schedule.wordDisplacement (fun v => G.displacement v i) word := by
  induction word generalizing s with
  | nil => simp [run, Schedule.wordDisplacement]
  | cons v word ih => simp [run, step, Schedule.wordDisplacement, ih, add_assoc]

/-- Before every threshold test the physical state is the result of an earlier prefix. -/
theorem legal_iff_prefix_nonnegative (s : V → ℤ) (hs : ∀ i, 0 ≤ s i) (word : List V) :
    G.Legal s word ↔ ∀ p, p <+: word → ∀ i, 0 ≤ G.run s p i := by
  constructor
  · intro hw p hp
    obtain ⟨rest, rfl⟩ := hp
    exact G.run_nonnegative s p hs ((G.legal_append s p rest).mp hw).1
  · induction word generalizing s with
    | nil => exact fun _ => True.intro
    | cons v word ih =>
      intro h
      have hv : ∀ i, 0 ≤ G.step s v i := h [v] (List.prefix_append [v] word)
      refine ⟨(G.step_nonnegative s hs v).mpr hv, (ih _ hv) ?_⟩
      intro p hp
      exact h (v :: p) (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)

/-- Check every coordinate of the compact summary against the actual physical endpoints. -/
def checkSchedule (s t : V → ℤ) (w : Schedule V) : Bool :=
  let summary := G.scheduleSummary w
  decide (∀ i, let c := summary.atVertex i
    0 ≤ s i + c.minimum ∧ s i + c.displacement = t i)

/-- On a nonnegative start, the compact checks are equivalent to legal replay with the
specified final state. The statement covers the empty and full prefixes. -/
theorem checkSchedule_eq_true_iff (s t : V → ℤ) (w : Schedule V) (hs : ∀ i, 0 ≤ s i) :
    G.checkSchedule s t w = true ↔ G.Legal s w.expand ∧ G.run s w.expand = t := by
  simp only [checkSchedule, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨(G.legal_iff_prefix_nonnegative s hs w.expand).mpr ?_, ?_⟩
    · intro p hp i
      have he := Schedule.summarizeAt_exact (fun v => G.displacement v i) w
      rw [G.run_apply_eq_wordDisplacement]
      exact (h i).1.trans (add_le_add_right (he.2.1 p hp) (s i))
    · funext i
      have he := Schedule.summarizeAt_exact (fun v => G.displacement v i) w
      rw [G.run_apply_eq_wordDisplacement, ← he.1]
      exact (h i).2
  · rintro ⟨hl, hr⟩ i
    obtain ⟨hd, _, p, hp, he⟩ := Schedule.summarizeAt_exact (fun v => G.displacement v i) w
    have hmin := (G.legal_iff_prefix_nonnegative s hs w.expand).mp hl p hp i
    exact ⟨by simpa only [scheduleSummary, G.run_apply_eq_wordDisplacement, he] using hmin,
      by simpa only [scheduleSummary, hd, ← G.run_apply_eq_wordDisplacement] using congrFun hr i⟩

/-- Bind the same reserve to the initial and final physical inventories. -/
def checkReservedSchedule (x y reserve : V → ℕ) (w : Schedule V) : Bool :=
  G.checkSchedule (inventory x reserve) (inventory y reserve) w

theorem checkReservedSchedule_eq_true_iff (x y reserve : V → ℕ) (w : Schedule V) :
    G.checkReservedSchedule x y reserve w = true ↔
      G.Legal (inventory x reserve) w.expand ∧ G.run (inventory x reserve) w.expand = inventory y reserve :=
  G.checkSchedule_eq_true_iff _ _ w (inventory_nonnegative x reserve)

theorem reachable_of_checkReservedSchedule {x y reserve : V → ℕ} {w : Schedule V}
    (h : G.checkReservedSchedule x y reserve w = true) :
    G.Reachable (inventory x reserve) (inventory y reserve) :=
  ⟨w.expand, (G.checkReservedSchedule_eq_true_iff x y reserve w).mp h⟩

end Network

end Max.DirectedRedistribution
