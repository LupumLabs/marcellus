import Navier.Endpoint.TimeStability
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Closed guards, chronological exclusion, and shared upper cuts for an exact flow. -/

namespace Navier.Endpoint.FirstReach

set_option autoImplicit false

open Set

variable {Source : Type*}

/-- Every retained member stays strictly below its guard throughout the closed prefix. -/
def StrictlyBelowOn (guard : Source → ℝ → ℝ) (retained : Set Source) (first last : ℝ) : Prop :=
  ∀ source ∈ retained, ∀ t ∈ Icc first last, guard source t < 0

theorem StrictlyBelowOn.join {guard : Source → ℝ → ℝ} {retained : Set Source}
    {first middle last : ℝ} (before : StrictlyBelowOn guard retained first middle)
    (after : StrictlyBelowOn guard retained middle last) :
    StrictlyBelowOn guard retained first last := by
  intro source member t within
  rcases le_or_gt t middle with left | right
  · exact before source member t ⟨within.1, left⟩
  · exact after source member t ⟨right.le, within.2⟩

/-- The next interval starts at the preceding interval's exact right cut.
An empty cover spans a single time, whose guard sign is checked separately. -/
inductive ContiguousCover : ℝ → ℝ → List (ℝ × ℝ) → Prop where
  | point (time : ℝ) : ContiguousCover time time []
  | cons {first next last : ℝ} {pieces : List (ℝ × ℝ)}
      (advances : first < next) (rest : ContiguousCover next last pieces) :
      ContiguousCover first last ((first, next) :: pieces)

theorem ContiguousCover.ordered {first last : ℝ} {pieces : List (ℝ × ℝ)}
    (cover : ContiguousCover first last pieces) : first ≤ last := by
  induction cover with
  | point _ => exact le_rfl
  | cons advances _ ordered => exact advances.le.trans ordered

theorem ContiguousCover.covers {first last t : ℝ} {pieces : List (ℝ × ℝ)}
    (cover : ContiguousCover first last pieces) (within : t ∈ Ioc first last) :
    ∃ piece ∈ pieces, t ∈ Icc piece.1 piece.2 := by
  induction cover with
  | point time => exact (within.1.not_ge within.2).elim
  | @cons first next last pieces advances rest ih =>
      rcases le_or_gt t next with left | right
      · exact ⟨(first, next), List.mem_cons_self, ⟨within.1.le, left⟩⟩
      · obtain ⟨piece, member, inPiece⟩ := ih ⟨right, within.2⟩
        exact ⟨piece, List.mem_cons_of_mem _ member, inPiece⟩

theorem ContiguousCover.strictlyBelowOn {guard : Source → ℝ → ℝ} {retained : Set Source}
    {first last : ℝ} {pieces : List (ℝ × ℝ)} (cover : ContiguousCover first last pieces)
    (atStart : ∀ source ∈ retained, guard source first < 0)
    (pieceBelow : ∀ piece ∈ pieces, StrictlyBelowOn guard retained piece.1 piece.2) :
    StrictlyBelowOn guard retained first last := by
  intro source member t within
  rcases within.1.eq_or_lt with atFirst | afterFirst
  · exact atFirst ▸ atStart source member
  · obtain ⟨piece, inList, inPiece⟩ := cover.covers ⟨afterFirst, within.2⟩
    exact pieceBelow piece inList source member t inPiece

/-- One actual eligible cut satisfies the closed guard for the entire retained family. -/
structure CommonCut (eligible : ℝ → Prop) (guard : Source → ℝ → ℝ)
    (retained : Set Source) (upper : ℝ) : Prop where
  eligible_time : eligible upper
  nonnegative : ∀ source ∈ retained, 0 ≤ guard source upper

/-- A closed guard first reaches when it is nonnegative and every earlier time
from arming is strictly below it. -/
structure IsFirstReach (guard : ℝ → ℝ) (origin time : ℝ) : Prop where
  after_origin : origin ≤ time
  nonnegative : 0 ≤ guard time
  earlier : ∀ t ∈ Ico origin time, guard t < 0

theorem IsFirstReach.unique {guard : ℝ → ℝ} {origin first second : ℝ}
    (one : IsFirstReach guard origin first) (two : IsFirstReach guard origin second) :
    first = second := by
  apply le_antisymm
  · exact le_of_not_gt fun late => (one.earlier second ⟨two.after_origin, late⟩).not_ge two.nonnegative
  · exact le_of_not_gt fun late => (two.earlier first ⟨one.after_origin, late⟩).not_ge one.nonnegative

/-- The first nonnegative time is attained on the interval and is a zero. -/
theorem firstReach_of_prefix {guard : ℝ → ℝ} {origin lower upper : ℝ}
    (origin_le_lower : origin ≤ lower) (lower_lt_upper : lower < upper)
    (continuous : ContinuousOn guard (Icc lower upper))
    (belowPrefix : ∀ t ∈ Icc origin lower, guard t < 0) (atUpper : 0 ≤ guard upper) :
    ∃ time ∈ Ioc lower upper, IsFirstReach guard origin time ∧ guard time = 0 := by
  let reached := Icc lower upper ∩ guard ⁻¹' Ici 0
  have compact : IsCompact reached :=
    isCompact_Icc.of_isClosed_subset (continuous.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici) inter_subset_left
  obtain ⟨time, least⟩ := compact.exists_isLeast ⟨upper, ⟨⟨lower_lt_upper.le, le_rfl⟩, atUpper⟩⟩
  have inWindow : time ∈ Icc lower upper := least.1.1
  have nonnegative : 0 ≤ guard time := least.1.2
  have atLower := belowPrefix lower ⟨origin_le_lower, le_rfl⟩
  have afterLower : lower < time := inWindow.1.lt_of_ne
    (fun same => atLower.not_ge (same ▸ nonnegative))
  have earlier : ∀ t ∈ Ico origin time, guard t < 0 := by
    intro t before
    rcases le_or_gt t lower with inPrefix | inBracket
    · exact belowPrefix t ⟨before.1, inPrefix⟩
    · exact lt_of_not_ge fun hit =>
        before.2.not_ge (least.2 ⟨⟨inBracket.le, before.2.le.trans inWindow.2⟩, hit⟩)
  obtain ⟨root, rootInWindow, zero⟩ := intermediate_value_Icc inWindow.1
    (continuous.mono (Icc_subset_Icc_right inWindow.2))
    (show (0 : ℝ) ∈ Icc (guard lower) (guard time) from ⟨atLower.le, nonnegative⟩)
  have rootIsTime : root = time := rootInWindow.2.antisymm
    (least.2 ⟨⟨rootInWindow.1, rootInWindow.2.trans inWindow.2⟩, zero.ge⟩)
  exact ⟨time, ⟨afterLower, inWindow.2⟩,
    ⟨origin_le_lower.trans inWindow.1, nonnegative, earlier⟩, rootIsTime ▸ zero⟩

theorem firstReach_at_common_cut {guard : Source → ℝ → ℝ} {retained : Set Source}
    {eligible : ℝ → Prop} {origin lower upper : ℝ}
    (origin_le_lower : origin ≤ lower) (lower_lt_upper : lower < upper)
    (continuous : ∀ source ∈ retained, ContinuousOn (guard source) (Icc lower upper))
    (belowPrefix : StrictlyBelowOn guard retained origin lower)
    (cut : CommonCut eligible guard retained upper) :
    ∀ source ∈ retained, ∃ time ∈ Ioc lower upper,
      IsFirstReach (guard source) origin time ∧ guard source time = 0 := by
  intro source member
  exact firstReach_of_prefix origin_le_lower lower_lt_upper (continuous source member)
    (belowPrefix source member) (cut.nonnegative source member)

theorem firstReach_unique_zero_at_common_cut {guard : Source → ℝ → ℝ} {retained : Set Source}
    {eligible : ℝ → Prop} {origin lower upper : ℝ}
    (origin_le_lower : origin ≤ lower) (lower_lt_upper : lower < upper)
    (continuous : ∀ source ∈ retained, ContinuousOn (guard source) (Icc lower upper))
    (belowPrefix : StrictlyBelowOn guard retained origin lower)
    (cut : CommonCut eligible guard retained upper)
    (increases : ∀ source ∈ retained, StrictMonoOn (guard source) (Icc lower upper)) :
    ∀ source ∈ retained, ∃ time ∈ Ioc lower upper, IsFirstReach (guard source) origin time ∧
      guard source time = 0 ∧ ∀ t ∈ Icc lower upper, guard source t = 0 → t = time := by
  intro source member
  obtain ⟨time, inside, first, zero⟩ := firstReach_at_common_cut origin_le_lower lower_lt_upper
    continuous belowPrefix cut source member
  refine ⟨time, inside, first, zero, fun t ht eq => ?_⟩
  exact (increases source member).injOn ht ⟨inside.1.le, inside.2⟩ (eq.trans zero.symm)

/-- A positive derivative certified on the full bracket gives a unique, strictly rising zero,
including when the first reach is at the right cut. -/
theorem firstReach_rising_at_common_cut {guard : Source → ℝ → ℝ} {retained : Set Source}
    {eligible : ℝ → Prop} {origin lower upper : ℝ}
    (origin_le_lower : origin ≤ lower) (lower_lt_upper : lower < upper)
    (continuous : ∀ source ∈ retained, ContinuousOn (guard source) (Icc lower upper))
    (belowPrefix : StrictlyBelowOn guard retained origin lower)
    (cut : CommonCut eligible guard retained upper)
    (rises : ∀ source ∈ retained, ∀ t ∈ Icc lower upper, 0 < deriv (guard source) t) :
    ∀ source ∈ retained, ∃ time ∈ Ioc lower upper, IsFirstReach (guard source) origin time ∧
      guard source time = 0 ∧ 0 < deriv (guard source) time ∧
        ∀ t ∈ Icc lower upper, guard source t = 0 → t = time := by
  have increases (source : Source) (member : source ∈ retained) :
      StrictMonoOn (guard source) (Icc lower upper) :=
    strictMonoOn_of_deriv_pos (convex_Icc lower upper) (continuous source member)
      (fun t ht => rises source member t (interior_subset ht))
  intro source member
  obtain ⟨time, inside, first, zero, unique⟩ := firstReach_unique_zero_at_common_cut origin_le_lower
    lower_lt_upper continuous belowPrefix cut increases source member
  exact ⟨time, inside, first, zero, rises source member time ⟨inside.1.le, inside.2⟩, unique⟩

noncomputable def cellGuard (ring : Ring) (cell : Fin ring.cells) (threshold : ℝ)
    (source : State ring) (time : ℝ) : ℝ :=
  ring.endpoint time source cell - threshold

theorem cellGuard_continuous (ring : Ring) (cell : Fin ring.cells) (threshold : ℝ)
    (source : State ring) : Continuous (cellGuard ring cell threshold source) :=
  ((continuous_apply cell).comp (ring.endpoint_continuous source)).sub continuous_const

end Navier.Endpoint.FirstReach

/-- info: 'Navier.Endpoint.FirstReach.ContiguousCover.strictlyBelowOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FirstReach.ContiguousCover.strictlyBelowOn

/-- info: 'Navier.Endpoint.FirstReach.firstReach_at_common_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FirstReach.firstReach_at_common_cut

/-- info: 'Navier.Endpoint.FirstReach.firstReach_rising_at_common_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FirstReach.firstReach_rising_at_common_cut
