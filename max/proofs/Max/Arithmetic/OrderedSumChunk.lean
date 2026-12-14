import Max.Arithmetic.Accumulator

/-! Ordered prefix admission for the physical `ExactSum.add_at` path. The
integer lattice unit for binary64 is `2^-1074`. The general interval results
also apply to other integer admission bounds. -/

namespace Max.OrderedSumChunk

set_option autoImplicit false

/-- Includes the empty prefix and the completed chunk. -/
@[ext] structure Summary where
  net : Int
  minimum : Int
  maximum : Int
  deriving DecidableEq, Repr

/-- The right prefixes start at the completed left sum. -/
def Summary.append (left right : Summary) : Summary :=
  ⟨left.net + right.net, min left.minimum (left.net + right.minimum),
    max left.maximum (left.net + right.maximum)⟩

theorem Summary.append_assoc (a b c : Summary) :
    (a.append b).append c = a.append (b.append c) := by
  ext <;> simp only [Summary.append, add_min, add_max, add_assoc, min_assoc, max_assoc]

def summarize : List Int → Summary
  | [] => ⟨0, 0, 0⟩
  | a :: rest =>
    let s := summarize rest
    ⟨a + s.net, min 0 (a + s.minimum), max 0 (a + s.maximum)⟩

theorem summarize_net (terms : List Int) : (summarize terms).net = terms.sum := by
  induction terms with
  | nil => rfl
  | cons a rest ih => simp only [summarize, List.sum_cons, ih]

private theorem extrema_contain_ends (terms : List Int) :
    (summarize terms).minimum ≤ 0 ∧ 0 ≤ (summarize terms).maximum ∧
    (summarize terms).minimum ≤ (summarize terms).net ∧
    (summarize terms).net ≤ (summarize terms).maximum := by
  induction terms with
  | nil => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | cons a rest ih =>
    exact ⟨min_le_left .., le_max_left ..,
      (min_le_right ..).trans (add_le_add_right ih.2.2.1 a),
      (add_le_add_right ih.2.2.2 a).trans (le_max_right ..)⟩

theorem summarize_append (left right : List Int) :
    summarize (left ++ right) = (summarize left).append (summarize right) := by
  induction left with
  | nil =>
    have bounds := extrema_contain_ends right
    ext <;> simp [summarize, Summary.append, min_eq_right bounds.1, max_eq_right bounds.2.1]
  | cons a rest ih =>
    ext <;> simp only [List.cons_append, summarize, ih, Summary.append, add_min, add_max,
      add_assoc, min_assoc, max_assoc]

abbrev Within (lo hi x : Int) : Prop := lo ≤ x ∧ x ≤ hi

/-- The incoming sums for which every translated prefix lies in `[lo, hi]`. -/
abbrev Summary.Admits (s : Summary) (lo hi start : Int) : Prop :=
  Within (lo - s.minimum) (hi - s.maximum) start

theorem Summary.admits_append (a b : Summary) (lo hi start : Int) :
    (a.append b).Admits lo hi start ↔
      a.Admits lo hi start ∧ b.Admits lo hi (start + a.net) := by
  simp only [Summary.Admits, Within, Summary.append]
  omega

private theorem admits_cons (a : Int) (rest : List Int) (lo hi start : Int) :
    (summarize (a :: rest)).Admits lo hi start ↔
      Within lo hi start ∧ (summarize rest).Admits lo hi (start + a) := by
  simp only [Summary.Admits, Within, summarize]
  omega

private theorem admits_start {terms : List Int} {lo hi start : Int}
    (admitted : (summarize terms).Admits lo hi start) : Within lo hi start := by
  obtain ⟨low, high, _⟩ := extrema_contain_ends terms
  obtain ⟨left, right⟩ := admitted
  constructor <;> omega

/-- Every prefix length can be tested directly against the sequential sums.
Lengths beyond the list test the completed chunk. -/
theorem admits_iff_prefixes (terms : List Int) (lo hi start : Int) :
    (summarize terms).Admits lo hi start ↔
      ∀ k : Nat, Within lo hi (start + (terms.take k).sum) := by
  induction terms generalizing start with
  | nil => simp [summarize, Summary.Admits, Within]
  | cons a rest ih =>
    rw [admits_cons, ih]
    constructor
    · rintro ⟨head, tail⟩ (_ | k)
      · simpa using head
      · simpa [List.take_succ_cons, add_assoc] using tail k
    · intro prefixes
      exact ⟨by simpa using prefixes 0,
        fun k => by simpa [List.take_succ_cons, add_assoc] using prefixes (k + 1)⟩

/-- Each term carries its own failure label. An admitted incoming value is
the precondition for an ordinary physical run. -/
def replay {α : Type} (units : α → Int) (lo hi start : Int) : List α → Except α Int
  | [] => .ok start
  | term :: rest =>
    if Within lo hi (start + units term) then replay units lo hi (start + units term) rest
    else .error term

/-- Erasing the first failure label retains precisely the admitted domain and
the exact final sum on that domain. -/
theorem replay_toOption {α : Type} (units : α → Int) (lo hi start : Int) (terms : List α)
    (incoming : Within lo hi start) :
    (replay units lo hi start terms).toOption =
      if (summarize (terms.map units)).Admits lo hi start then
        some (start + (summarize (terms.map units)).net) else none := by
  induction terms generalizing start with
  | nil =>
    simp only [replay, Except.toOption, List.map_nil, summarize, Summary.Admits, sub_zero, add_zero]
    rw [if_pos incoming]
  | cons a rest ih =>
    simp only [replay, List.map_cons, admits_cons, and_iff_right incoming]
    by_cases fits : Within lo hi (start + units a)
    · rw [if_pos fits, ih _ fits]
      simp only [summarize, add_assoc]
    · rw [if_neg fits, if_neg (fun admitted => fits (admits_start admitted))]
      rfl

/-- Observations include the empty prefix, even when a caller supplies an
integer start outside the interval. -/
def observe (lo hi start : Int) (terms : List Int) : Option Int :=
  if Within lo hi start then (replay id lo hi start terms).toOption else none

def Summary.apply? (s : Summary) (lo hi start : Int) : Option Int :=
  if s.Admits lo hi start then some (start + s.net) else none

theorem observe_eq_summary (lo hi start : Int) (terms : List Int) :
    observe lo hi start terms = (summarize terms).apply? lo hi start := by
  unfold observe Summary.apply?
  by_cases fits : Within lo hi start
  · rw [if_pos fits]
    simpa only [List.map_id] using replay_toOption id lo hi start terms fits
  · rw [if_neg fits, if_neg (fun h => fits (admits_start h))]

theorem observe_append (lo hi start : Int) (left right : List Int) :
    observe lo hi start (left ++ right) =
      (observe lo hi start left).bind (fun finish => observe lo hi finish right) := by
  simp only [observe_eq_summary, summarize_append, Summary.apply?, Summary.admits_append]
  by_cases l : (summarize left).Admits lo hi start
  · rw [if_pos l]
    simp only [and_iff_right l, Option.bind, Summary.append, add_assoc]
  · rw [if_neg l, if_neg (fun h => l h.1)]
    rfl

/-- The prefix range is wider than the entire admission interval. -/
abbrev Summary.Dead (s : Summary) (lo hi : Int) : Prop := hi - lo < s.maximum - s.minimum

private theorem apply_eq_iff (lo hi : Int) (a b : Summary) :
    (∀ start, a.apply? lo hi start = b.apply? lo hi start) ↔
      (a.Dead lo hi ∧ b.Dead lo hi) ∨ a = b := by
  constructor
  · intro equal
    have domain (x : Int) : a.Admits lo hi x ↔ b.Admits lo hi x := by
      constructor
      · intro admitted
        by_contra refused
        simpa only [Summary.apply?, if_pos admitted, if_neg refused, reduceCtorEq] using equal x
      · intro admitted
        by_contra refused
        simpa only [Summary.apply?, if_pos admitted, if_neg refused, reduceCtorEq] using equal x
    by_cases live : lo - a.minimum ≤ hi - a.maximum
    · right
      have aLow : a.Admits lo hi (lo - a.minimum) := ⟨le_rfl, live⟩
      have aHigh : a.Admits lo hi (hi - a.maximum) := ⟨live, le_rfl⟩
      have bAtLow := (domain _).mp aLow
      have bLive := bAtLow.1.trans bAtLow.2
      have lower₁ := bAtLow.1
      have upper₁ := ((domain _).mp aHigh).2
      have lower₂ := ((domain _).mpr ⟨le_rfl, bLive⟩).1
      have upper₂ := ((domain _).mpr ⟨bLive, le_rfl⟩).2
      have net := equal (lo - a.minimum)
      simp only [Summary.apply?, if_pos aLow, if_pos bAtLow, Option.some.injEq] at net
      ext <;> omega
    · left
      refine ⟨by unfold Summary.Dead; omega, ?_⟩
      by_contra bLive
      have bLow : b.Admits lo hi (lo - b.minimum) := ⟨le_rfl, by unfold Summary.Dead at bLive; omega⟩
      obtain ⟨lower, upper⟩ := (domain _).mpr bLow
      omega
  · rintro (⟨aDead, bDead⟩ | rfl) start
    · have impossible (s : Summary) (dead : s.Dead lo hi) : ¬ s.Admits lo hi start := by
        unfold Summary.Dead at dead
        rintro ⟨lower, upper⟩
        omega
      simp only [Summary.apply?, if_neg (impossible a aDead), if_neg (impossible b bDead)]
    · rfl

/-- The complete classification for all integer starts. A feasible chunk has
two observable endpoint starts and one of them also determines the net. All
permanently refused chunks give the same observation. -/
theorem observations_eq_iff (lo hi : Int) (left right : List Int) :
    (∀ start, observe lo hi start left = observe lo hi start right) ↔
      ((summarize left).Dead lo hi ∧ (summarize right).Dead lo hi) ∨
        summarize left = summarize right := by
  simpa only [observe_eq_summary] using apply_eq_iff lo hi (summarize left) (summarize right)

/-- Allowing arbitrary ordered material before and after each chunk induces
the same equivalence as observing the chunk at every integer start. -/
theorem contexts_eq_iff (lo hi : Int) (left right : List Int) :
    (∀ before after start, observe lo hi start (before ++ left ++ after) =
      observe lo hi start (before ++ right ++ after)) ↔
      ((summarize left).Dead lo hi ∧ (summarize right).Dead lo hi) ∨
        summarize left = summarize right := by
  rw [← observations_eq_iff]
  constructor
  · intro contexts start
    simpa using contexts [] [] start
  · intro equal before after start
    simp only [observe_append, equal]

private abbrev Coordinates (width : Nat) :=
  (k : Fin (width + 1)) × Fin (k.val + 1) × Fin (k.val + 1)

private def coordinateSummary {width : Nat} : Coordinates width → Summary
  | ⟨k, i, j⟩ => ⟨(j.val : Int) - i.val, -(i.val : Int), (k.val : Int) - i.val⟩

private theorem coordinate_injective {width : Nat} :
    Function.Injective (coordinateSummary (width := width)) := by
  rintro ⟨k, i, j⟩ ⟨l, p, q⟩ same
  have low := congrArg Summary.minimum same
  have high := congrArg Summary.maximum same
  have net := congrArg Summary.net same
  simp only [coordinateSummary] at low high net
  have span : k = l := Fin.ext (by omega)
  subst l
  have : i = p := Fin.ext (by omega)
  have : j = q := Fin.ext (by omega)
  congr

private def representative (width : Nat) : Option (Coordinates width) → List Int
  | none => [(width : Int) + 1]
  | some ⟨k, i, j⟩ => [-(i.val : Int), k.val, (j.val : Int) - k.val]

private theorem representative_some {width : Nat} (c : Coordinates width) :
    summarize (representative width (some c)) = coordinateSummary c := by
  obtain ⟨k, i, j⟩ := c
  have := i.isLt
  have := j.isLt
  ext <;> simp only [representative, summarize, coordinateSummary] <;> omega

private theorem representative_dead (width : Nat) :
    (summarize (representative width none)).Dead 0 width := by
  simp only [representative, summarize, Summary.Dead]
  omega

private def liveSummary (width : Nat) (s : Summary) : Option Summary :=
  if s.Dead 0 width then none else some s

private theorem representative_liveSummary {width : Nat} (c : Option (Coordinates width)) :
    liveSummary width (summarize (representative width c)) = c.map coordinateSummary := by
  cases c with
  | none => exact if_pos (representative_dead width)
  | some c =>
    rw [representative_some]
    apply if_neg
    obtain ⟨k, i, j⟩ := c
    have := k.isLt
    simp only [coordinateSummary, Summary.Dead]
    omega

private abbrev Observations (lo : Int) (width : Nat) :=
  Set.range (fun terms : List Int => fun start => observe lo (lo + width) start terms)

private def representedObservation (lo : Int) (width : Nat) (c : Option (Coordinates width)) :
    Observations lo width :=
  ⟨fun start => observe lo (lo + width) start (representative width c), ⟨representative width c, rfl⟩⟩

private theorem representatives_bijective (lo : Int) (width : Nat) :
    Function.Bijective (representedObservation lo width) := by
  have equiv (a b : List Int) :
      (∀ x, observe lo (lo + width) x a = observe lo (lo + width) x b) ↔
        ((summarize a).Dead 0 width ∧ (summarize b).Dead 0 width) ∨ summarize a = summarize b := by
    rw [observations_eq_iff]
    simp [Summary.Dead]
  constructor
  · intro a b equal
    have sameObservation := (equiv (representative width a) (representative width b)).mp
      (fun x => congrFun (congrArg Subtype.val equal) x)
    have keys : a.map coordinateSummary = b.map coordinateSummary := by
      rw [← representative_liveSummary, ← representative_liveSummary]
      rcases sameObservation with ⟨da, db⟩ | same
      · simp only [liveSummary, if_pos da, if_pos db]
      · rw [same]
    cases a <;> cases b <;> simp only [Option.map, Option.some.injEq, reduceCtorEq] at keys ⊢
    exact coordinate_injective keys
  · rintro ⟨_, terms, rfl⟩
    by_cases dead : (summarize terms).Dead 0 width
    · exact ⟨none, Subtype.ext (funext ((equiv ..).mpr (.inl ⟨representative_dead _, dead⟩)))⟩
    · obtain ⟨low, high, netLow, netHigh⟩ := extrema_contain_ends terms
      unfold Summary.Dead at dead
      let k : Fin (width + 1) := ⟨((summarize terms).maximum - (summarize terms).minimum).toNat, by omega⟩
      let i : Fin (k.val + 1) := ⟨(-(summarize terms).minimum).toNat, by dsimp [k]; omega⟩
      let j : Fin (k.val + 1) := ⟨((summarize terms).net - (summarize terms).minimum).toNat, by dsimp [k]; omega⟩
      have same : summarize (representative width (some ⟨k, i, j⟩)) = summarize terms := by
        rw [representative_some]
        ext <;> dsimp [coordinateSummary, k, i, j] <;> omega
      exact ⟨some ⟨k, i, j⟩, Subtype.ext (funext ((equiv ..).mpr (.inr same)))⟩

/-- Exact number of distinguishable chunk observations on an interval of
width `w` in integer units. At prefix span `k`, the depth below zero and the
final offset above the minimum independently take the values `0` through
`k`. One further observation represents all permanently refused chunks. -/
theorem observation_count (lo : Int) (w : Nat) :
    Nat.card (Set.range (fun terms : List Int => fun start => observe lo (lo + w) start terms)) =
      (∑ k : Fin (w + 1), (k.val + 1) ^ 2) + 1 := by
  rw [Nat.card_congr (Equiv.ofBijective _ (representatives_bijective lo w)).symm]
  simp only [Nat.card_eq_fintype_card, Fintype.card_option, Coordinates, Fintype.card_sigma,
    Fintype.card_prod, Fintype.card_fin, pow_two]

private theorem replay_append {α : Type} (units : α → Int) (lo hi start : Int) (left right : List α) :
    replay units lo hi start (left ++ right) =
      (replay units lo hi start left).bind (fun finish => replay units lo hi finish right) := by
  induction left generalizing start with
  | nil => rfl
  | cons term rest ih =>
    simp only [List.cons_append, replay]
    split
    · exact ih _
    · rfl

/-- A split can skip an admitted left child. When that child fails, its own
first failing term is also the first failure in the concatenation. -/
theorem replay_split {α : Type} (units : α → Int) (lo hi start : Int) (left right : List α)
    (incoming : Within lo hi start) :
    replay units lo hi start (left ++ right) =
      if (summarize (left.map units)).Admits lo hi start then
        replay units lo hi (start + (summarize (left.map units)).net) right
      else replay units lo hi start left := by
  have observation := replay_toOption units lo hi start left incoming
  rw [replay_append]
  by_cases admitted : (summarize (left.map units)).Admits lo hi start
  · rw [if_pos admitted] at observation ⊢
    cases ran : replay units lo hi start left with
    | error term => simp [ran, Except.toOption] at observation
    | ok finish =>
      have same : finish = start + (summarize (left.map units)).net := by
        simpa [ran, Except.toOption] using observation
      rw [same]
      rfl
  · rw [if_neg admitted] at observation ⊢
    cases ran : replay units lo hi start left with
    | error term => rfl
    | ok finish => simp [ran, Except.toOption] at observation

/-- Permuting these two terms preserves the net and largest absolute prefix.
At the shifted start only one ordering admits both terms. -/
theorem signed_excursion_control :
    ([2, -2] : List Int).Perm [-2, 2] ∧
    (summarize [2, -2]).net = (summarize [-2, 2]).net ∧
    max (-(summarize [2, -2]).minimum) (summarize [2, -2]).maximum =
      max (-(summarize [-2, 2]).minimum) (summarize [-2, 2]).maximum ∧
    observe (-2) 2 1 [2, -2] = none ∧ observe (-2) 2 1 [-2, 2] = some 1 :=
  ⟨List.Perm.swap .., by decide⟩

/-- Identical summaries and lengths can place the first failure at different
indices. Each input is labelled by its original zero-based position. -/
theorem first_refusal_control :
    summarize [2, -2, 0] = summarize [0, 2, -2] ∧
    ([2, -2, 0] : List Int).length = ([0, 2, -2] : List Int).length ∧
    replay Prod.fst (-2) 2 1 ([2, -2, 0] : List Int).zipIdx = .error (2, 0) ∧
    replay Prod.fst (-2) 2 1 ([0, 2, -2] : List Int).zipIdx = .error (2, 1) := by decide

open Aeneas Aeneas.Std Result Max.CompactBinary64 MaxAccumulatorSource
open Max.Accumulator (NativeResult Represents)
open Max.WideNearest (overflowMidpoint)

set_option exponentiation.threshold 2200

/-- Last integer magnitude in minimum-subnormal units which rounds finite. -/
def physicalLimit : Int := (overflowMidpoint : Int) - 1

theorem within_physical_iff (x : Int) :
    Within (-physicalLimit) physicalLimit x ↔ x.natAbs < overflowMidpoint := by
  rw [← Int.ofNat_lt, ← Int.abs_eq_natAbs, abs_lt]
  unfold Within physicalLimit
  omega

private theorem midpoint_le_capacity : overflowMidpoint ≤ Max.SignedUpdate.capacity := by decide

/-- A single physical add with allocation available, starting from a state
whose rounded total is finite. This covers both zero encodings. -/
private theorem physical_step (stage : error.Stage) (state : sum.ExactSum) {start : Int}
    (valid : Represents start state) (incoming : Within (-physicalLimit) physicalLimit start)
    (word : U64) (finite : FiniteWord word) (index : Usize) :
    ∃ next, sum.ExactSum.add_at true state word stage index = ok
        ((if Within (-physicalLimit) physicalLimit (start + valueUnits word)
          then .Ok () else .Err (.Arithmetic stage index)), next) ∧
      (Within (-physicalLimit) physicalLimit (start + valueUnits word) →
        Represents (start + valueUnits word) next) := by
  obtain ⟨status, next, ran, report⟩ := Max.Accumulator.add_at_execution true state valid word stage index
  have status_eq : status = if (start + valueUnits word).natAbs < overflowMidpoint
      then .Ok () else .Err (.Arithmetic stage index) := by
    cases report with
    | nonfinite bad => exact (bad finite).elim
    | zero _ zero => rw [(valueUnits_zero_iff word).2 zero, add_zero, if_pos ((within_physical_iff _).1 incoming)]
    | compact _ _ _ _ _ _ _ _ updated => exact (if_pos updated.belowMidpoint).symm
    | allocation _ _ _ _ _ unavailable _ => cases unavailable
    | promoted _ _ _ _ _ _ _ _ admitted _ => exact (if_pos (admitted.resolve_left (by decide))).symm
    | refusedPromotion _ _ _ _ _ _ _ _ overflow => exact (if_neg (Nat.not_lt.mpr overflow)).symm
    | wide _ _ _ _ _ _ => simp only [Max.Accumulator.rangeResult, if_true]
    | limbOverflow _ _ _ _ _ carried _ =>
      have refused : ¬ (start + valueUnits word).natAbs < overflowMidpoint := by
        intro small
        have impossible : (none : Option Unit) = some () :=
          carried.status_eq.trans (if_pos (small.trans_le midpoint_le_capacity))
        cases impossible
      exact (if_neg refused).symm
  simp only [within_physical_iff]
  refine ⟨next, status_eq ▸ ran, fun fits => report.success valid ?_⟩
  rw [status_eq, if_pos fits]

/-- Run the captured physical addition in order, preserving each supplied
index and the state the native call returns on its first error. -/
def physicalSequence (allocate : Bool) (stage : error.Stage) (state : sum.ExactSum) :
    List (U64 × Usize) → Result (NativeResult × sum.ExactSum)
  | [] => ok (.Ok (), state)
  | (word, index) :: rest => do
    let (status, next) ← sum.ExactSum.add_at allocate state word stage index
    match status with
    | .Ok () => physicalSequence allocate stage next rest
    | .Err e => ok (.Err e, next)

abbrev termUnits (term : U64 × Usize) : Int := valueUnits term.1

/-- With finite words and successful allocation when requested, ordered
integer replay gives the native first arithmetic stage and index on refusal,
or the represented exact sum on success. -/
theorem physical_sequence_execution (stage : error.Stage) (state : sum.ExactSum) {start : Int}
    (valid : Represents start state) (incoming : Within (-physicalLimit) physicalLimit start)
    (terms : List (U64 × Usize)) (finite : ∀ term ∈ terms, FiniteWord term.1) :
    ∃ status next, physicalSequence true stage state terms = ok (status, next) ∧
      match replay termUnits (-physicalLimit) physicalLimit start terms with
      | .ok finish => status = .Ok () ∧ Represents finish next
      | .error term => status = .Err (.Arithmetic stage term.2) := by
  induction terms generalizing state start with
  | nil => exact ⟨.Ok (), state, rfl, rfl, valid⟩
  | cons term rest ih =>
    obtain ⟨word, index⟩ := term
    obtain ⟨after, step, updated⟩ := physical_step stage state valid incoming word
      (finite (word, index) (by simp)) index
    by_cases fits : Within (-physicalLimit) physicalLimit (start + valueUnits word)
    · rw [if_pos fits] at step
      obtain ⟨status, next, ran, report⟩ := ih after (updated fits) fits
        (fun term member => finite term (List.mem_cons_of_mem _ member))
      refine ⟨status, next, ?_, ?_⟩
      · simp [physicalSequence, step, ran]
      · simpa only [replay, termUnits, if_pos fits] using report
    · rw [if_neg fits] at step
      exact ⟨.Err (.Arithmetic stage index), after, by simp [physicalSequence, step],
        by simp only [replay, termUnits, if_neg fits]⟩

/-- The chunk preflight characterizes success of the ordered native calls.
The incoming state can use either accumulator representation. -/
theorem physical_sequence_admits_iff (stage : error.Stage) (state : sum.ExactSum) {start : Int}
    (valid : Represents start state) (incoming : Within (-physicalLimit) physicalLimit start)
    (terms : List (U64 × Usize)) (finite : ∀ term ∈ terms, FiniteWord term.1) :
    (∃ next, physicalSequence true stage state terms = ok (.Ok (), next) ∧
      Represents (start + (summarize (terms.map termUnits)).net) next) ↔
    (summarize (terms.map termUnits)).Admits (-physicalLimit) physicalLimit start := by
  obtain ⟨status, next, ran, report⟩ := physical_sequence_execution stage state valid incoming terms finite
  have observation := replay_toOption termUnits (-physicalLimit) physicalLimit start terms incoming
  cases replayed : replay termUnits (-physicalLimit) physicalLimit start terms with
  | ok finish =>
    rw [replayed] at report observation
    have admitted : (summarize (terms.map termUnits)).Admits (-physicalLimit) physicalLimit start := by
      by_contra refused
      rw [if_neg refused] at observation
      cases observation
    rw [if_pos admitted] at observation
    have finalValue := Option.some.inj observation
    exact iff_of_true ⟨next, report.1 ▸ ran, finalValue ▸ report.2⟩ admitted
  | error term =>
    rw [replayed] at report observation
    apply iff_of_false
    · rintro ⟨other, accepted, _⟩
      rw [report] at ran
      rw [ran] at accepted
      cases accepted
    · intro admitted
      rw [if_pos admitted] at observation
      cases observation

/-- Two additions of maximum finite overflow at the second input. Moving
the cancelling negative word earlier admits the same exact completed sum. -/
theorem max_finite_control :
    let p := (0x7fefffffffffffff#u64 : U64)
    let n := (0xffefffffffffffff#u64 : U64)
    FiniteWord p ∧ FiniteWord n ∧ ([p, p, n].map valueUnits).sum = valueUnits p ∧
    replay termUnits (-physicalLimit) physicalLimit 0 [(p, 13#usize), (p, 7#usize), (n, 42#usize)] =
      .error (p, 7#usize) ∧
    replay termUnits (-physicalLimit) physicalLimit 0 [(p, 13#usize), (n, 42#usize), (p, 7#usize)] =
      .ok (valueUnits p) := by
  dsimp only
  unfold FiniteWord
  decide

/-- The captured calls report the supplied index `7` for the overflowing
order and represent maximum finite after the cancelling order. -/
theorem max_finite_native_control (stage : error.Stage) (state : sum.ExactSum) (valid : Represents 0 state) :
    let p := (0x7fefffffffffffff#u64 : U64)
    let n := (0xffefffffffffffff#u64 : U64)
    (∃ after, physicalSequence true stage state [(p, 13#usize), (p, 7#usize), (n, 42#usize)] =
      ok (.Err (.Arithmetic stage 7#usize), after)) ∧
    (∃ after, physicalSequence true stage state [(p, 13#usize), (n, 42#usize), (p, 7#usize)] =
      ok (.Ok (), after) ∧ Represents (valueUnits p) after) := by
  dsimp only
  obtain ⟨positive, negative, _, refused, accepted⟩ := max_finite_control
  have incoming : Within (-physicalLimit) physicalLimit 0 := (within_physical_iff _).2 (by decide)
  constructor
  · obtain ⟨status, after, ran, report⟩ := physical_sequence_execution stage state valid incoming
      [(0x7fefffffffffffff#u64, 13#usize), (0x7fefffffffffffff#u64, 7#usize),
       (0xffefffffffffffff#u64, 42#usize)] (by simp [positive, negative])
    rw [refused] at report
    exact ⟨after, report ▸ ran⟩
  · obtain ⟨status, after, ran, report⟩ := physical_sequence_execution stage state valid incoming
      [(0x7fefffffffffffff#u64, 13#usize), (0xffefffffffffffff#u64, 42#usize),
       (0x7fefffffffffffff#u64, 7#usize)] (by simp [positive, negative])
    rw [accepted] at report
    exact ⟨after, report.1 ▸ ran, report.2⟩

end Max.OrderedSumChunk

/-- info: 'Max.OrderedSumChunk.Summary.append_assoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Max.OrderedSumChunk.Summary.append_assoc

/-- info: 'Max.OrderedSumChunk.summarize_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.OrderedSumChunk.summarize_append

/-- info: 'Max.OrderedSumChunk.admits_iff_prefixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.OrderedSumChunk.admits_iff_prefixes

/-- info: 'Max.OrderedSumChunk.contexts_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.OrderedSumChunk.contexts_eq_iff

/-- info: 'Max.OrderedSumChunk.observation_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.OrderedSumChunk.observation_count

/-- info: 'Max.OrderedSumChunk.replay_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.OrderedSumChunk.replay_split

/-- info: 'Max.OrderedSumChunk.signed_excursion_control' does not depend on any axioms -/
#guard_msgs in
#print axioms Max.OrderedSumChunk.signed_excursion_control

/-- info: 'Max.OrderedSumChunk.first_refusal_control' does not depend on any axioms -/
#guard_msgs in
#print axioms Max.OrderedSumChunk.first_refusal_control

/-- info: 'Max.OrderedSumChunk.within_physical_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.OrderedSumChunk.within_physical_iff

/-- info: 'Max.OrderedSumChunk.physical_sequence_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.OrderedSumChunk.physical_sequence_execution

/-- info: 'Max.OrderedSumChunk.physical_sequence_admits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.OrderedSumChunk.physical_sequence_admits_iff

/-- info: 'Max.OrderedSumChunk.max_finite_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.OrderedSumChunk.max_finite_control

/-- info: 'Max.OrderedSumChunk.max_finite_native_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.OrderedSumChunk.max_finite_native_control
