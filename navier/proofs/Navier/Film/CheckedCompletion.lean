import Navier.Film.CoalescenceOrder
import Navier.Film.RadiusTail

/-! Checked-volume Boolean acceptance for the captured fixed-centre coalescence scan.
The deterministic completion runs in the original physical slot order supplied to
`evaluate`. Holes are isolated. Each assigned slot contributes its original payload
directly to its earliest surviving neighbour. -/

open Aeneas Aeneas.Std NavierFilmSource
open Navier.SourceProofs.Film.Contact Navier.SourceProofs.Film.Coalescence

namespace Navier.SourceProofs.Film.CheckedCompletion

set_option autoImplicit false

private def candidates (near : Nat → Nat → Bool) (p : Nat → Nat) (j : Nat) : Finset Nat :=
  (Finset.range j).filter fun i => p i = i ∧ near i j = true

private def chooseParent (near : Nat → Nat → Bool) (p : Nat → Nat) (j : Nat) : Nat :=
  (insert j (candidates near p j)).min' (Finset.insert_nonempty _ _)

/-- A fresh rank selects the least adjacent earlier survivor, defaulting to itself. -/
def greedyParents (near : Nat → Nat → Bool) : Nat → Nat → Nat
  | 0 => id
  | n + 1 => fun i =>
    if i = n then chooseParent near (greedyParents near n) n else greedyParents near n i

/-- The three local properties characterizing the completed greedy assignment. -/
structure Greedy (near : Nat → Nat → Bool) (n : Nat) (p : Nat → Nat) : Prop where
  earlier : ∀ j < n, p j ≤ j
  direct : ∀ j < n, p j < j → p (p j) = p j ∧ near (p j) j = true
  least : ∀ i j, i < j → j < n → p i = i → near i j = true → p j ≤ i

theorem greedyParents_spec (near : Nat → Nat → Bool) (n : Nat) :
    Greedy near n (greedyParents near n) := by
  induction n with
  | zero => constructor <;> intros <;> omega
  | succ n ih =>
    let p := greedyParents near n
    let a := chooseParent near p n
    have amem : a ∈ insert n (candidates near p n) := Finset.min'_mem _ _
    have ale (i) (hi : i ∈ insert n (candidates near p n)) : a ≤ i := Finset.min'_le _ _ hi
    have an : a ≤ n := ale _ (Finset.mem_insert_self ..)
    have old (i) (hi : i < n) : greedyParents near (n+1) i = p i := by
      simp [greedyParents, Ne.symm (Nat.ne_of_gt hi), p]
    have new : greedyParents near (n+1) n = a := by simp [greedyParents, a, p]
    constructor
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [old j hj]; exact ih.earlier j hj
      · exact new ▸ an
    · intro j hj earlier
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [old j hj] at earlier ⊢
        rw [old (p j) (by omega)]
        exact ih.direct j hj earlier
      · rw [new] at earlier ⊢
        rw [old a earlier]
        have h := (Finset.mem_insert.mp amem).resolve_left (by omega)
        exact (Finset.mem_filter.mp h).2
    · intro i j ij hj anchor edge
      have iold := old i (by omega)
      rw [iold] at anchor
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [old j hj]
        exact ih.least i j ij hj anchor edge
      · rw [new]
        exact ale i (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr ij, anchor, edge⟩))

/-- Contact on the immutable input slots. The squared-radius boundary is inclusive. -/
def originalNear {N : Usize} (input : Drops N) (radius : U16) (i j : Nat) : Bool :=
  match slot input i, slot input j with
  | some a, some b => decide (touches a b radius)
  | _, _ => false

/-- Original physical slots deleted by the deterministic completion. -/
def deletions (n : Nat) (p : Nat → Nat) : Finset Nat :=
  (Finset.range n).filter fun j => p j < j

private def visited (n : Nat) (p : Nat → Nat) (left right : Nat) : Finset Nat :=
  (deletions n p).filter fun j => p j < left ∨ (p j = left ∧ j < right)

/-- Original members contributing to a row after committing exactly the given children. -/
def members (p : Nat → Nat) (committed : Finset Nat) (i : Nat) : Finset Nat :=
  insert i (committed.filter fun j => p j = i)

/-- The load is in unbounded naturals so the checked word bound remains explicit. -/
def load {N : Usize} (input : Drops N) (p : Nat → Nat) (committed : Finset Nat) (i : Nat) : Nat :=
  ∑ j ∈ members p committed i, amount (slot input j)

private theorem mem_visited {n : Nat} {p : Nat → Nat} {i j v : Nat} :
    v ∈ visited n p i j ↔ v < n ∧ p v < v ∧ Before i j (p v) v := by
  simp [visited, deletions, Before, and_assoc]

private theorem visited_initial (n : Nat) (p : Nat → Nat) : visited n p 0 1 = ∅ := by
  ext k
  simp only [mem_visited, Finset.notMem_empty, iff_false, Before]
  omega

private theorem visited_row {n : Nat} {p : Nat → Nat} {i j : Nat} (done_ : n ≤ j) :
    visited n p (i+1) (i+2) = visited n p i j := by
  ext k
  simp only [mem_visited, Before]
  omega

private theorem visited_finished {n : Nat} {p : Nat → Nat} {i j : Nat} (done_ : n ≤ i) :
    visited n p i j = deletions n p := by
  ext k
  simp only [mem_visited, deletions, Finset.mem_filter, Finset.mem_range, Before]
  omega

private theorem visited_miss {n : Nat} {p : Nat → Nat} {i j : Nat} (h : p j ≠ i) :
    visited n p i (j+1) = visited n p i j := by
  ext k
  simp only [mem_visited, Before]
  by_cases eq : k = j <;> (try subst k) <;> omega

private theorem visited_hit {n : Nat} {p : Nat → Nat} {i j : Nat}
    (ij : i < j) (jn : j < n) (h : p j = i) :
    visited n p i (j+1) = insert j (visited n p i j) := by
  ext k
  simp only [mem_visited, Finset.mem_insert, Before]
  by_cases eq : k = j <;> (try subst k) <;> omega

private theorem not_yet {n : Nat} {p : Nat → Nat} {i j : Nat} (h : p j = i) :
    j ∉ visited n p i j := by
  simp [mem_visited, Before, h]

private theorem members_mono {p : Nat → Nat} {s t : Finset Nat} (h : s ⊆ t) (i : Nat) :
    members p s i ⊆ members p t i := by
  exact Finset.insert_subset_insert i (Finset.filter_subset_filter _ h)

private theorem load_mono {N : Usize} (input : Drops N) {p : Nat → Nat} {s t : Finset Nat}
    (h : s ⊆ t) (i : Nat) : load input p s i ≤ load input p t i :=
  Finset.sum_le_sum_of_subset_of_nonneg (members_mono h i) (fun _ _ _ => Nat.zero_le _)

private theorem load_insert {N : Usize} (input : Drops N) {p : Nat → Nat} {s : Finset Nat}
    {i j : Nat} (target : p j = i) (ij : i ≠ j) (fresh : j ∉ s) :
    load input p (insert j s) i = load input p s i + amount (slot input j) := by
  have fresh' : j ∉ members p s i := by simp [members, Ne.symm ij, fresh]
  have eq : members p (insert j s) i = insert j (members p s i) := by
    ext v; simp [members]; grind
  rw [load, eq, Finset.sum_insert fresh', Nat.add_comm]
  rfl

private theorem load_other {N : Usize} (input : Drops N) {p : Nat → Nat} {s : Finset Nat}
    {i j : Nat} (different : p j ≠ i) : load input p (insert j s) i = load input p s i := by
  simp [load, members, Finset.filter_insert, different]

private theorem originalNear_live {N : Usize} {input : Drops N} {r : U16} {i j : Nat}
    (h : originalNear input r i j = true) : slot input i ≠ none ∧ slot input j ≠ none := by
  cases first : slot input i <;> cases second : slot input j <;>
    simp_all [originalNear]

/-- Every still-live slot strictly after the current row is the pristine original drop. -/
theorem prefix_later_pristine {N : Usize} {input drops : Drops N} {r : U16}
    {k arrivals moves : U32} {work : film.Work} {l t : Usize}
    (history : Prefix input r k arrivals moves drops work l t) :
    ∀ j, l.val < j → ∀ d, slot drops j = some d → slot input j = some d := by
  induction history with
  | initial => intro _ _ _ h; exact h
  | skip _ _ _ _ _ ih => exact ih
  | row _ _ _ advance _ ih =>
    intro j later d hd
    exact ih j (by omega) d hd
  | @pair before _ left right _ first second result _ lb rb _ secondAt success _ ih =>
    intro j later d hd
    rw [slot_set _ _ _ rb, slot_set _ _ _ lb, if_neg (by omega : j ≠ left.val)] at hd
    by_cases eq : j = right.val
    · subst j
      rw [if_pos rfl] at hd
      rcases success with miss | hit
      · rw [miss.2.2.1] at hd
        exact ih _ later d (secondAt.trans hd)
      · rw [hit.2.2.1] at hd
        contradiction
    · rw [if_neg eq] at hd
      exact ih j later d hd

/-- What an actual captured prefix has committed, measured on original physical slots. -/
private structure Tracks {N : Usize} (input drops : Drops N) (work : film.Work)
    (p : Nat → Nat) (s : Finset Nat) : Prop where
  live : ∀ i < N.val, slot drops i ≠ none ↔ slot input i ≠ none ∧ i ∉ s
  volume : ∀ i < N.val, ∀ d, slot drops i = some d → d.volume_nl.val = load input p s i
  count : work.merges.val = s.card

private theorem Tracks.transport {N : Usize} {input before after : Drops N}
    {oldWork newWork : film.Work} {p : Nat → Nat} {s : Finset Nat}
    (h : Tracks input before oldWork p s) (slots : ∀ i, slot after i = slot before i)
    (count : newWork.merges.val = oldWork.merges.val) : Tracks input after newWork p s where
  live i bound := by rw [slots]; exact h.live i bound
  volume i bound d hd := h.volume i bound d ((slots i).symm.trans hd)
  count := count.trans h.count

private theorem planned_live {N : Usize} {input drops : Drops N} {r : U16}
    {work : film.Work} {p : Nat → Nat} {i j : Nat}
    (greedy : Greedy (originalNear input r) N.val p)
    (tracks : Tracks input drops work p (visited N.val p i j))
    (ij : i < j) (jn : j < N.val) (target : p j = i) :
    slot drops i ≠ none ∧ slot drops j ≠ none := by
  have direct := greedy.direct j jn (by omega)
  rw [target] at direct
  have original := originalNear_live direct.2
  refine ⟨(tracks.live i (by omega)).2 ⟨original.1, ?_⟩,
    (tracks.live j jn).2 ⟨original.2, not_yet target⟩⟩
  intro seen
  have earlier := (mem_visited.mp seen).2.1
  omega

private theorem currentNear {N : Usize} {input drops : Drops N} {r : U16}
    {k arrivals moves : U32} {work : film.Work} {l t : Usize} {first second : film.Drop}
    (history : Prefix input r k arrivals moves drops work l t)
    (fa : slot drops l.val = some first) (sa : slot drops t.val = some second) :
    originalNear input r l.val t.val = true ↔ touches first second r := by
  obtain ⟨a, ha, ax, ay⟩ := prefix_refines history _ _ fa
  obtain ⟨b, hb, bx, by_⟩ := prefix_refines history _ _ sa
  simp [originalNear, ha, hb, touches, squaredDistance, ax, ay, bx, by_]

private theorem parent_iff_contact {N : Usize} {input drops : Drops N} {r : U16}
    {k arrivals moves : U32} {work : film.Work} {l t : Usize} {first second : film.Drop} {p : Nat → Nat}
    (history : Prefix input r k arrivals moves drops work l t)
    (greedy : Greedy (originalNear input r) N.val p)
    (tracks : Tracks input drops work p (visited N.val p l.val t.val))
    (jn : t.val < N.val) (fa : slot drops l.val = some first) (sa : slot drops t.val = some second) :
    p t.val = l.val ↔ touches first second r := by
  have ij : l.val < t.val := (prefix_bounds history).ordered
  have in_ : l.val < N.val := by omega
  have freshL := ((tracks.live l.val in_).1 (by simp [fa])).2
  have freshR := ((tracks.live t.val jn).1 (by simp [sa])).2
  have anchor : p l.val = l.val := by
    have le := greedy.earlier _ in_
    by_contra ne
    exact freshL (mem_visited.mpr ⟨in_, by omega, Or.inl (by omega)⟩)
  have later : l.val ≤ p t.val := by
    by_contra! h
    exact freshR (mem_visited.mpr ⟨jn, by omega, Or.inl h⟩)
  rw [← currentNear history fa sa]
  constructor
  · intro target
    have h := (greedy.direct _ jn (by omega)).2
    rwa [target] at h
  · intro edge
    exact Nat.le_antisymm (greedy.least _ _ ij jn anchor edge) later

private theorem track_hit {N : Usize} {input drops : Drops N} {r : U16}
    {k arrivals moves : U32} {work afterWork : film.Work} {l t : Usize} {first second after : film.Drop}
    {p : Nat → Nat} {s : Finset Nat} (history : Prefix input r k arrivals moves drops work l t)
    (h : Tracks input drops work p s) (lb : l.val < N.val) (rb : t.val < N.val)
    (fa : slot drops l.val = some first) (sa : slot drops t.val = some second)
    (target : p t.val = l.val) (fresh : t.val ∉ s)
    (volume : after.volume_nl.val = first.volume_nl.val + second.volume_nl.val)
    (count : afterWork.merges.val = work.merges.val + 1) :
    Tracks input ((drops.set l (some after)).set t none) afterWork p (insert t.val s) := by
  have ij : l.val < t.val := (prefix_bounds history).ordered
  have original := prefix_later_pristine history _ ij _ sa
  have leftLive := (h.live _ lb).1 (by simp [fa])
  constructor
  · intro i ib
    rw [slot_set _ _ _ rb, slot_set _ _ _ lb]
    by_cases right : i = t.val
    · simp [right]
    · by_cases left : i = l.val
      · simp [left, Nat.ne_of_lt ij, leftLive.1, leftLive.2]
      · simp [right, left, h.live i ib]
  · intro i ib d hd
    rw [slot_set _ _ _ rb, slot_set _ _ _ lb] at hd
    by_cases right : i = t.val
    · simp [right] at hd
    · rw [if_neg right] at hd
      by_cases left : i = l.val
      · subst i
        rw [if_pos rfl] at hd
        cases Option.some.inj hd
        rw [load_insert input target (Nat.ne_of_lt ij) fresh, original, volume, h.volume _ lb _ fa]
        rfl
      · rw [if_neg left] at hd
        rw [load_other input (by omega : p t.val ≠ i)]
        exact h.volume _ ib _ hd
  · rw [count, h.count, Finset.card_insert_of_notMem fresh]

private theorem prefix_tracks {N : Usize} {input drops : Drops N} {r : U16}
    {k arrivals moves : U32} {work : film.Work} {l t : Usize} {p : Nat → Nat}
    (greedy : Greedy (originalNear input r) N.val p)
    (history : Prefix input r k arrivals moves drops work l t) :
    Tracks input drops work p (visited N.val p l.val t.val) := by
  induction history with
  | initial =>
    change Tracks input input (initialWork arrivals moves) p (visited N.val p 0 1)
    rw [visited_initial]
    constructor
    · simp
    · intro i _ d hd
      simp [load, members, hd, amount]
    · rfl
  | @skip drops work l t next history _ rb absent advance ih =>
    have ij : l.val < t.val := (prefix_bounds history).ordered
    have no : p t.val ≠ l.val := by
      intro eq
      have both := planned_live greedy ih ij rb eq
      exact absent.elim both.1 both.2
    rw [advance, visited_miss no]
    exact ih
  | @row _ _ l t nl nt _ _ done_ advance restart ih =>
    rw [restart, advance, visited_row done_]
    exact ih
  | @pair before work l t next first second result history lb rb fa sa success advance ih =>
    have ij : l.val < t.val := (prefix_bounds history).ordered
    have paired := parent_iff_contact history greedy ih rb fa sa
    rw [advance]
    rcases success with miss | hit
    · obtain ⟨away, a, b, step⟩ := miss
      rw [visited_miss (fun eq => away (paired.mp eq)), a, b]
      apply ih.transport _ (by simpa using step.merges)
      intro i
      rw [slot_set _ _ _ rb, slot_set _ _ _ lb]
      split_ifs with h1 h2
      · simpa [h1] using sa.symm
      · simpa [h2] using fa.symm
      · rfl
    · obtain ⟨contact, _, removed, _, _, vol, _, step⟩ := hit
      have target := paired.mpr contact
      rw [visited_hit ij rb target, removed]
      exact track_hit history ih lb rb fa sa target (not_yet target) vol step.merges

/-- The completed parent of each physical input rank at this fixed query radius. -/
def parent {N : Usize} (input : Drops N) (r : U16) : Nat → Nat :=
  greedyParents (originalNear input r) N.val

/-- All completed survivor loads fit the native checked-addition word. -/
def SurvivorLoadsFit {N : Usize} (input : Drops N) (r : U16) : Prop :=
  let p := parent input r
  ∀ i < N.val, slot input i ≠ none → p i = i →
    load input p (deletions N.val p) i ≤ U32.max

/-- The successful captured slots are exactly the occupied roots. Their native payloads
are the sums over their original, directly assigned members. -/
theorem successful_projection {N : Usize} {input : Drops N} {r : U16}
    {k arrivals moves : U32} {value : Value N}
    (success : Successful input r k arrivals moves value) :
    let p := parent input r
    let removed := deletions N.val p
    value.2.merges.val = removed.card ∧
    (∀ i < N.val, slot value.1 i ≠ none ↔ slot input i ≠ none ∧ p i = i) ∧
    (∀ i < N.val, ∀ d, slot value.1 i = some d → d.volume_nl.val = load input p removed i) := by
  let p := parent input r
  have greedy : Greedy (originalNear input r) N.val p := greedyParents_spec ..
  obtain ⟨l, t, history, finished⟩ := success
  have tracks := prefix_tracks greedy history
  rw [visited_finished finished] at tracks
  refine ⟨tracks.count, ?_, tracks.volume⟩
  intro i hi
  change slot value.1 i ≠ none ↔ slot input i ≠ none ∧ p i = i
  rw [tracks.live _ hi]
  have earlier := greedy.earlier _ hi
  have self : i ∉ deletions N.val p ↔ p i = i := by
    simp only [deletions, Finset.mem_filter, Finset.mem_range, hi, true_and]
    omega
  rw [self]

private theorem proposal_eq {N : Usize} {input drops : Drops N} {r : U16}
    {k arrivals moves : U32} {work : film.Work} {l t : Usize} {first second : film.Drop}
    {p : Nat → Nat} (history : Prefix input r k arrivals moves drops work l t)
    (tracks : Tracks input drops work p (visited N.val p l.val t.val))
    (lb : l.val < N.val) (fa : slot drops l.val = some first) (sa : slot drops t.val = some second)
    (target : p t.val = l.val) :
    first.volume_nl.val + second.volume_nl.val =
      load input p (insert t.val (visited N.val p l.val t.val)) l.val := by
  have ij : l.val < t.val := (prefix_bounds history).ordered
  rw [load_insert input target (Nat.ne_of_lt ij) (not_yet target),
    prefix_later_pristine history _ ij _ sa, tracks.volume _ lb _ fa]
  rfl

private theorem refusal_violates_completion {N : Usize} {input : Drops N} {r : U16}
    {k arrivals moves : U32} {refusal : film.Refusal}
    (failure : Refused input r k arrivals moves refusal) :
    ¬ ((deletions N.val (parent input r)).card ≤ k.val ∧ SurvivorLoadsFit input r) := by
  rintro ⟨budget, fit⟩
  let p := parent input r
  have greedy : Greedy (originalNear input r) N.val p := greedyParents_spec ..
  obtain ⟨drops, work, l, t, first, second, history, lb, rb, fa, sa, fail⟩ := failure
  have tracks := prefix_tracks greedy history
  have ij : l.val < t.val := (prefix_bounds history).ordered
  have contact : touches first second r := fail.elim (·.1) (·.1)
  have target := (parent_iff_contact history greedy tracks rb fa sa).mpr contact
  have del : t.val ∈ deletions N.val p := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr rb, by omega⟩
  have sub : insert t.val (visited N.val p l.val t.val) ⊆ deletions N.val p :=
    Finset.insert_subset del (Finset.filter_subset ..)
  rcases fail with exhausted | overflow
  · have le := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem (not_yet target), ← tracks.count, exhausted.2.1] at le
    exact (Nat.not_succ_le_self _) (le.trans budget)
  · have direct := greedy.direct _ rb (by omega : p t.val < t.val)
    rw [target] at direct
    have bounded := fit l.val lb (originalNear_live direct.2).1 direct.1
    have fits := (load_mono input sub l.val).trans bounded
    rw [← proposal_eq history tracks lb fa sa target] at fits
    exact (Nat.not_lt_of_ge fits) overflow.2.2.1

/-- Boolean factorization of the captured evaluator. The completed graph determines
acceptance by its deletion count and its survivor loads. Work fields and refusal
reasons are observed at the actual stopping comparison. -/
theorem evaluate_accepts_iff {N : Usize} (input : Drops N) (r : U16) (k arrivals moves : U32)
    (bounded : N.val ≤ 64) :
    (∃ value, film.coalescence.evaluate input r k arrivals moves = Result.ok (.Ok value)) ↔
      (deletions N.val (parent input r)).card ≤ k.val ∧ SurvivorLoadsFit input r := by
  constructor
  · rintro ⟨value, actual⟩
    have success : Successful input r k arrivals moves value :=
      (evaluate_return_iff input r k arrivals moves bounded _).mp actual
    obtain ⟨count, live, volumes⟩ := successful_projection success
    obtain ⟨l, t, history, _⟩ := success
    refine ⟨count ▸ (prefix_bounds history).merges_le, ?_⟩
    intro i hi occupied root
    have here := (live i hi).2 ⟨occupied, root⟩
    cases hd : slot value.1 i with
    | none => exact (here hd).elim
    | some d =>
      rw [← volumes i hi d hd]
      scalar_tac
  · intro valid
    obtain ⟨outcome, actual, specification⟩ := evaluate_spec input r k arrivals moves bounded
    cases outcome with
    | Ok value => exact ⟨value, actual⟩
    | Err refusal => exact (refusal_violates_completion specification valid).elim

/-- A radius-independent sufficient admission: each collection of at most one more
original slot than the allowance fits the checked word. Holes contribute zero. -/
def SubsetAdmission {N : Usize} (input : Drops N) (k : U32) : Prop :=
  ∀ s : Finset Nat, s ⊆ Finset.range N.val → s.card ≤ k.val + 1 →
    ∑ j ∈ s, amount (slot input j) ≤ U32.max

private theorem members_subset {n i : Nat} {p : Nat → Nat} {s : Finset Nat} (hi : i < n)
    (h : s ⊆ Finset.range n) : members p s i ⊆ Finset.range n :=
  Finset.insert_subset (Finset.mem_range.mpr hi) ((Finset.filter_subset ..).trans h)

private theorem members_card {p : Nat → Nat} {s : Finset Nat} (i : Nat) :
    (members p s i).card ≤ s.card + 1 :=
  (Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_filter_le ..) 1)

/-- The sum tested at every chargeable contact is backed by at most `k+1`
distinct original physical slots, including the child in the pending comparison. -/
theorem charged_proposal_subset {N : Usize} {input drops : Drops N} {r : U16}
    {k arrivals moves : U32} {work : film.Work} {l t : Usize} {first second : film.Drop}
    (history : Prefix input r k arrivals moves drops work l t)
    (rb : t.val < N.val) (fa : slot drops l.val = some first) (sa : slot drops t.val = some second)
    (contact : touches first second r) (credit : work.merges.val < k.val) :
    ∃ s : Finset Nat, s ⊆ Finset.range N.val ∧ s.card ≤ k.val + 1 ∧
      first.volume_nl.val + second.volume_nl.val = ∑ j ∈ s, amount (slot input j) := by
  let p := parent input r
  have greedy : Greedy (originalNear input r) N.val p := greedyParents_spec ..
  have tracks := prefix_tracks greedy history
  have ij : l.val < t.val := (prefix_bounds history).ordered
  have target := (parent_iff_contact history greedy tracks rb fa sa).mpr contact
  let s := insert t.val (visited N.val p l.val t.val)
  have sub : s ⊆ Finset.range N.val := Finset.insert_subset (Finset.mem_range.mpr rb)
    ((Finset.filter_subset ..).trans (Finset.filter_subset ..))
  have count : s.card ≤ k.val := by
    dsimp only [s]
    rw [Finset.card_insert_of_notMem (not_yet target), ← tracks.count]
    omega
  exact ⟨members p s l.val, members_subset (by omega) sub,
    (members_card l.val).trans (Nat.add_le_add_right count 1),
    proposal_eq history tracks (by omega) fa sa target⟩

/-- The admission rules out overflow throughout captured evaluation, including
prefixes of queries which ultimately exhaust their allowance. -/
theorem charged_proposal_fits {N : Usize} {input drops : Drops N} {r : U16}
    {k arrivals moves : U32} {work : film.Work} {l t : Usize} {first second : film.Drop}
    (admitted : SubsetAdmission input k)
    (history : Prefix input r k arrivals moves drops work l t)
    (rb : t.val < N.val) (fa : slot drops l.val = some first) (sa : slot drops t.val = some second)
    (contact : touches first second r) (credit : work.merges.val < k.val) :
    first.volume_nl.val + second.volume_nl.val ≤ U32.max := by
  obtain ⟨s, sub, size, total⟩ := charged_proposal_subset history rb fa sa contact credit
  exact total ▸ admitted s sub size

theorem evaluate_refusal_reason_of_admission {N : Usize} {input : Drops N} {r : U16}
    {k arrivals moves : U32} {failure : film.Refusal} (bounded : N.val ≤ 64)
    (admitted : SubsetAdmission input k)
    (actual : film.coalescence.evaluate input r k arrivals moves = Result.ok (.Err failure)) :
    failure.reason = .Merges := by
  have refused : Refused input r k arrivals moves failure :=
    (evaluate_return_iff input r k arrivals moves bounded _).mp actual
  obtain ⟨drops, work, l, t, first, second, history, _, rb, fa, sa, merge | overflow⟩ := refused
  · exact merge.2.2.1
  · have fits := charged_proposal_fits admitted history rb fa sa overflow.1 overflow.2.1
    exact (Nat.not_lt_of_ge fits overflow.2.2.1).elim

/-- With the all-subsets admission, only the completed deletion count limits Boolean
acceptance, at every native radius. -/
theorem evaluate_accepts_iff_of_admission {N : Usize} (input : Drops N) (r : U16) (k arrivals moves : U32)
    (bounded : N.val ≤ 64) (admitted : SubsetAdmission input k) :
    (∃ value, film.coalescence.evaluate input r k arrivals moves = Result.ok (.Ok value)) ↔
      (deletions N.val (parent input r)).card ≤ k.val := by
  rw [evaluate_accepts_iff input r k arrivals moves bounded]
  refine ⟨And.left, fun budget => ⟨budget, ?_⟩⟩
  intro i hi _ _
  exact admitted _ (members_subset hi (Finset.filter_subset ..))
    ((members_card i).trans (Nat.add_le_add_right budget 1))

open Navier.Film.CoalescenceOrder

private structure RowsAgree (p : Nat → Nat) (order : List Nat) (pass : Pass Nat) : Prop where
  rows : ∀ g ∈ pass.groups, g.anchor ∈ order ∧ p g.anchor = g.anchor ∧
    ∀ j, j ∈ g.members ↔ j ∈ order ∧ p j = g.anchor
  merges : pass.merges = (order.filter fun j => decide (p j < j)).length

/-- Row-first removal agrees with earliest-survivor assignment on a sorted list
closed under the completed parent. -/
private theorem scan_agrees {near : Nat → Nat → Bool} {n : Nat} {p : Nat → Nat}
    (greedy : Greedy near n p) (order : List Nat)
    (ordered : order.Pairwise (· < ·)) (bound : ∀ j ∈ order, j < n)
    (closed : ∀ j ∈ order, p j ∈ order) : RowsAgree p order (scan near order) := by
  cases order with
  | nil =>
    rw [scan]
    exact ⟨by simp, rfl⟩
  | cons a tail =>
    have sorted := List.pairwise_cons.mp ordered
    have after (j) (hj : j ∈ tail) : a < j := sorted.1 j hj
    have ge {j} (hj : j ∈ a :: tail) : a ≤ j := by
      rcases List.mem_cons.mp hj with rfl | h
      · exact le_rfl
      · exact le_of_lt (after _ h)
    have aroot : p a = a := Nat.le_antisymm (greedy.earlier _ (bound _ List.mem_cons_self))
      (ge (closed _ List.mem_cons_self))
    have assigned {j} (hj : j ∈ tail) : near a j = true ↔ p j = a := by
      have mem := List.mem_cons_of_mem a hj
      have aj := after _ hj
      constructor
      · intro edge
        exact Nat.le_antisymm (greedy.least _ _ aj (bound _ mem) aroot edge) (ge (closed _ mem))
      · intro h
        have edge := (greedy.direct _ (bound _ mem) (by omega)).2
        rwa [h] at edge
    let rest := tail.filter (fun j => !(near a j))
    have inRest {j} : j ∈ rest ↔ j ∈ tail ∧ near a j = false := by simp [rest]
    have restBound j (hj : j ∈ rest) := bound j (List.mem_cons_of_mem a (inRest.mp hj).1)
    have restClosed j (hj : j ∈ rest) : p j ∈ rest := by
      obtain ⟨inTail, miss⟩ := inRest.mp hj
      have h := List.mem_cons_of_mem a inTail
      have ne : p j ≠ a := fun eq => Bool.noConfusion (miss.symm.trans ((assigned inTail).mpr eq))
      have parentTail := (List.mem_cons.mp (closed j h)).resolve_left ne
      have fixed : p (p j) = p j := by
        rcases (greedy.earlier _ (bound _ h)).lt_or_eq with earlier | same
        · exact (greedy.direct _ (bound _ h) earlier).1
        · rw [same]
          exact same
      refine inRest.mpr ⟨parentTail, ?_⟩
      cases contact : near a (p j) with
      | false => rfl
      | true => exact (ne (fixed.symm.trans ((assigned parentTail).mp contact))).elim
    have later := scan_agrees greedy rest (sorted.2.filter _) restBound restClosed
    rw [scan]
    constructor
    · intro g hg
      rcases List.mem_cons.mp hg with eq | hg
      · subst g
        refine ⟨List.mem_cons_self, aroot, ?_⟩
        intro j
        simp only [Group.members, List.mem_cons, List.mem_filter]
        by_cases eq : j = a
        · simp [eq, aroot]
        · simp only [eq, false_or]
          constructor
          · exact fun ⟨idx, edge⟩ => ⟨idx, (assigned idx).mp edge⟩
          · exact fun ⟨idx, parentEq⟩ => ⟨idx, (assigned idx).mpr parentEq⟩
      · obtain ⟨atRoot, fixed, row⟩ := later.rows g hg
        have atTail := (inRest.mp atRoot).1
        have ag := after _ atTail
        refine ⟨List.mem_cons_of_mem a atTail, fixed, ?_⟩
        intro j
        rw [row]
        constructor
        · exact fun ⟨hj, eq⟩ => ⟨List.mem_cons_of_mem a (inRest.mp hj).1, eq⟩
        · rintro ⟨hj, eq⟩
          have jt : j ∈ tail := (List.mem_cons.mp hj).resolve_left (by
            intro ja
            rw [ja, aroot] at eq
            omega)
          refine ⟨inRest.mpr ⟨jt, ?_⟩, eq⟩
          cases edge : near a j with
          | false => rfl
          | true => have eq' := (assigned jt).mp edge; omega
    · let erased := fun j => decide (p j < j)
      let hits := tail.filter (near a)
      have hitsErased : hits.filter erased = hits := List.filter_eq_self.mpr (by
        intro j hj
        obtain ⟨ht, edge⟩ := List.mem_filter.mp hj
        exact decide_eq_true (by rw [(assigned ht).mp edge]; exact after _ ht))
      have parts : (hits ++ rest).Perm tail := List.filter_append_perm _ _
      have sizes := (parts.filter erased).length_eq
      rw [List.filter_append, List.length_append, hitsErased] at sizes
      change hits.length + (scan near rest).merges = ((a :: tail).filter erased).length
      rw [later.merges]
      simpa [erased, aroot] using sizes
termination_by order.length
decreasing_by
  subst order
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- The input order of occupied physical positions. Holes leave the indices of all
remaining drops unchanged. -/
def occupiedOrder {N : Usize} (input : Drops N) : List Nat :=
  (List.range N.val).filter fun i => (slot input i).isSome

private theorem mem_occupiedOrder {N : Usize} {input : Drops N} {i : Nat} :
    i ∈ occupiedOrder input ↔ i < N.val ∧ slot input i ≠ none := by
  simp [occupiedOrder, Option.isSome_iff_ne_none]

private theorem occupied_sorted {N : Usize} (input : Drops N) : (occupiedOrder input).Pairwise (· < ·) :=
  (List.pairwise_lt_range (n := N.val)).filter _

private theorem occupied_agrees {N : Usize} (input : Drops N) (r : U16) :
    RowsAgree (parent input r) (occupiedOrder input) (scan (originalNear input r) (occupiedOrder input)) := by
  have greedy : Greedy (originalNear input r) N.val (parent input r) := greedyParents_spec ..
  apply scan_agrees greedy _ (occupied_sorted input) (fun _ h => (mem_occupiedOrder.mp h).1)
  intro j hj
  obtain ⟨bound, _⟩ := mem_occupiedOrder.mp hj
  rcases (greedy.earlier _ bound).lt_or_eq with earlier | fixed
  · exact mem_occupiedOrder.mpr
      ⟨Nat.lt_trans earlier bound, (originalNear_live (greedy.direct _ bound earlier).2).1⟩
  · simpa [fixed] using hj

/-- The groups of the existing row-first scan are exactly the fibres of the
arrival-order parent on occupied physical positions. -/
theorem scan_groups_eq_parent_fibres {N : Usize} (input : Drops N) (r : U16) :
    ∀ g ∈ (scan (originalNear input r) (occupiedOrder input)).groups,
      g.anchor ∈ occupiedOrder input ∧ parent input r g.anchor = g.anchor ∧
      ∀ j, j ∈ g.members ↔ j ∈ occupiedOrder input ∧ parent input r j = g.anchor :=
  (occupied_agrees input r).rows

private theorem mem_deletions_occupied {N : Usize} {input : Drops N} {r : U16} {j : Nat}
    (h : j ∈ deletions N.val (parent input r)) : j ∈ occupiedOrder input := by
  obtain ⟨hr, earlier⟩ := Finset.mem_filter.mp h
  have bound := Finset.mem_range.mp hr
  have direct := (greedyParents_spec (originalNear input r) N.val).direct j bound earlier
  exact mem_occupiedOrder.mpr ⟨bound, (originalNear_live direct.2).2⟩

theorem scan_merges_eq_deletions {N : Usize} (input : Drops N) (r : U16) :
    (scan (originalNear input r) (occupiedOrder input)).merges = (deletions N.val (parent input r)).card := by
  let p := parent input r
  let erased := (occupiedOrder input).filter fun j => decide (p j < j)
  have setEq : erased.toFinset = deletions N.val p := by
    ext j
    simp only [erased, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, deletions,
      Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun ⟨h, lt⟩ => ⟨(mem_occupiedOrder.mp h).1, lt⟩
    · intro h
      exact ⟨mem_deletions_occupied (r := r) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.1, h.2⟩), h.2⟩
  have nd : erased.Nodup := (List.nodup_range.filter _).filter _
  rw [(occupied_agrees input r).merges, ← setEq, List.toFinset_card_of_nodup nd]

/-- Original sums computed by the existing row-first graph scan equal the completed
loads used by the captured-prefix invariant. -/
theorem scan_group_load {N : Usize} (input : Drops N) (r : U16) (g : Navier.Film.CoalescenceOrder.Group Nat)
    (hg : g ∈ (scan (originalNear input r) (occupiedOrder input)).groups) :
    load input (parent input r) (deletions N.val (parent input r)) g.anchor =
      (g.members.map fun j => amount (slot input j)).sum := by
  let p := parent input r
  have greedy : Greedy (originalNear input r) N.val p := greedyParents_spec ..
  obtain ⟨anchorAt, fixed, fibre⟩ := scan_groups_eq_parent_fibres input r g hg
  have eqset : members p (deletions N.val p) g.anchor = g.members.toFinset := by
    ext j
    simp only [members, Finset.mem_insert, Finset.mem_filter, List.mem_toFinset, fibre]
    constructor
    · rintro (rfl | ⟨deleted, owner⟩)
      · exact ⟨anchorAt, fixed⟩
      · exact ⟨mem_deletions_occupied deleted, owner⟩
    · rintro ⟨present, owner⟩
      by_cases eq : j = g.anchor
      · exact Or.inl eq
      · have bound := (mem_occupiedOrder.mp present).1
        have le := greedy.earlier _ bound
        refine Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr bound, ?_⟩, owner⟩
        change p j = g.anchor at owner
        omega
  have part := partition (originalNear input r) (occupiedOrder input) (List.nodup_range.filter _)
  have distinct := (List.nodup_flatMap.mp part.2).1 g hg
  change (∑ j ∈ members p (deletions N.val p) g.anchor, amount (slot input j)) = _
  rw [eqset, List.sum_toFinset _ distinct]

/-- Native Boolean acceptance, expressed solely using the pre-existing graph scan on
the occupied original ranks and the checked capacity of each group. -/
theorem evaluate_accepts_iff_scan {N : Usize} (input : Drops N) (r : U16) (k arrivals moves : U32)
    (bounded : N.val ≤ 64) :
    (∃ value, film.coalescence.evaluate input r k arrivals moves = Result.ok (.Ok value)) ↔
      let pass := scan (originalNear input r) (occupiedOrder input)
      pass.merges ≤ k.val ∧ ∀ g ∈ pass.groups, (g.members.map fun j => amount (slot input j)).sum ≤ U32.max := by
  rw [evaluate_accepts_iff input r k arrivals moves bounded]
  dsimp only
  rw [scan_merges_eq_deletions]
  apply and_congr_right
  intro _
  constructor
  · intro fits g hg
    obtain ⟨atAnchor, fixed, _⟩ := scan_groups_eq_parent_fibres input r g hg
    obtain ⟨bound, occupied⟩ := mem_occupiedOrder.mp atAnchor
    rw [← scan_group_load input r g hg]
    exact fits _ bound occupied fixed
  · intro fits i hi occupied fixed
    have present : i ∈ occupiedOrder input := mem_occupiedOrder.mpr ⟨hi, occupied⟩
    have part := partition (originalNear input r) (occupiedOrder input) (List.nodup_range.filter _)
    obtain ⟨g, hg, inGroup⟩ := List.mem_flatMap.mp (part.1.mem_iff.mpr present)
    have same : i = g.anchor := fixed.symm.trans (((scan_groups_eq_parent_fibres input r g hg).2.2 i).mp inGroup).2
    rw [same, scan_group_load input r g hg]
    exact fits g hg

private theorem take_succ_sum_le (a : Nat) (xs : List Nat) (n : Nat)
    (upper : ∀ x ∈ xs, x ≤ a) : (xs.take (n+1)).sum ≤ a + (xs.take n).sum := by
  induction xs generalizing n with
  | nil => simp
  | cons b xs ih =>
    cases n with
    | zero => simpa using upper b List.mem_cons_self
    | succ n =>
      have h := ih n (fun x hx => upper x (List.mem_cons_of_mem b hx))
      simp only [List.take_succ_cons, List.sum_cons]
      omega

private theorem sublist_sum_le_largest {xs ys : List Nat} (sub : xs.Sublist ys)
    (sorted : ys.Pairwise (· ≥ ·)) : xs.sum ≤ (ys.take xs.length).sum := by
  induction sub with
  | slnil => simp
  | @cons xs ys a _ ih =>
    obtain ⟨upper, ordered⟩ := List.pairwise_cons.mp sorted
    have prev := ih ordered
    cases size : xs.length with
    | zero => simpa [size] using prev
    | succ n =>
      rw [size] at prev
      exact prev.trans (take_succ_sum_le a ys n upper)
  | cons_cons a _ ih =>
    simpa using Nat.add_le_add_left (ih (List.pairwise_cons.mp sorted).2) a

private def byVolume {N : Usize} (input : Drops N) : List Nat :=
  (List.range N.val).mergeSort fun a b => amount (slot input b) ≤ amount (slot input a)

/-- Sum of the largest `count` original payloads, taking the full array when shorter.
Sorting physical indices allows tied payloads and holes. -/
def largestOriginalSum {N : Usize} (input : Drops N) (count : Nat) : Nat :=
  (((byVolume input).take count).map fun i => amount (slot input i)).sum

/-- A single sorted-prefix test is equivalent to the all-subsets admission used at
each charged comparison. -/
theorem subsetAdmission_iff_largestOriginalSum {N : Usize} (input : Drops N) (k : U32) :
    SubsetAdmission input k ↔ largestOriginalSum input (k.val + 1) ≤ U32.max := by
  let w := fun i => amount (slot input i)
  let order := byVolume input
  have perm : order.Perm (List.range N.val) := List.mergeSort_perm _ _
  have nd : order.Nodup := perm.nodup_iff.mpr List.nodup_range
  have mem {j} : j ∈ order ↔ j < N.val := perm.mem_iff.trans List.mem_range
  constructor
  · intro admitted
    let top := order.take (k.val + 1)
    have topNd : top.Nodup := nd.take
    have contained : top.toFinset ⊆ Finset.range N.val := by
      intro j hj
      exact Finset.mem_range.mpr (mem.mp ((List.take_subset _ _ ) (List.mem_toFinset.mp hj)))
    have size : top.toFinset.card ≤ k.val + 1 := by
      rw [List.toFinset_card_of_nodup topNd]
      exact List.length_take_le _ _
    have fits := admitted top.toFinset contained size
    rwa [List.sum_toFinset _ topNd] at fits
  · intro topFits s sub size
    let sel := order.filter fun i => decide (i ∈ s)
    have represented : sel.toFinset = s := by
      ext i
      simp only [sel, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun hi => ⟨mem.mpr (Finset.mem_range.mp (sub hi)), hi⟩⟩
    have sorted : (order.map w).Pairwise (· ≥ ·) := by
      apply List.pairwise_map.mpr
      have h := List.pairwise_mergeSort (le := fun a b => decide (w b ≤ w a))
        (by simp; omega) (by simp; omega) (List.range N.val)
      simpa [order, byVolume, w] using h
    have filtered : (sel.map w).Sublist (order.map w) := List.filter_sublist.map w
    have len := List.toFinset_card_of_nodup (nd.filter (fun i => decide (i ∈ s)))
    change sel.toFinset.card = sel.length at len
    rw [represented] at len
    have enough : (sel.map w).length ≤ k.val + 1 := by simpa [← len] using size
    have sumBound := (sublist_sum_le_largest filtered sorted).trans
      ((List.take_sublist_take_left (l := order.map w) enough).sum_le_sum (fun _ _ => Nat.zero_le _))
    change ((order.take (k.val + 1)).map w).sum ≤ U32.max at topFits
    rw [List.map_take] at topFits
    rw [← represented, List.sum_toFinset _ (nd.filter _)]
    exact sumBound.trans topFits

namespace Controls

private def drop (x : U16) (w : U32) : film.Drop := ⟨x, 0#u16, w, 0#u64⟩

private def path : Drops 4#usize :=
  ⟨[none, some (drop 0#u16 4294967294#u32), some (drop 1#u16 1#u32),
      some (drop 2#u16 1#u32)], by decide⟩

/-- At distance one the middle drop is absorbed and cannot pass its neighbour to the
first row. The first survivor reaches exactly the word limit. The physical hole stays
in position zero. -/
theorem path_boundary :
    (scan (originalNear path 1#u16) (occupiedOrder path)).groups.map Group.members = [[1, 2], [3]] ∧
    (∃ value, film.coalescence.evaluate path 1#u16 1#u32 0#u32 0#u32 = Result.ok (.Ok value)) := by
  refine ⟨by decide +kernel, (evaluate_accepts_iff_scan path 1#u16 1#u32 0#u32 0#u32 (by decide)).2 ?_⟩
  dsimp only
  rw [U32.max_eq]
  decide +kernel

/-- The longer radius adds one direct child. Two credits cover both assignments,
while the proposed load exceeds the word maximum by one. -/
theorem path_overflow :
    (scan (originalNear path 2#u16) (occupiedOrder path)).merges = 2 ∧
    ¬ (∃ value, film.coalescence.evaluate path 2#u16 2#u32 0#u32 0#u32 = Result.ok (.Ok value)) := by
  refine ⟨by decide +kernel, fun accepted => ?_⟩
  have fits := ((evaluate_accepts_iff_scan path 2#u16 2#u32 0#u32 0#u32 (by decide)).1 accepted).2
  have fails : ¬ (∀ g ∈ (scan (originalNear path 2#u16) (occupiedOrder path)).groups,
      (g.members.map fun j => amount (slot path j)).sum ≤ U32.max) := by
    rw [U32.max_eq]
    decide +kernel
  exact fails fits

/-- The global admission holds for one credit on this path, even though its
total original volume exceeds the word maximum. A second credit exposes the
overflowing three-site proposal at the longer radius. -/
theorem path_admission :
    SubsetAdmission path 1#u32 ∧ ¬ SubsetAdmission path 2#u32 := by
  rw [subsetAdmission_iff_largestOriginalSum, subsetAdmission_iff_largestOriginalSum, U32.max_eq]
  have ordered : byVolume path = [1, 2, 3, 0] := by
    change ([0, 1, 2, 3] : List Nat).mergeSort _ = _
    simp [List.mergeSort, List.MergeSort.Internal.splitInTwo, List.splitAt_eq,
      path, drop, amount, slot]
  simp only [largestOriginalSum, ordered]
  decide +kernel

end Controls
end Navier.SourceProofs.Film.CheckedCompletion

/-- info: 'Navier.SourceProofs.Film.CheckedCompletion.prefix_later_pristine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.CheckedCompletion.prefix_later_pristine

/-- info: 'Navier.SourceProofs.Film.CheckedCompletion.successful_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.CheckedCompletion.successful_projection

/-- info: 'Navier.SourceProofs.Film.CheckedCompletion.evaluate_accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.CheckedCompletion.evaluate_accepts_iff

/-- info: 'Navier.SourceProofs.Film.CheckedCompletion.charged_proposal_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.CheckedCompletion.charged_proposal_subset

/-- info: 'Navier.SourceProofs.Film.CheckedCompletion.charged_proposal_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.CheckedCompletion.charged_proposal_fits

/-- info: 'Navier.SourceProofs.Film.CheckedCompletion.evaluate_refusal_reason_of_admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.CheckedCompletion.evaluate_refusal_reason_of_admission

/-- info: 'Navier.SourceProofs.Film.CheckedCompletion.evaluate_accepts_iff_of_admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.CheckedCompletion.evaluate_accepts_iff_of_admission

/-- info: 'Navier.SourceProofs.Film.CheckedCompletion.scan_groups_eq_parent_fibres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.CheckedCompletion.scan_groups_eq_parent_fibres

/-- info: 'Navier.SourceProofs.Film.CheckedCompletion.scan_merges_eq_deletions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.CheckedCompletion.scan_merges_eq_deletions

/-- info: 'Navier.SourceProofs.Film.CheckedCompletion.scan_group_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.CheckedCompletion.scan_group_load

/-- info: 'Navier.SourceProofs.Film.CheckedCompletion.evaluate_accepts_iff_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.CheckedCompletion.evaluate_accepts_iff_scan

/-- info: 'Navier.SourceProofs.Film.CheckedCompletion.subsetAdmission_iff_largestOriginalSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.CheckedCompletion.subsetAdmission_iff_largestOriginalSum

/-- info: 'Navier.SourceProofs.Film.CheckedCompletion.Controls.path_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.CheckedCompletion.Controls.path_boundary

/-- info: 'Navier.SourceProofs.Film.CheckedCompletion.Controls.path_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.CheckedCompletion.Controls.path_overflow

/-- info: 'Navier.SourceProofs.Film.CheckedCompletion.Controls.path_admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Film.CheckedCompletion.Controls.path_admission
