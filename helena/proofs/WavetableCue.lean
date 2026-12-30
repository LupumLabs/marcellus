import Std

set_option autoImplicit false

/-!
# Navier wavetable cue

A renderer supplies complete PCM cells with already-computed finite signed
velocity means. Rational values preserve the order of finite binary64 readings.
The model covers sequential observations, ownership and integer clocks.
Rust refinement, floating-point summation, physical crossings and real-time
deadlines are outside its scope.
-/

namespace Helena.WavetableCue

def samplesPerCell : Nat := 48_000 / 250
def pulseCells : Nat := 20
def clipCells : Nat := 4 * 250

structure Window where
  first : Nat
  past : Nat
  threshold : Rat
  afterStroke : pulseCells ≤ first
  nonempty : first < past
  fits : past + pulseCells ≤ clipCells

/-- The binary64 literal `0.017` has bits `0x3f916872b020c49c`. -/
def referenceWindow : Window where
  first := 100
  past := 200
  threshold := { num := 1_224_979_098_644_775, den := 2^56 }
  afterStroke := by decide
  nonempty := by decide
  fits := by decide

/-- A sample can carry both pickups. The reading belongs to this completed block. -/
structure Block (Sample : Type) where
  pcm : Vector Sample samplesPerCell
  signedMean : Rat

inductive Branch | restrike | release
  deriving DecidableEq

structure Decision where
  cell : Nat
  signedMean : Rat
  branch : Branch
  deriving DecidableEq

def Decision.nextCell (d : Decision) : Nat := d.cell + 1

def pulseAt : Option Decision → Nat → Option (Fin pulseCells)
  | some d, k =>
    if h : d.branch = .restrike ∧ d.nextCell ≤ k ∧ k < d.nextCell + pulseCells then
      some ⟨k - d.nextCell, Nat.sub_lt_left_of_lt_add h.2.1 h.2.2⟩
    else none
  | none, _ => none

/-- The entire applied pulse history is available to a stateful response at cell `k`. -/
abbrev Renderer (Sample : Type) :=
  (k : Nat) → (Fin (k + 1) → Option (Fin pulseCells)) → Block Sample

variable {α : Type}

def renderCell (render : Renderer α) (k : Nat) (d : Option Decision) : Block α :=
  render k (fun i => pulseAt d i)

/-- The next cell index is also the exact number of finalized blocks. -/
structure Owner (Sample : Type) (next : Nat) where
  blocks : Vector (Block Sample) next
  decision : Option Decision

private def observe (w : Window) (k : Nat) (block : Block α) : Option Decision :=
  let value := block.signedMean
  if w.first ≤ k ∧ k < w.past then
    if w.threshold ≤ value then some ⟨k, value, .restrike⟩
    else if k + 1 = w.past then some ⟨k, value, .release⟩ else none
  else none

/-- Render the whole cell using the old cue, then append it and publish its observation atomically. -/
def commit (w : Window) (render : Renderer α) {k : Nat} (s : Owner α k) : Owner α (k + 1) :=
  let block := renderCell render k s.decision
  ⟨s.blocks.push block, s.decision.orElse fun _ => observe w k block⟩

def run (w : Window) (render : Renderer α) : (n : Nat) → Owner α n
  | 0 => ⟨#v[], none⟩
  | n + 1 => commit w render (run w render n)

/-- Before the selected cell every sample matches the original stroke and every eligible reading misses. -/
def Earlier (w : Window) (render : Renderer α) {n : Nat} (blocks : Vector (Block α) n)
    (stop : Nat) : Prop :=
  ∀ i (stored : i < n), i < stop →
    blocks[i] = renderCell render i none ∧
    (w.first ≤ i → (renderCell render i none).signedMean < w.threshold)

def Selection (w : Window) (render : Renderer α) {n : Nat} (s : Owner α n) : Prop :=
  match s.decision with
  | none => n < w.past ∧ Earlier w render s.blocks n
  | some d => ∃ stored : d.cell < n,
    w.first ≤ d.cell ∧ d.cell < w.past ∧ d.nextCell + pulseCells ≤ clipCells ∧
    Earlier w render s.blocks d.cell ∧ s.blocks[d.cell] = renderCell render d.cell none ∧
    d.signedMean = (renderCell render d.cell none).signedMean ∧
    match d.branch with
    | .restrike => w.threshold ≤ d.signedMean
    | .release => d.nextCell = w.past ∧ d.signedMean < w.threshold

/-- A hit includes equality. A miss at the deadline binds release to the last observed cell. -/
theorem first_eligible_or_release (w : Window) (render : Renderer α) (n : Nat) :
    Selection w render (run w render n) := by
  induction n with
  | zero =>
    exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) w.nonempty, fun i h => (Nat.not_lt_zero i h).elim⟩
  | succ n ih =>
    let s := run w render n
    change Selection w render s at ih
    change Selection w render (commit w render s)
    cases old : s.decision with
    | some d =>
      simp only [Selection, old] at ih
      obtain ⟨hd, lo, hi, fits, earlier, block, value, guard⟩ := ih
      simp only [Selection, commit, old, Option.orElse_some]
      refine ⟨Nat.lt_succ_of_lt hd, lo, hi, fits, ?_, ?_, value, guard⟩
      · intro i _ lt
        have wasStored := Nat.lt_trans lt hd
        rw [Vector.getElem_push_lt wasStored]
        exact earlier i wasStored lt
      · rw [Vector.getElem_push_lt hd, block]
    | none =>
      simp only [Selection, old] at ih
      obtain ⟨beforeEnd, earlier⟩ := ih
      simp only [Selection, commit, old, Option.orElse_none, observe]
      have prior : Earlier w render (s.blocks.push (renderCell render n none)) n := by
        intro i _ hi
        rw [Vector.getElem_push_lt hi]
        exact earlier i hi hi
      have pending (below : w.first ≤ n → (renderCell render n none).signedMean < w.threshold)
          (remain : n + 1 < w.past) :
          n + 1 < w.past ∧ Earlier w render (s.blocks.push (renderCell render n none)) (n + 1) := by
        refine ⟨remain, ?_⟩
        intro i _ hi
        by_cases lt : i < n
        · exact prior i hi lt
        · have atEnd : i = n := by omega
          subst i
          exact ⟨Vector.getElem_push_eq, below⟩
      by_cases eligible : w.first ≤ n
      · simp only [and_iff_left beforeEnd, if_pos eligible]
        have fits := Nat.le_trans (Nat.add_le_add_right beforeEnd pulseCells) w.fits
        by_cases hit : w.threshold ≤ (renderCell render n none).signedMean
        · simp only [if_pos hit]
          exact ⟨Nat.lt_succ_self _, eligible, beforeEnd, fits, prior,
            Vector.getElem_push_eq, trivial, hit⟩
        · simp only [if_neg hit]
          have below := Rat.not_le.mp hit
          by_cases last : n + 1 = w.past
          · simp only [if_pos last]
            exact ⟨Nat.lt_succ_self _, eligible, beforeEnd, fits, prior,
              Vector.getElem_push_eq, trivial, last, below⟩
          · simpa only [if_neg last] using pending (fun _ => below) (by omega)
      · simp only [and_iff_left beforeEnd, if_neg eligible]
        exact pending (fun lo => (eligible lo).elim)
          (Nat.lt_of_le_of_lt (Nat.lt_of_not_le eligible) w.nonempty)

/-- The shipped search owns a decision by cell 200 for every sequence of finite observations. -/
theorem reference_deadline (render : Renderer α) :
    ∃ d, (run referenceWindow render 200).decision = some d ∧
      100 ≤ d.cell ∧ d.cell < 200 ∧ (d.branch = .release → d.cell = 199) := by
  generalize deadline : 200 = n
  have selection := first_eligible_or_release referenceWindow render n
  cases found : (run referenceWindow render n).decision with
  | none =>
    simp only [Selection, found] at selection
    have late : referenceWindow.past ≤ n := Nat.le_of_eq deadline
    exact (Nat.not_lt_of_ge late selection.1).elim
  | some d =>
    simp only [Selection, found] at selection
    obtain ⟨_, lo, hi, _, _, _, _, guard⟩ := selection
    refine ⟨d, rfl, lo, deadline ▸ hi, ?_⟩
    intro release
    rw [release] at guard
    exact Nat.succ.inj guard.1

theorem pulse_extent (d : Decision) (k : Nat) :
    (pulseAt (some d) k).isSome = true ↔
      d.branch = .restrike ∧ d.nextCell ≤ k ∧ k < d.nextCell + pulseCells := by
  simp only [pulseAt]
  split <;> simp_all

theorem pcm_window (k sample : Nat) :
    (∃ offset : Fin samplesPerCell, sample = k * samplesPerCell + offset.val) ↔
      k * 192 ≤ sample ∧ sample < (k + 1) * 192 := by
  change (∃ offset : Fin 192, sample = k * 192 + offset.val) ↔ _
  rw [Nat.succ_mul]
  constructor
  · rintro ⟨offset, rfl⟩
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left offset.isLt _⟩
  · rintro ⟨lo, hi⟩
    exact ⟨⟨_, Nat.sub_lt_left_of_lt_add lo hi⟩, (Nat.add_sub_of_le lo).symm⟩

structure Attempt (Sample : Type) (next : Nat) where
  owner : Owner Sample next
  spent : Nat

def refuse {n : Nat} (s : Attempt α n) (charge : Nat) : Attempt α n := { s with spent := s.spent + charge }

/-- A refusal may charge work. The next success still renders the same cell from the same owner. -/
theorem retries_resume (w : Window) (render : Renderer α) {n : Nat} (s : Attempt α n)
    (charges : List Nat) :
    let pending := charges.foldl refuse s
    let next := commit w render pending.owner
    pending.owner = s.owner ∧ pending.spent = s.spent + charges.sum ∧
    next = commit w render s.owner ∧
    next.blocks = s.owner.blocks.push (renderCell render n s.owner.decision) ∧
    (∀ d, s.owner.decision = some d → next.decision = some d) := by
  have account (a : Attempt α n) (cs : List Nat) :
      cs.foldl refuse a = { a with spent := a.spent + cs.sum } := by
    induction cs generalizing a with
    | nil => simp
    | cons c cs ih => simp only [List.foldl_cons, ih, List.sum_cons, refuse, Nat.add_assoc]
  dsimp only
  rw [account]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro d held
  simp only [commit, held, Option.orElse_some]

private def exampleWindow : Window :=
  ⟨20, 23, referenceWindow.threshold, by decide, by decide, by decide⟩

private def high : Rat := { num := 1, den := 32 }
private def low : Rat := { num := -1, den := 8 }

/-- The samples carry the cue tag and a constant signed velocity within each fixture cell. -/
private def fixtureRenderer (mean : Nat → Rat) : Renderer (Nat × Rat) := fun k drive =>
  let sample := if (drive (Fin.last k)).isSome then k + 100 else k
  ⟨Vector.replicate samplesPerCell (sample, mean k), mean k⟩

private def positive : Renderer (Nat × Rat) :=
  fixtureRenderer (fun k => if k = 20 then low else high)

theorem positive_fixture :
    let s := run exampleWindow positive 24
    (run exampleWindow positive 21).decision = none ∧
    s.decision = some ⟨21, high, .restrike⟩ ∧
    s.blocks[21].pcm[0].1 = 21 ∧ s.blocks[22].pcm[0].1 = 122 := by decide

theorem missed_fixture :
    let r := fixtureRenderer (fun k => if 20 ≤ k ∧ k < 23 then low else high)
    (run exampleWindow r 22).decision = none ∧
    (run exampleWindow r 24).decision = some ⟨22, low, .release⟩ ∧
    (run exampleWindow r 24).blocks[23].pcm[0].1 = 23 := by decide

theorem equality_fixture :
    let r := fixtureRenderer (fun k => if k = 22 then exampleWindow.threshold else low)
    (run exampleWindow r 22).decision = none ∧
    (run exampleWindow r 24).decision = some ⟨22, exampleWindow.threshold, .restrike⟩ ∧
    (run exampleWindow r 24).blocks[23].pcm[0].1 = 123 := by decide

theorem two_refusals_fixture :
    let reached := run exampleWindow positive 22
    let pending := [2, 3].foldl refuse ⟨reached, 7⟩
    pending.spent = 12 ∧ pending.owner = reached ∧
    pending.owner.decision = some ⟨21, high, .restrike⟩ ∧
    (commit exampleWindow positive pending.owner).blocks[22].pcm[0].1 = 122 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- info: 'Helena.WavetableCue.first_eligible_or_release' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.WavetableCue.first_eligible_or_release

/-- info: 'Helena.WavetableCue.reference_deadline' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.WavetableCue.reference_deadline

/-- info: 'Helena.WavetableCue.pulse_extent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Helena.WavetableCue.pulse_extent

/-- info: 'Helena.WavetableCue.pcm_window' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Helena.WavetableCue.pcm_window

/-- info: 'Helena.WavetableCue.retries_resume' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.WavetableCue.retries_resume

/-- info: 'Helena.WavetableCue.positive_fixture' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.WavetableCue.positive_fixture

/-- info: 'Helena.WavetableCue.missed_fixture' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.WavetableCue.missed_fixture

/-- info: 'Helena.WavetableCue.equality_fixture' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.WavetableCue.equality_fixture

/-- info: 'Helena.WavetableCue.two_refusals_fixture' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.WavetableCue.two_refusals_fixture

end Helena.WavetableCue
