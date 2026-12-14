import Navier.Endpoint.JointGuard.RetainedRecord.Online
import Mathlib.Algebra.BigOperators.Fin

/-! A common bias survives physical evolution and dimension-changing charts.
Both observed cells remain in place and the charts subdivide one reservoir. -/

namespace Navier.Endpoint.JointGuard.RetainedRecord.SharedOffset

open Set

noncomputable section

structure History where
  offset : ℝ → ℝ
  continuous : ContinuousOn offset (Icc 0 1)
  bounds : ∀ t ∈ Icc 0 1, offset t ∈ Icc (-(1 / 20)) (1 / 20)

def reference : History := ⟨fun _ => 0, continuousOn_const, fun _ _ => by norm_num⟩

def family : ReferenceFamily History reference := ⟨Set.univ, mem_univ _⟩

def leadingGuard (h : History) (t : ℝ) : ℝ := t - 1 / 2 + h.offset t

def guards (h : History) (t : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then leadingGuard h t else leadingGuard h t - 1 / 100

@[simp] theorem guard_zero (h : History) (t : ℝ) : guards h t 0 = leadingGuard h t := by simp [guards]

theorem guard_gap (h : History) (t : ℝ) {i : Fin 2} (different : i ≠ 0) :
    guards h t 0 - guards h t i = 1 / 100 := by simp [guards, different]

structure Layout (n : ℕ) where
  weights : Fin n → ℝ
  positive : ∀ i, 0 < weights i
  total : ∑ i, weights i = 1

abbrev Cell (n : ℕ) := Fin 2 ⊕ Fin n

def cellMass {n : ℕ} (layout : Layout n) : Cell n → ℝ
  | .inl _ => 1
  | .inr i => layout.weights i

def physical (n : ℕ) (h : History) (t : ℝ) : Cell n → ℝ
  | .inl i => 2 + guards h t i
  | .inr _ => 2 - guards h t 0 - guards h t 1

def inventory {n : ℕ} (layout : Layout n) (values : Cell n → ℝ) : ℝ :=
  ∑ i, cellMass layout i * values i

theorem physical_inventory {n : ℕ} (layout : Layout n) (h : History) (t : ℝ) :
    inventory layout (physical n h t) = 6 := by
  rw [inventory, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [cellMass, physical, one_mul, ← Finset.sum_mul, layout.total]
  ring

theorem physical_positive {n : ℕ} (h : History) {t : ℝ} (within : t ∈ Icc 0 1) (i : Cell n) :
    0 < physical n h t i := by
  obtain ⟨lower, upper⟩ := h.bounds t within
  obtain ⟨start, finish⟩ := within
  cases i with
  | inl i =>
    by_cases same : i = 0 <;> simp [physical, guards, same, leadingGuard] <;> linarith
  | inr i =>
    simp [physical, guards, leadingGuard]
    linarith

structure Transfer {n m : ℕ} (old : Layout n) (next : Layout m) where
  coeff : Fin m → Fin n → ℝ
  nonneg : ∀ j i, 0 ≤ coeff j i
  constants : ∀ j, ∑ i, coeff j i = 1
  conservative : ∀ i, ∑ j, next.weights j * coeff j i = old.weights i

namespace Transfer

variable {n m : ℕ} {old : Layout n} {next : Layout m}

def apply (transfer : Transfer old next) (values : Cell n → ℝ) : Cell m → ℝ
  | .inl i => values (.inl i)
  | .inr j => ∑ i, transfer.coeff j i * values (.inr i)

theorem apply_physical (transfer : Transfer old next) (h : History) (t : ℝ) :
    transfer.apply (physical n h t) = physical m h t := by
  funext cell
  cases cell with
  | inl i => rfl
  | inr j => simp [apply, physical, ← Finset.sum_mul, transfer.constants j]

theorem apply_inventory (transfer : Transfer old next) (values : Cell n → ℝ) :
    inventory next (transfer.apply values) = inventory old values := by
  unfold inventory
  simp only [Fintype.sum_sum_type, apply, cellMass, one_mul]
  congr 1
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, transfer.conservative]

private def protectedDifference (n : ℕ) : Cell n → ℝ
  | .inl i => if i = 0 then 1 else -1
  | .inr _ => 0

/-- A nonzero zero-inventory direction has exactly the same physical L¹ mass
before and after every admitted reservoir transfer. -/
theorem preserves_unit_difference (transfer : Transfer old next) :
    ∃ difference : Cell n → ℝ,
      inventory old difference = 0 ∧
      inventory old (fun i => |difference i|) = 2 ∧
      inventory next (fun i => |transfer.apply difference i|) = 2 := by
  refine ⟨protectedDifference n, ?_, ?_, ?_⟩
  · simp [inventory, Fintype.sum_sum_type, Fin.sum_univ_two, cellMass, protectedDifference]
  · norm_num [inventory, Fintype.sum_sum_type, Fin.sum_univ_two, cellMass, protectedDifference]
  · norm_num [inventory, Fintype.sum_sum_type, Fin.sum_univ_two, cellMass, protectedDifference, apply]

end Transfer

def elapsedOffset (h : History) (before after : ℝ) : ℝ :=
  (after - before) + (h.offset after - h.offset before)

def evolve {n : ℕ} (amount : ℝ) (values : Cell n → ℝ) : Cell n → ℝ
  | .inl i => values (.inl i) + amount
  | .inr i => values (.inr i) - 2 * amount

theorem evolve_physical (n : ℕ) (h : History) (before after : ℝ) :
    evolve (elapsedOffset h before after) (physical n h before) = physical n h after := by
  funext cell
  cases cell with
  | inl i =>
    by_cases same : i = 0 <;> simp [evolve, elapsedOffset, physical, guards, same, leadingGuard] <;> ring
  | inr i =>
    simp [evolve, elapsedOffset, physical, guards, leadingGuard]
    ring

/-- A transfer keeps its physical clock. An evolution uses one history's two
offsets and applies the same increment to both observed cells. -/
inductive Route (h : History) : {n : ℕ} → Layout n → ℝ → Type
  | start {n} (layout : Layout n) : Route h layout 0
  | advance {n t u} {layout : Layout n} (prior : Route h layout t)
      (forward : t < u) (within : u ≤ 1) : Route h layout u
  | transfer {n m t} {old : Layout n} {next : Layout m} (prior : Route h old t)
      (action : Transfer old next) : Route h next t

namespace Route

variable {h : History} {n : ℕ} {layout : Layout n} {t : ℝ}

def replay : {n : ℕ} → {layout : Layout n} → {t : ℝ} → Route h layout t → Cell n → ℝ
  | _, _, _, .start _ => physical _ h 0
  | _, _, _, .advance (t := beginTime) (u := endTime) prior _ _ =>
    evolve (elapsedOffset h beginTime endTime) prior.replay
  | _, _, _, .transfer prior action => action.apply prior.replay

theorem within (route : Route h layout t) : t ∈ Icc 0 1 := by
  induction route with
  | start => norm_num
  | advance _ forward upper ih => exact ⟨ih.1.trans forward.le, upper⟩
  | transfer _ _ ih => exact ih

theorem replay_eq_physical (route : Route h layout t) : route.replay = physical n h t := by
  induction route with
  | start => rfl
  | advance _ _ _ ih => rw [replay, ih, evolve_physical]
  | transfer _ action ih => rw [replay, ih, action.apply_physical]

theorem certified_history (route : Route h layout t) :
    (∀ i, 0 < route.replay i) ∧ inventory layout route.replay = 6 ∧
      route.replay (.inl 0) - route.replay (.inl 1) = 1 / 100 := by
  rw [route.replay_eq_physical]
  refine ⟨physical_positive h route.within, physical_inventory layout h t, ?_⟩
  change (2 + guards h t 0) - (2 + guards h t 1) = 1 / 100
  linarith only [guard_gap h t (show (1 : Fin 2) ≠ 0 from by decide)]

end Route

def bracket : ClosedCover 2 (9 / 20) (11 / 20) where
  left i := if i = 0 then 9 / 20 else 1 / 2
  right i := if i = 0 then 1 / 2 else 11 / 20
  covers := by
    intro t within
    by_cases first : t ≤ 1 / 2
    · exact ⟨0, by simpa using And.intro within.1 first⟩
    · exact ⟨1, by simpa using And.intro (le_of_not_ge first) within.2⟩

theorem isolation :
    ConditionalIsolation family guards 0 bracket (fun _ _ => 1 / 100) := by
  refine (StoredGapCertificate.mk (fun _ => ℝ) (fun _ f => f) (fun _ _ _ => 1 / 100)
    (fun _ => 0) (fun _ _ => 0) (fun _ _ _ => by norm_num) ?_ (by simp)).isolates
  intro _ h _ t _
  refine ⟨guards h t 0, by simp, fun i different => ?_⟩
  have gap := guard_gap h t different
  change 1 / 100 - (0 : ℝ) ≤ guards h t 0 - guards h t i
  linarith only [gap]

theorem open_absence : AbsencePrefix guards family 0 (9 / 20) .openCut := by
  intro h _ t within i
  obtain ⟨after, before⟩ := within
  have upper := (h.bounds t ⟨after, before.le.trans (by norm_num)⟩).2
  by_cases same : i = 0 <;> simp [guards, same, leadingGuard] <;> linarith only [before, upper]

private theorem leading_continuous (h : History) :
    ContinuousOn (fun t => guards h t 0) (Icc 0 (11 / 20)) := by
  simp only [guard_zero, leadingGuard]
  exact (continuous_id.sub continuous_const).continuousOn.add
    (h.continuous.mono (Icc_subset_Icc_right (by norm_num : (11 / 20 : ℝ) ≤ 1)))

theorem unique_first (h : History) :
    ∃ t ∈ Icc (9 / 20) (11 / 20),
      FirstContact (guards h) 0 t ∧ guards h t 0 = 0 ∧ contactLabels (guards h) t = {0} := by
  have initial : ∀ h ∈ family.members, guards h 0 0 < 0 := fun h member =>
    open_absence h member 0 (by norm_num [PrefixEnd.times]) 0
  have cut : FirstReach.CommonCut (fun _ => True) (fun h t => guards h t 0) family.members (11 / 20) := by
    refine ⟨trivial, fun h _ => ?_⟩
    have low := (h.bounds (11 / 20) (by norm_num)).1
    simp [leadingGuard]
    linarith only [low]
  obtain ⟨t, inside, contact, _, zero, labels⟩ :=
    firstContactAtCommonCut isolation (by norm_num) (by norm_num) initial
      (fun h _ => leading_continuous h) open_absence cut h (mem_univ h)
  exact ⟨t, inside, contact, zero, labels⟩

/-- Both guard readings are published immediately on the physical interval. -/
def episode : Episode History (Fin 2) where
  admissible := univ
  reference := reference
  reference_admissible := mem_univ _
  guard := guards
  origin := 0
  schedule := {reading | reading.publishedAt = reading.sampledAt ∧ reading.sampledAt ≤ 1}

/-- Each admitted chart of the shared-offset family carries the same physical bracket. -/
def recordAt (time : ℝ) (nonnegative : 0 ≤ time) : AcceptedRecord episode where
  record := ⟨time, univ, [.firstBracket (9 / 20) (11 / 20), .absence (9 / 20) .openCut]⟩
  afterOrigin := nonnegative
  covers_physical := subset_univ _
  facts_hold := by
    intro fact listed h member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · obtain ⟨t, within, first, _, _⟩ := unique_first h
      exact ⟨t, within, first⟩
    · exact open_absence h member

def Route.firstLabelCertificate {n : ℕ} {layout : Layout n} {time : ℝ}
    (route : Route reference layout time) : FirstLabelCertificate (recordAt time route.within.1) 0 where
  lower := 9 / 20
  upper := 11 / 20
  bracket_known := List.mem_cons_self
  cells := 2
  cover := bracket
  reserve _ _ := 1 / 100
  isolation := isolation
  initial h member := open_absence h member 0 (by norm_num [PrefixEnd.times]) 0
  continuous h _ := leading_continuous h

end

end Navier.Endpoint.JointGuard.RetainedRecord.SharedOffset
