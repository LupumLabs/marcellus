import Max.Heat.BranchHeatCoveredDecision

/-!
# Bounded replay of a dense compliance root cover

The input is an admitted heat transcript and a sized array of raw isolators. The
arithmetic interface supplies exact root counts. The replay owns the structural
checks, the order of the requests and the decision after complete coverage.

The meter counts explicit steps and modeled slots. Incoming indexed accessors
are part of the admitted input interface. Replay-built value tables use sized
arrays. Arithmetic backends supply their own preflight steps. The byte decoder,
native allocation, and the implementation of an exact bounded root counter are
outside this interface.
-/

namespace Max.BranchHeatBoundedReplay

open BranchHeatCoveredDecision (BoundCover admits admits_iff columnList columnList_binds
  columnList_nonzero Binds)
open BranchHeatRealDecision (Query requirements at_compliance)
open BranchHeatRealProjection (Domain Transcript heat)
open BranchHeatRootCover (Cell Columns Isolator VerifiedCover intervalRoots ordered_of_adjacent
  realRoots realEval signsAt)
open BranchHeatVirtualSubstitution (Sign lex radical sgn sgn_neg sgn_pos)
open BranchHeatVirtualSubstitution.Param (Column Expression Oracle Requirement Selector acceptBit
  actual deltaColumn emit evaluate evaluate_congr queriedColumns value value_C)
open Polynomial
open scoped BigOperators

set_option autoImplicit false

inductive Stage where
  | reconstruction
  | floorSlope (reading : ℕ)
  | shape
  | collect
  | incidenceRow (row : ℕ)
  | isolator (row : ℕ)
  | adjacent (row : ℕ)
  | total (column : ℕ)
  | endpoints (row column : ℕ)
  | localCount (row column : ℕ)
  | coincidence (row column : ℕ)
  | seed (row : ℕ)
  | coverage (column : ℕ)
  | cell (index : ℕ)
  | decision
  deriving DecidableEq, Repr

/-- The raw dimension that fell outside the replay metadata profile. -/
inductive ShapeAxis where
  | edits
  | columns
  | rows
  deriving DecidableEq, Repr

/-- Terminal plan refusals, including structural admission before a work request. -/
inductive Invalid where
  | malformed (stage : Stage)
  | rejected (stage : Stage)
  | shapeAdmission (axis : ShapeAxis)
  deriving DecidableEq, Repr

inductive Failure where
  | invalid (reason : Invalid)
  | shapeAdmission (axis : ShapeAxis)
  | arithmeticRange (stage : Stage) (needed limit : ℕ)
  | storage (stage : Stage) (needed limit : ℕ)
  | work (stage : Stage) (needed remaining : ℕ)
  deriving DecidableEq, Repr

private def Invalid.failure : Invalid → Failure
  | .shapeAdmission axis => .shapeAdmission axis
  | reason => .invalid reason

structure Profile where
  work : ℕ
  bits : ℕ
  slots : ℕ
  deriving DecidableEq, Repr

structure Charge where
  stage : Stage
  extraWork : ℕ := 0
  bits : ℕ := 0
  slots : ℕ := 0
  deriving DecidableEq, Repr

def Charge.work (c : Charge) : ℕ := c.extraWork + 1

def Profile.Admits (limit required : Profile) : Prop :=
  required.work ≤ limit.work ∧ required.bits ≤ limit.bits ∧ required.slots ≤ limit.slots

/-- Width and live storage are checked before the debit. A refused step has no successor. -/
def Profile.debit (limit : Profile) (c : Charge) : Except Failure Profile :=
  if limit.bits < c.bits then .error (.arithmeticRange c.stage c.bits limit.bits)
  else if limit.slots < c.slots then .error (.storage c.stage c.slots limit.slots)
  else if limit.work < c.work then .error (.work c.stage c.work limit.work)
  else .ok { limit with work := limit.work - c.work }

theorem Profile.debit_eq_ok_iff (limit next : Profile) (c : Charge) :
    limit.debit c = .ok next ↔
      c.work ≤ limit.work ∧ c.bits ≤ limit.bits ∧ c.slots ≤ limit.slots ∧
        next = { limit with work := limit.work - c.work } := by
  unfold debit
  split_ifs with bits slots work <;> simp_all [eq_comm]

def Profile.admitRequests (limit : Profile) : List Charge → Except Failure Profile
  | [] => .ok limit
  | charge :: more => (limit.debit charge).bind fun remaining => remaining.admitRequests more

private theorem Profile.admitRequests_append (limit : Profile) (first second : List Charge) :
    limit.admitRequests (first ++ second) =
      (limit.admitRequests first).bind (fun remaining => remaining.admitRequests second) := by
  induction first generalizing limit with
  | nil => rfl
  | cons charge more ih =>
    cases debit : limit.debit charge <;> simp [admitRequests, debit, Except.bind, ih]

/-- A metering refusal identifies the first request after a fully admitted prefix. -/
theorem Profile.admitRequests_eq_error_iff (limit : Profile) (requests : List Charge)
    (failure : Failure) : limit.admitRequests requests = .error failure ↔
    ∃ (before : List Charge) (charge : Charge) (after : List Charge) (remaining : Profile),
      requests = before ++ charge :: after ∧ limit.admitRequests before = .ok remaining ∧
      remaining.debit charge = .error failure := by
  constructor
  · induction requests generalizing limit with
    | nil => simp [admitRequests]
    | cons charge more ih =>
      intro error
      cases debit : limit.debit charge with
      | error first =>
        have eq : first = failure := by simpa [admitRequests, debit, Except.bind] using error
        exact ⟨[], charge, more, limit, rfl, rfl, eq ▸ debit⟩
      | ok remaining =>
        obtain ⟨before, failed, after, remaining', eq, first, last⟩ :=
          ih remaining (by simpa [admitRequests, debit, Except.bind] using error)
        exact ⟨charge :: before, failed, after, remaining', congrArg (List.cons charge) eq,
          by simpa [admitRequests, debit, Except.bind] using first, last⟩
  · rintro ⟨before, charge, after, remaining, rfl, first, last⟩
    simp [admitRequests_append, first, admitRequests, last, Except.bind]

/-- Each delayed continuation is entered only after its charge passes. -/
inductive Plan (α : Type*) where
  | done (value : α)
  | invalid (reason : Invalid)
  | step (charge : Charge) (next : Unit → Plan α)

namespace Plan

variable {α β : Type*}

def bind (plan : Plan α) (next : α → Plan β) : Plan β :=
  match plan with
  | .done value => next value
  | .invalid reason => .invalid reason
  | .step charge more => .step charge fun u => (more u).bind next

instance : Monad Plan where
  pure := .done
  bind := bind

def perform (charge : Charge) (action : Unit → α) : Plan α :=
  .step charge fun u => .done (action u)

def require (p : Prop) [Decidable p] (reason : Invalid) : Plan (PLift p) :=
  if h : p then .done ⟨h⟩ else .invalid reason

private structure CheckedPrefix {n : ℕ} (α : Type*) (valid : Fin n → α → Prop) (used : ℕ) where
  values : Array α
  size_eq : values.size = used
  checked : ∀ (i : Fin n) (bound : i.val < values.size), valid i (values[i.val]'bound)

private def CheckedPrefix.empty {n : ℕ} {val : Fin n → α → Prop} : CheckedPrefix α val 0 where
  values := Array.mkEmpty n
  size_eq := rfl
  checked := by simp

private def CheckedPrefix.push {n used : ℕ} {val : Fin n → α → Prop} (buf : CheckedPrefix α val used)
    (i : Fin n) (position : i.val = used) (value : {x : α // val i x}) :
    CheckedPrefix α val (used + 1) where
  values := buf.values.push value.val
  size_eq := by simp [buf.size_eq]
  checked j bound := by
    by_cases before : j.val < buf.values.size
    · rw [Array.getElem_push_lt before]
      exact buf.checked j before
    · have atEnd : j.val = buf.values.size := by simp only [Array.size_push] at bound; omega
      have same : j = i := Fin.ext (atEnd.trans (buf.size_eq.trans position.symm))
      subst j
      rw [Array.getElem_push, dif_neg before]
      exact value.property

private def CheckedPrefix.get {n : ℕ} {val : Fin n → α → Prop} (buf : CheckedPrefix α val n)
    (i : Fin n) : {x : α // val i x} :=
  let bound : i.val < buf.values.size := by rw [buf.size_eq]; exact i.isLt
  ⟨buf.values[i.val]'bound, buf.checked i bound⟩

private def collectFrom {n : ℕ} {val : Fin n → α → Prop}
    (f : (i : Fin n) → Plan {x : α // val i x}) :
    (left used : ℕ) → used + left = n → CheckedPrefix α val used → Plan (∀ i, {x : α // val i x})
  | 0, used, size, buf =>
    have done : used = n := by omega
    let full : CheckedPrefix α val n := done ▸ buf
    pure full.get
  | left + 1, used, size, buf => do
    let i : Fin n := ⟨used, by omega⟩
    let value ← f i
    collectFrom f left (used + 1) (by omega) (buf.push i rfl value)

/-- Prepay a linear fill of a sized array. Each lookup uses one array access. The
caller reserves the element slots, and the callback meters its own operations. -/
def collect {n : ℕ} {val : Fin n → α → Prop} (f : (i : Fin n) → Plan {x : α // val i x}) :
    Plan (∀ i, {x : α // val i x}) :=
  .step { stage := .collect, extraWork := n } fun () =>
    collectFrom f n 0 (Nat.zero_add n) CheckedPrefix.empty

private def checkFrom {n : ℕ} {ok : Fin n → Prop} (f : ∀ i, Plan (PLift (ok i))) :
    (left used : ℕ) → used + left = n → (∀ i : Fin n, i.val < used → ok i) →
    Plan (PLift (∀ i, ok i))
  | 0, used, size, known => pure ⟨fun i => known i (by have := i.isLt; omega)⟩
  | left + 1, used, size, known => do
    let i : Fin n := ⟨used, by omega⟩
    let value ← f i
    checkFrom f left (used + 1) (by omega) fun j hj =>
      if before : j.val < used then known j before else by
        have same : j = i := Fin.ext (by dsimp [i]; omega)
        exact same.symm ▸ value.down

/-- Structural checks return a proof, so their results need no value array. -/
def checkAll {n : ℕ} {ok : Fin n → Prop} (f : ∀ i, Plan (PLift (ok i))) :
    Plan (PLift (∀ i, ok i)) :=
  .step { stage := .collect, extraWork := n } fun () =>
    checkFrom f n 0 (Nat.zero_add n) (fun _ h => (Nat.not_lt_zero _ h).elim)

/-- Scratch charges during the walk include the live slots reserved for its arrays. -/
def inArena (live : ℕ) : Plan α → Plan α
  | .done value => .done value
  | .invalid reason => .invalid reason
  | .step charge next => .step { charge with slots := live + charge.slots }
      fun u => inArena live (next u)

def run (plan : Plan α) (limit : Profile) : Except Failure (α × ℕ) :=
  match plan with
  | .done value => .ok (value, limit.work)
  | .invalid reason => .error reason.failure
  | .step charge next =>
    match limit.debit charge with
    | .error reason => .error reason
    | .ok remaining => (next ()).run remaining

/-- Reference outcome reached by following the same continuation at every stage. -/
def reference : Plan α → Except Invalid α
  | .done value => .ok value
  | .invalid reason => .error reason
  | .step _ next => reference (next ())

def requests : Plan α → List Charge
  | .done _ | .invalid _ => []
  | .step charge next => charge :: requests (next ())

/-- Either the ordered meter refuses a request or replay reaches its reference outcome. -/
theorem run_eq_admitRequests (plan : Plan α) (limit : Profile) :
    plan.run limit =
      match limit.admitRequests plan.requests with
      | .error failure => .error failure
      | .ok remaining =>
        match plan.reference with
        | .error reason => .error reason.failure
        | .ok value => .ok (value, remaining.work) := by
  induction plan generalizing limit with
  | done value => rfl
  | invalid reason => rfl
  | step charge next ih =>
    cases debit : limit.debit charge with
    | error reason => simp [run, requests, Profile.admitRequests, debit, Except.bind]
    | ok remaining =>
      simpa [run, requests, reference, Profile.admitRequests, debit, Except.bind] using ih () remaining

/-- Work adds along the reference walk. Width and the total live slot request take maxima. -/
def required : Plan α → Profile
  | .done _ | .invalid _ => ⟨0, 0, 0⟩
  | .step charge next =>
    let tail := required (next ())
    ⟨charge.work + tail.work, max charge.bits tail.bits, max charge.slots tail.slots⟩

theorem requests_length_le_work (plan : Plan α) : plan.requests.length ≤ plan.required.work := by
  induction plan with
  | done value => exact Nat.zero_le _
  | invalid reason => exact Nat.zero_le _
  | step charge next ih =>
    have tail := ih ()
    simp only [requests, List.length_cons, required, Charge.work]
    omega

private theorem admits_step_iff (limit : Profile) (charge : Charge) (tail : Profile) :
    limit.Admits ⟨charge.work + tail.work, max charge.bits tail.bits, max charge.slots tail.slots⟩ ↔
      ∃ remaining, limit.debit charge = .ok remaining ∧ remaining.Admits tail := by
  simp only [Profile.debit_eq_ok_iff, Profile.Admits, max_le_iff]
  constructor
  · rintro ⟨work, ⟨bits, restBits⟩, slots, restSlots⟩
    refine ⟨{ limit with work := limit.work - charge.work }, ⟨by omega, bits, slots, rfl⟩,
      ?_, restBits, restSlots⟩
    change tail.work ≤ limit.work - charge.work
    omega
  · rintro ⟨_, ⟨work, bits, slots, rfl⟩, restWork, restBits, restSlots⟩
    change tail.work ≤ limit.work - charge.work at restWork
    exact ⟨by omega, ⟨bits, restBits⟩, slots, restSlots⟩

/-- An adequately funded replay gives the same outcome and leaves the exact unused work. -/
theorem run_of_admits (plan : Plan α) (limit : Profile) (fits : limit.Admits plan.required) :
    plan.run limit =
      match plan.reference with
      | .error reason => .error reason.failure
      | .ok value => .ok (value, limit.work - plan.required.work) := by
  induction plan generalizing limit with
  | done value => simp [run, reference, required]
  | invalid reason => rfl
  | step charge next ih =>
    obtain ⟨remaining, debit, tail⟩ := (admits_step_iff limit charge (next ()).required).mp fits
    have left := ((Profile.debit_eq_ok_iff limit remaining charge).mp debit).2.2.2
    simpa [run, debit, reference, required, left, Nat.sub_sub] using ih () remaining tail

/-- Reaching a completed value implies that every request on that walk fit the profile. -/
theorem admits_of_run_eq_ok (plan : Plan α) (limit : Profile) {value : α} {rest : ℕ}
    (ok : plan.run limit = .ok (value, rest)) : limit.Admits plan.required := by
  induction plan generalizing limit with
  | done value => exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | invalid reason => simp [run] at ok
  | step charge next ih =>
    cases debit : limit.debit charge with
    | error reason => simp [run, debit] at ok
    | ok remaining =>
      have tail := ih () remaining (by simpa [run, debit] using ok)
      exact (admits_step_iff limit charge (next ()).required).mpr ⟨remaining, debit, tail⟩

theorem run_eq_ok_iff (plan : Plan α) (limit : Profile) (value : α) (rest : ℕ) :
    plan.run limit = .ok (value, rest) ↔
      plan.reference = .ok value ∧ limit.Admits plan.required ∧
        rest = limit.work - plan.required.work := by
  constructor
  · intro ok
    have fits := plan.admits_of_run_eq_ok limit ok
    have eq := plan.run_of_admits limit fits
    cases ref : plan.reference with
    | error reason => simp [ok, ref] at eq
    | ok found =>
      simp only [ok, ref, Except.ok.injEq, Prod.mk.injEq] at eq
      exact ⟨congrArg Except.ok eq.1.symm, fits, eq.2⟩
  · rintro ⟨ref, fits, rfl⟩
    simpa [ref] using plan.run_of_admits limit fits

end Plan

/-- Rational sample recipes leave midpoint and exterior arithmetic inside the sign kernel. -/
inductive Sample where
  | exact (x : ℚ)
  | midpoint (lo hi : ℚ)
  | exterior (x : ℚ) (right : Bool)

def Sample.value : Sample → ℚ
  | .exact x => x
  | .midpoint lo hi => (lo + hi) / 2
  | .exterior x right => if right then x + 1 else x - 1

/-- Trusted interfaces for individual exact operations. Each operation may expand into a
sequence of preflight steps. Structural proof obligations are checked by the replay below. -/
structure RootKernel where
  total (stage : Stage) (p : ℚ[X]) (nonzero : p ≠ 0) :
    Plan { count : ℕ // count = (realRoots p).card }
  localCount {k : ℕ} (stage : Stage) (p : ℚ[X]) (nonzero : p ≠ 0) (r : Isolator k) :
    Plan { count : ℕ // count = (intervalRoots p r).card }
  gcdCount {k : ℕ} (stage : Stage) (p q : ℚ[X]) (pNonzero : p ≠ 0) (qNonzero : q ≠ 0)
      (r : Isolator k) :
    Plan { count : ℕ // count = (intervalRoots (EuclideanDomain.gcd p q) r).card }
  sign (stage : Stage) (p : ℚ[X]) (sample : Sample) :
    Plan { sign : SignType // sign = SignType.sign (p.eval sample.value) }

/-- Specification of one rational's maximum numerator and denominator width. -/
noncomputable def rationalBits (q : ℚ) : ℕ := max q.num.natAbs.log2 q.den.log2 + 1

/-- Exact width metadata from the admitted input. Replay reads the width without
computing a magnitude from the rational operand. -/
structure RationalWidth (q : ℚ) where
  bits : ℕ
  exact : bits = rationalBits q

structure RawIsolator where
  seed : ℕ
  lo : ℚ
  hi : ℚ
  loWidth : RationalWidth lo
  hiWidth : RationalWidth hi

/-- Sized decoded evidence. An absent record denotes a malformed row at this boundary. -/
structure Evidence where
  rows : ℕ
  record : Fin rows → Option RawIsolator

private structure SizedIsolator (k : ℕ) where
  record : Isolator k
  loWidth : RationalWidth record.lo
  hiWidth : RationalWidth record.hi

private def compareCharge (stage : Stage) (a b : ℕ) : Charge :=
  let bits := a + b
  { stage := stage, extraWork := bits * bits, bits := bits, slots := 2 }

private def decode (k : ℕ) (e : Evidence) (i : Fin e.rows) : Plan (SizedIsolator k) :=
  let stage := Stage.isolator i.val
  .step ⟨stage, 0, 0, 0⟩ fun () =>
    match e.record i with
    | none => .invalid (.malformed stage)
    | some row => do
      let seed ← Plan.require (row.seed < k) (.rejected stage)
      .step (compareCharge stage row.loWidth.bits row.hiWidth.bits) fun () => do
        let proper ← Plan.require (row.lo < row.hi) (.rejected stage)
        pure ⟨⟨⟨row.seed, seed.down⟩, row.lo, row.hi, proper.down⟩, row.loWidth, row.hiWidth⟩

private def adjacent {k r : ℕ} (records : Fin r → SizedIsolator k) (j : Fin r) :
    Plan (PLift (∀ i : Fin r, i.val + 1 = j.val → (records i).record.hi ≤ (records j).record.lo)) :=
  if head : j.val = 0 then pure ⟨fun i hi => by omega⟩ else
    let prev : Fin r := ⟨j.val - 1, (Nat.sub_le ..).trans_lt j.isLt⟩
    let stage := Stage.adjacent j.val
    .step { stage := stage, extraWork := 1 } fun () =>
      let left := records prev
      let right := records j
      .step (compareCharge stage left.hiWidth.bits right.loWidth.bits) fun () => do
        let checked ← Plan.require (left.record.hi ≤ right.record.lo) (.rejected stage)
        pure ⟨fun i next => by
          have same : i = prev := Fin.ext (by dsimp [prev]; omega)
          exact same.symm ▸ checked.down⟩

private structure Counts where
  localCount : ℕ
  gcdCount : ℕ

private structure Incidence {k : ℕ} (p q : ℚ[X]) (r : Isolator k) (counts : Counts) : Prop where
  endpoints : p.eval r.lo ≠ 0 ∧ p.eval r.hi ≠ 0
  localCorrect : counts.localCount = (intervalRoots p r).card
  localLeOne : counts.localCount ≤ 1
  gcdCorrect : counts.localCount = 1 →
    counts.gcdCount = (intervalRoots (EuclideanDomain.gcd p q) r).card
  gcdOne : counts.localCount = 1 → counts.gcdCount = 1

private def inspect {k : ℕ} (kernel : RootKernel) (columns : Columns k)
    (nonzero : ∀ j, columns j ≠ 0) (record : Isolator k) (row : ℕ) (column : Fin k) :
    Plan { counts : Counts // Incidence (columns column) (columns record.seed) record counts } :=
  let endpoints := Stage.endpoints row column.val
  .step { stage := endpoints, extraWork := 2 } fun () => do
    let p := columns column
    let q := columns record.seed
    let lo ← kernel.sign endpoints p (.exact record.lo)
    let hi ← kernel.sign endpoints p (.exact record.hi)
    let signCheck ← Plan.require (lo.val ≠ 0 ∧ hi.val ≠ 0) (.rejected endpoints)
    have clear : p.eval record.lo ≠ 0 ∧ p.eval record.hi ≠ 0 := by
      simpa only [lo.property, hi.property, Sample.value, sign_ne_zero] using signCheck.down
    let localStage := Stage.localCount row column.val
    .step ⟨localStage, 0, 0, 0⟩ fun () => do
      let localCount ← kernel.localCount localStage p (nonzero column) record
      let limit ← Plan.require (localCount.val ≤ 1) (.rejected localStage)
      if present : localCount.val = 1 then
        let stage := Stage.coincidence row column.val
        .step ⟨stage, 0, 0, 0⟩ fun () => do
          let gcdCount ← kernel.gcdCount stage p q (nonzero column) (nonzero record.seed) record
          let same ← Plan.require (gcdCount.val = 1) (.rejected stage)
          pure ⟨⟨localCount.val, gcdCount.val⟩,
            ⟨clear, localCount.property, limit.down, fun _ => gcdCount.property, fun _ => same.down⟩⟩
      else
        pure ⟨⟨localCount.val, 0⟩,
          ⟨clear, localCount.property, limit.down,
            fun eq => (present eq).elim, fun eq => (present eq).elim⟩⟩

/-- Checker-owned slots for column totals, records and widths, count rows and descriptors,
and cell results. Standalone cover replay reads caller-owned polynomials. -/
def denseSlots (columns rows : ℕ) : ℕ :=
  columns + 8 * rows + 2 * columns * rows + (2 * rows + 1)

/-- Replay admits unsigned 32-bit dimension metadata before sizing its arenas. -/
def denseDimensionLimit : ℕ := 2 ^ 32

theorem denseSlots_lt_two_pow_66 (columns rows : ℕ) (columnBound : columns < denseDimensionLimit)
    (rowBound : rows < denseDimensionLimit) : denseSlots columns rows < 2 ^ 66 := by
  calc
    denseSlots columns rows ≤ denseSlots denseDimensionLimit denseDimensionLimit := by
      unfold denseSlots
      gcongr
    _ < 2 ^ 66 := by norm_num [denseSlots, denseDimensionLimit]

private def withDenseArena {α : Type*} (columns rows : ℕ) (next : Unit → Plan α) : Plan α :=
  if columns < denseDimensionLimit then
    if rows < denseDimensionLimit then
      let slots := denseSlots columns rows
      .step { stage := .shape, slots := slots } fun () => (next ()).inArena slots
    else .invalid (.shapeAdmission .rows)
  else .invalid (.shapeAdmission .columns)

private theorem foldCounts_correct {n : ℕ} (count : Fin n → ℕ) (start : ℕ) :
    Fin.foldl n (fun total i => total + count i) start = start + ∑ i, count i := by
  induction n generalizing start with
  | zero => simp
  | succ n ih => rw [Fin.foldl_succ, ih, Fin.sum_univ_succ, Nat.add_assoc]

private def coverWalk {k : ℕ} (p : Columns k) (nonzero : ∀ j, p j ≠ 0)
    (kernel : RootKernel) (e : Evidence) : Plan (VerifiedCover p e.rows) := do
  let decoded ← Plan.collect fun i => do
    let r ← decode k e i
    pure (⟨r, trivial⟩ : { x : SizedIsolator k // True })
  let sized := fun i => (decoded i).val
  let records := fun i => (sized i).record
  let order ← Plan.checkAll (adjacent sized)
  let totals ← Plan.collect fun j =>
    let stage := Stage.total j.val
    .step ⟨stage, 0, 0, 0⟩ fun () => kernel.total stage (p j) (nonzero j)
  let table ← Plan.collect fun i : Fin e.rows =>
    .step ⟨.incidenceRow i.val, 0, 0, 0⟩ fun () => do
      let record := records i
      let row ← Plan.collect (inspect kernel p nonzero record i.val)
      pure (⟨fun j => (row j).val, fun j => (row j).property⟩ :
        { row : Fin k → Counts // ∀ j, Incidence (p j) (p record.seed) record (row j) })
  let entry := fun i j => (table i).val j
  let seed ← Plan.checkAll fun i : Fin e.rows =>
    let stage := Stage.seed i.val
    .step { stage := stage, extraWork := 3 } fun () =>
      Plan.require ((entry i (records i).seed).localCount = 1) (.rejected stage)
  let complete ← Plan.checkAll fun j : Fin k =>
    let stage := Stage.coverage j.val
    -- Each iteration reads one row, one entry in that row, and accumulates its count.
    .step { stage := stage, extraWork := 3 * e.rows + 1 } fun () => do
      let count := fun i => (entry i j).localCount
      let total := Fin.foldl e.rows (fun sum i => sum + count i) 0
      let checked ← Plan.require (total = (totals j).val) (.rejected stage)
      pure (⟨by simpa only [total, foldCounts_correct, Nat.zero_add, count] using checked.down⟩ :
        PLift ((∑ i, (entry i j).localCount) = (totals j).val))
  pure
    { records := records
      nonzero := nonzero
      ordered := ordered_of_adjacent records (fun i j => order.down j i)
      endpoints := fun i j => ((table i).property j).endpoints
      total := fun j => (totals j).val
      localCount := fun i j => (entry i j).localCount
      gcdCount := fun i j => (entry i j).gcdCount
      total_correct := fun j => (totals j).property
      local_correct := fun i j => ((table i).property j).localCorrect
      gcd_correct := fun i j => ((table i).property j).gcdCorrect
      seed_count := seed.down
      local_le_one := fun i j => ((table i).property j).localLeOne
      gcd_count := fun i j => ((table i).property j).gcdOne
      count_sum := complete.down }

/-- Dense evidence is verified against the supplied columns, including global coverage. -/
def verifyCover {k : ℕ} (p : Columns k) (nonzero : ∀ j, p j ≠ 0)
    (kernel : RootKernel) (e : Evidence) : Plan (VerifiedCover p e.rows) :=
  withDenseArena k e.rows fun () => coverWalk p nonzero kernel e

private def sectorRecipe {k r : ℕ} {p : Columns k} (cover : VerifiedCover p r) (s : Fin (r + 1)) :
    { sample : Sample // sample.value = cover.sectorSample s } :=
  if head : s.val = 0 then
    if nonempty : 0 < r then
      ⟨.exterior (cover.records ⟨0, nonempty⟩).lo false, by
        simp [VerifiedCover.sectorSample, head, nonempty, Sample.value]⟩
    else
      ⟨.exact 0, by simp [VerifiedCover.sectorSample, head, nonempty, Sample.value]⟩
  else
    let prev := cover.records ⟨s.val - 1, by have := s.isLt; omega⟩
    if next : s.val < r then
      ⟨.midpoint prev.hi (cover.records ⟨s.val, next⟩).lo, by
        simp [VerifiedCover.sectorSample, head, next, prev, Sample.value]⟩
    else
      ⟨.exterior prev.hi true, by
        simp [VerifiedCover.sectorSample, head, next, prev, Sample.value]⟩

private def signWalk {k r : ℕ} {p : Columns k} (kernel : RootKernel) (cover : VerifiedCover p r)
    (i : Cell r) (stage : Stage) (j : Fin k) :
    Plan { sign : SignType // sign = cover.cellSigns i j } :=
  match i with
  | .inl root =>
    if member : cover.localCount root j = 1 then
      pure ⟨0, by simp [VerifiedCover.cellSigns, VerifiedCover.sectionSigns, member]⟩
    else do
      let record := cover.records root
      let sign ← kernel.sign stage (p j) (.midpoint record.lo record.hi)
      pure ⟨sign.val, by
        simpa [VerifiedCover.cellSigns, VerifiedCover.sectionSigns, member, Isolator.midpoint,
          Sample.value, record] using sign.property⟩
  | .inr sector => do
    let recipe := sectorRecipe cover sector
    let sign ← kernel.sign stage (p j) recipe.val
    pure ⟨sign.val, by
      simpa [VerifiedCover.cellSigns, VerifiedCover.sectorSigns, recipe.property] using sign.property⟩

/-- Caller-declared upper bounds for one predicate evaluation. Scratch slots are in
addition to the retained replay data and the cell's live sign vector. -/
structure PredicateCost where
  extraWork : ℕ
  bits : ℕ := 0
  slots : ℕ := 0

private def testCell {k r : ℕ} {p : Columns k} (kernel : RootKernel) (cover : VerifiedCover p r)
    (accept : (Fin k → SignType) → Bool) (cost : PredicateCost) (i : Cell r) (index : ℕ) :
    Plan { ok : Bool // ok = accept (cover.cellSigns i) } :=
  let stage := Stage.cell index
  -- A section uses at most four reads. A sector uses at most two records and one column.
  .step { stage := stage, extraWork := 4 * k, slots := k } fun () =>
    Plan.inArena k do
      let signs ← Plan.collect (signWalk kernel cover i stage)
      Plan.perform { stage := stage, extraWork := cost.extraWork, bits := cost.bits, slots := cost.slots }
        fun () =>
        ⟨accept (fun j => (signs j).val), congrArg accept (funext fun j => (signs j).property)⟩

private theorem foldAny_correct {n : ℕ} (test : Fin n → Bool) (start : Bool) :
    Fin.foldl n (fun found i => found || test i) start = true ↔
      start = true ∨ ∃ i, test i = true := by
  induction n generalizing start with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ, ih, Fin.exists_fin_succ, Bool.or_eq_true, or_assoc]

/-- Both callers reserve the result arrays before scanning sectors and sections. -/
private def scan {k r : ℕ} {p : Columns k} (kernel : RootKernel) (cover : VerifiedCover p r)
    (accept : (Fin k → SignType) → Bool) (cost : PredicateCost) :
    Plan { ok : Bool // ok = cover.anyCell accept } := do
  let sectors ← Plan.collect fun s : Fin (r + 1) =>
    testCell kernel cover accept cost (.inr s) (2 * s.val)
  let sections ← Plan.collect fun i : Fin r =>
    testCell kernel cover accept cost (.inl i) (2 * i.val + 1)
  Plan.perform { stage := .decision, extraWork := 2 * (2 * r + 1) } fun () =>
    let found := Fin.foldl r (fun yes i => yes || (sections i).val)
      (Fin.foldl (r + 1) (fun yes s => yes || (sectors s).val) false)
    ⟨found, Bool.eq_iff_iff.mpr (by
      simp only [found, foldAny_correct, Bool.false_eq_true, false_or, VerifiedCover.anyCell,
        decide_eq_true_eq]
      constructor
      · rintro (⟨s, h⟩ | ⟨i, h⟩)
        · exact ⟨.inr s, (sectors s).property.symm.trans h⟩
        · exact ⟨.inl i, (sections i).property.symm.trans h⟩
      · rintro ⟨i, h⟩
        cases i with
        | inl i => exact Or.inr ⟨i, (sections i).property.trans h⟩
        | inr s => exact Or.inl ⟨s, (sectors s).property.trans h⟩)⟩

/-- Only a completed walk has a polarity. A fit is an existential real result. -/
inductive Decision (fit : Prop) where
  | realFit (existsFit : fit)
  | realExclusion (excludes : ¬ fit)

def Decision.isFit {fit : Prop} : Decision fit → Bool
  | .realFit _ => true
  | .realExclusion _ => false

def Decision.ofBit {fit : Prop} (bit : Bool) (checked : bit = true ↔ fit) : Decision fit :=
  if ok : bit = true then .realFit (checked.mp ok) else .realExclusion (fun h => ok (checked.mpr h))

theorem Decision.ofBit_isFit {fit : Prop} (bit : Bool) (checked : bit = true ↔ fit) :
    (ofBit bit checked).isFit = bit := by
  cases bit <;> simp [ofBit, isFit]

/-- Decide a predicate on exact column signs. The caller supplies upper bounds for the
callback's work, arithmetic width and scratch, checked before each invocation. -/
def verifyPredicate {k : ℕ} (p : Columns k) (nonzero : ∀ j, p j ≠ 0) (kernel : RootKernel)
    (e : Evidence) (accept : (Fin k → SignType) → Bool) (cost : PredicateCost) :
    Plan (Decision (∃ x : ℝ, accept (signsAt p x) = true)) :=
  withDenseArena k e.rows fun () => do
    let cover ← coverWalk p nonzero kernel e
    let result ← scan kernel cover accept cost
    have meaning : result.val = true ↔ ∃ x : ℝ, accept (signsAt p x) = true := by
      rw [result.property, cover.anyCell_correct]
    pure (Decision.ofBit result.val meaning)

def Fit {n : ℕ} (t : Transcript n) (query : Query) : Prop :=
  ∃ a z b, Domain a z ∧ t.Fits a z b ∧ query.allows (heat t.scale z)

private def convertSign : SignType → Sign
  | .neg => .neg
  | .zero => .zero
  | .pos => .pos

private theorem convertSign_real (x : ℝ) : convertSign (SignType.sign x) = sgn x := by
  rcases lt_trichotomy x 0 with neg | zero | pos
  · rw [sign_neg neg, sgn_neg neg]
    rfl
  · subst x
    simp [convertSign, BranchHeatVirtualSubstitution.sgn]
  · rw [sign_pos pos, sgn_pos pos]
    rfl

private def lookup {k : ℕ} (columns : Columns k) (c : Column) : Option (Fin k) :=
  (List.finRange k).find? fun i => decide (columns i = c.val)

/-- A resolved leaf can only read an admitted column index or a precomputed sign. -/
inductive SignInput (k : ℕ) where
  | constant (sign : Sign)
  | column (index : Fin k)

def SignInput.read {k : ℕ} (signs : Fin k → SignType) : SignInput k → Sign
  | .constant sign => sign
  | .column i => convertSign (signs i)

private def resolve {k : ℕ} (columns : Columns k) (c : Column) : SignInput k :=
  if c.val.natDegree = 0 then .constant (convertSign (SignType.sign (c.val.coeff 0))) else
  match lookup columns c with
  | none => .constant .zero
  | some i => .column i

private def readSigns {k : ℕ} (columns : Columns k) (signs : Fin k → SignType) : Oracle :=
  fun c => (resolve columns c).read signs

private theorem readSigns_correct {k : ℕ} {columns : Columns k} {program : List Requirement}
    (binds : Binds columns program) (a : ℝ) (c : Column) (used : c ∈ queriedColumns program) :
    readSigns columns (signsAt columns a) c = actual a c := by
  by_cases constant : c.val.natDegree = 0
  · have eq : value a c.val = (c.val.coeff 0 : ℝ) :=
      (congrArg (value a) (eq_C_of_natDegree_eq_zero constant)).trans (value_C _ _)
    have sign : SignType.sign (c.val.coeff 0) = SignType.sign (c.val.coeff 0 : ℝ) := by
      simp only [sign_apply, Rat.cast_pos, Rat.cast_lt_zero]
    simp only [readSigns, resolve, SignInput.read, if_pos constant, actual, eq, sign, convertSign_real]
  · unfold readSigns resolve
    rw [if_neg constant]
    cases found : lookup columns c with
    | none =>
      obtain ⟨i, eq⟩ := binds c used constant
      exact ((List.find?_eq_none.mp found i (List.mem_finRange i)) (by simp [eq])).elim
    | some i =>
      have eq := of_decide_eq_true (List.find?_some (p := fun j => decide (columns j = c.val)) found)
      have eval : realEval c.val a = value a c.val :=
        (eval₂_eq_eval_map (Rat.castHom ℝ)).symm
      simp only [SignInput.read, signsAt, eq, eval, convertSign_real, actual]

inductive IndexedExpression (k : ℕ) where
  | input (source : SignInput k)
  | first (x y z : IndexedExpression k)
  | radicalCase (d u w n : IndexedExpression k)

def IndexedExpression.run {k : ℕ} (signs : Fin k → SignType) : IndexedExpression k → Sign
  | .input source => source.read signs
  | .first x y z => lex (x.run signs) (y.run signs) (z.run signs)
  | .radicalCase d u w n => radical (d.run signs) (u.run signs) (w.run signs) (n.run signs)

private def IndexedExpression.compile {k : ℕ} (columns : Columns k) : Expression → IndexedExpression k
  | .read c => .input (resolve columns c)
  | .first x y z => .first (compile columns x) (compile columns y) (compile columns z)
  | .radicalCase d u w n => .radicalCase (compile columns d) (compile columns u)
      (compile columns w) (compile columns n)

private theorem IndexedExpression.run_compile {k : ℕ} (columns : Columns k)
    (signs : Fin k → SignType) (e : Expression) :
    (compile columns e).run signs = e.run (readSigns columns signs) := by
  induction e <;> simp [compile, run, Expression.run, readSigns, *]

inductive IndexedGuard (k : ℕ) where
  | constant (enabled : Bool)
  | nonnegative (discriminant : SignInput k)

def IndexedGuard.run {k : ℕ} (signs : Fin k → SignType) : IndexedGuard k → Bool
  | .constant enabled => enabled
  | .nonnegative d => decide (d.read signs ≠ .neg)

private noncomputable def IndexedGuard.compile {k : ℕ} (columns : Columns k) : Selector → IndexedGuard k
  | .leftTail => .constant true
  | .linear p _ => .constant (decide (p.a = 0 ∧ p.b.coeff 0 ≠ 0))
  | .quadratic p _ _ => if p.a = 0 then .constant false else
      .nonnegative (resolve columns (deltaColumn p))

private theorem IndexedGuard.run_compile {k : ℕ} (columns : Columns k) (signs : Fin k → SignType)
    (s : Selector) : (compile columns s).run signs = decide (s.guard (readSigns columns signs)) := by
  apply Bool.eq_iff_iff.mpr
  cases s with
  | leftTail => simp [compile, run, Selector.guard]
  | linear p right => simp [compile, run, Selector.guard]
  | quadratic p plus right =>
    by_cases h : p.a = 0 <;> simp [compile, run, Selector.guard, readSigns, deltaColumn, h]

structure IndexedTest (k : ℕ) where
  strict : Bool
  expression : IndexedExpression k

structure IndexedSelector (k : ℕ) where
  guard : IndexedGuard k
  tests : List (IndexedTest k)

abbrev IndexedProgram (k : ℕ) := List (IndexedSelector k)

/-- Cell replay uses sign values and strictness flags, without any rational operands. -/
def IndexedProgram.run {k : ℕ} (program : IndexedProgram k) (signs : Fin k → SignType) : Bool :=
  program.any fun s => s.guard.run signs &&
    s.tests.all (fun test => acceptBit test.strict (test.expression.run signs))

/-- The reference indexed code resolves every generated guard and arithmetic read up front. -/
noncomputable def IndexedProgram.compile {k : ℕ} (columns : Columns k)
    (program : List Requirement) : IndexedProgram k :=
  (emit program).map fun s =>
    { guard := IndexedGuard.compile columns s
      tests := program.map fun p => ⟨p.strict, IndexedExpression.compile columns (s.code p.q)⟩ }

private theorem IndexedProgram.run_compile {k : ℕ} (columns : Columns k) (program : List Requirement)
    (signs : Fin k → SignType) :
    (compile columns program).run signs = evaluate program (readSigns columns signs) := by
  simp [run, compile, evaluate, List.any_map, List.all_map, Selector.test, Function.comp_def,
    IndexedGuard.run_compile, IndexedExpression.run_compile]

private def IndexedExpression.slots {k : ℕ} : IndexedExpression k → ℕ
  | .input _ => 2
  | .first x y z => 1 + x.slots + y.slots + z.slots
  | .radicalCase d u w n => 1 + d.slots + u.slots + w.slots + n.slots

/-- Modeled storage for the retained selector records, strictness flags and sign instructions. -/
def IndexedProgram.slots {k : ℕ} (program : IndexedProgram k) : ℕ :=
  program.foldl (fun live s =>
    live + 3 + s.tests.foldl (fun count test => count + 2 + test.expression.slots) 0) 0

/-- A compiling plan must deliver the columns and the resolved code for this exact query. -/
structure Compilation {n : ℕ} (t : Transcript n) (query : Query) where
  columns : Array ℚ[X]
  columns_eq : columns = (columnList (requirements t query)).toArray
  indexed : IndexedProgram columns.size
  indexed_eq : indexed = IndexedProgram.compile (fun i => columns[i.val]'i.isLt) (requirements t query)
  codeSlots : ℕ
  codeSlots_eq : codeSlots = indexed.slots

/-- Degree-four columns use five rational coefficient slots, with two integers per coefficient. -/
def Compilation.outputSlots {n : ℕ} {t : Transcript n} {query : Query}
    (result : Compilation t query) : ℕ :=
  10 * result.columns.size + result.codeSlots

/-- The reference value for the output of a metered compiler. -/
noncomputable def Compilation.exact {n : ℕ} (t : Transcript n) (query : Query) : Compilation t query :=
  let program := requirements t query
  let columns := (columnList program).toArray
  let indexed := IndexedProgram.compile (fun i => columns[i.val]'i.isLt) program
  ⟨columns, rfl, indexed, rfl, indexed.slots, rfl⟩

/-- Linear coefficients of the floor atoms in the eliminated drop variable. -/
abbrev FloorSlopes {n : ℕ} (t : Transcript n) :=
  (j : Fin (n + 1)) →
    { slope : ℚ // slope = (C t.scale.value * (1 + C (t.reading j).change * X)).coeff 1 }

/-- The admitted widths of the rational operands used by slope reconstruction. -/
structure TranscriptWidths {n : ℕ} (t : Transcript n) where
  scale : RationalWidth t.scale.value
  change (j : Fin (n + 1)) : RationalWidth (t.reading j).change

/-- The output capacity is available before the build. Build charges request scratch beyond
the reserved slopes and output capacity. -/
structure Compiler {n : ℕ} (t : Transcript n) (query : Query) where
  outputSlots : UInt64
  build : FloorSlopes t → Plan { result : Compilation t query // result.outputSlots ≤ outputSlots.toNat }

theorem reconstructionSlots_lt_two_pow_65 (edits : ℕ) (outputSlots : UInt64)
    (bound : edits < denseDimensionLimit) : 2 * (edits + 1) + outputSlots.toNat < 2 ^ 65 := by
  have outputBound := outputSlots.toNat_lt
  norm_num [denseDimensionLimit] at bound outputBound ⊢
  omega

private theorem floorSlope_value (scale change : ℚ) :
    (C scale * (1 + C change * X)).coeff 1 = scale * change := by
  simp [coeff_C_mul, coeff_add, coeff_one]

/-- Modeled slots for the two magnitudes, two GCDs, four quotients and two products
in Lean 4.31 rational multiplication. GMP limb workspace is a native backend obligation. -/
def slopeScratchSlots : ℕ := 10

private def multiplyFloorSlope {scale change : ℚ} (stage : Stage)
    (scaleWidth : RationalWidth scale) (changeWidth : RationalWidth change) :
    Plan { slope : ℚ // slope = (C scale * (1 + C change * X)).coeff 1 } :=
  let w := scaleWidth.bits + changeWidth.bits
  -- Budget two Euclidean divisions per width bit in each GCD, plus the other integer operations.
  let extraWork := (4 * w + 10) * w * w
  Plan.perform { stage := stage, bits := w, extraWork := extraWork, slots := slopeScratchSlots }
    fun () => ⟨scale * change, (floorSlope_value scale change).symm⟩

private def compileWithFloorSlopes {n : ℕ} {t : Transcript n} {query : Query}
    (widths : TranscriptWidths t) (compiler : Compiler t query) : Plan (Compilation t query) :=
  if n < denseDimensionLimit then
    let slots := 2 * (n + 1) + compiler.outputSlots.toNat
    .step { stage := .reconstruction, slots := slots } fun () =>
      Plan.inArena slots do
        let slopes ← Plan.collect fun j : Fin (n + 1) =>
          .step ⟨.floorSlope j.val, 0, 0, 0⟩ fun () =>
            multiplyFloorSlope (.floorSlope j.val) widths.scale (widths.change j)
        let compiled ← compiler.build slopes
        pure compiled.val
  else .invalid (.shapeAdmission .edits)

/-- The new cell scan and the existing checked real decision have the same Boolean meaning. -/
private theorem admittedScan {n : ℕ} {t : Transcript n} {query : Query}
    (cover : BoundCover t query) :
    cover.checked.anyCell (fun signs => evaluate (requirements t query) (readSigns cover.columns signs)) =
      admits cover := by
  apply Bool.eq_iff_iff.mpr
  rw [cover.checked.anyCell_correct, admits_iff]
  apply exists_congr
  intro a
  rw [evaluate_congr _ _ (actual a) (fun c used => readSigns_correct cover.binding a c used),
    at_compliance]

structure Completion {n : ℕ} (t : Transcript n) (query : Query) where
  cover : BoundCover t query
  decision : Decision (Fit t query)
  agrees : decision.isFit = admits cover

/-- Admit the transcript and evidence dimensions, then reserve compiler output and slope
buffers before building. The cover stage retains the actual compiler output alongside its arrays. -/
def verifyHeat {n : ℕ} {t : Transcript n} {query : Query}
    (widths : TranscriptWidths t) (compiler : Compiler t query) (kernel : RootKernel) (e : Evidence) :
    Plan (Completion t query) :=
  if n < denseDimensionLimit then
    if e.rows < denseDimensionLimit then do
      let compiled ← compileWithFloorSlopes widths compiler
      let k := compiled.columns.size
      Plan.inArena compiled.outputSlots <| withDenseArena k e.rows fun () => do
        let cols : Columns k := fun i => compiled.columns[i.val]'i.isLt
        have nonzero : ∀ i, cols i ≠ 0 := by
          change ∀ i : Fin compiled.columns.size, compiled.columns[i.val]'i.isLt ≠ 0
          rw [compiled.columns_eq]
          intro i
          exact columnList_nonzero (requirements t query) ⟨i.val, by simpa using i.isLt⟩
        let checked ← coverWalk cols nonzero kernel e
        have binding : Binds cols (requirements t query) := by
          change Binds (fun i : Fin compiled.columns.size => compiled.columns[i.val]'i.isLt)
            (requirements t query)
          rw [compiled.columns_eq]
          intro c used nonconstant
          obtain ⟨i, found⟩ := columnList_binds (requirements t query) c used nonconstant
          exact ⟨⟨i.val, by simp⟩, found⟩
        let cover : BoundCover t query := ⟨k, cols, e.rows, checked, binding⟩
        let result ← scan kernel checked compiled.indexed.run { extraWork := compiled.codeSlots }
        have agreed : result.val = admits cover := by
          have same : compiled.indexed.run =
              fun signs => evaluate (requirements t query) (readSigns cols signs) := by
            funext signs
            rw [compiled.indexed_eq, IndexedProgram.run_compile]
          rw [result.property, same]
          exact admittedScan cover
        have meaning : result.val = true ↔ Fit t query := by
          rw [agreed, admits_iff]
          rfl
        let decision := Decision.ofBit result.val meaning
        pure ⟨cover, decision, (Decision.ofBit_isFit ..).trans agreed⟩
    else .invalid (.shapeAdmission .rows)
  else .invalid (.shapeAdmission .edits)

end Max.BranchHeatBoundedReplay
