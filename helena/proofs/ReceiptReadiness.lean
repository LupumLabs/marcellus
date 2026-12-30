import Std

set_option autoImplicit false

/-!
# Common readiness through refusal

A finite phrase has one accepted preparation block, a revealed target from a
nonempty menu, and one accepted continuation block. The same caller-supplied
policy is checked on every supplied hidden state and normal outcome. The
selector retains the entire public attempt log. This model gives no memory
bound for a compressed receipt. Epoch and canonical registry identity come
from the owner adapter. Refusal spends an attempt and can reveal a diagnostic.
Its successor retains the exact
ticket and acoustic state. A terminal report has no successor.

The model reads the canonical slot from the owner's accepted snapshot. The
Rust adapter must bind that lookup to one registry per owner epoch, populate
the slot exactly once from the admitted recipe on finalized PCM, and distinguish
snapshots whose stored projections differ. Live use also requires complete
transition support, an authentic initial ledger, and a faithful acoustic monitor.
The deadline counts accepted input frames. The attempt bound supplies no
wall-clock guarantee.

Replay with `elan run leanprover/lean4:v4.31.0 lean -DwarningAsError=true proofs/ReceiptReadiness.lean`.
-/

namespace Helena.ReceiptReadiness

structure Block where
  bytes : List UInt8
  extraFrames : Nat
  deriving DecidableEq, Repr

structure Ticket where
  start : Nat
  block : Block
  deriving DecidableEq, Repr

def Ticket.past (t : Ticket) := t.start + t.block.extraFrames + 1

structure Receipt where
  epoch : Nat
  registry : Nat
  slot : Nat
  recipe : Nat
  first : Nat
  past : Nat
  finalized : Nat
  input : Nat
  sign : Bool
  deriving DecidableEq, Repr

inductive Event
  | refused (reason : Nat)
  | accepted (emitted : Nat) (receipt : Option Receipt)
  deriving DecidableEq, Repr

structure Ledger where
  epoch : Nat
  registry : Nat
  input : Nat
  pcm : Nat
  committed : List Ticket
  history : List (Ticket × Event)
  deriving DecidableEq, Repr

def Ledger.attempt (l : Ledger) (t : Ticket) (e : Event) : Ledger :=
  let logged := {l with history := (t,e) :: l.history}
  match e with
  | .refused _ => logged
  | .accepted k _ => {logged with input := t.past, pcm := l.pcm+k, committed := t :: l.committed}

structure World where
  sound : Nat
  environment : Nat
  deriving DecidableEq, Repr

/-- The owner lookup key has no event, claimed projection or public history. -/
structure PublicationCut where
  epoch : Nat
  registry : Nat
  ticket : Ticket
  finalized : Nat
  deriving DecidableEq, Repr

def publicationCut (l : Ledger) (t : Ticket) (n : Nat) : PublicationCut :=
  ⟨l.epoch,l.registry,t,l.pcm+n⟩

inductive Edge
  | refuse (reason environment : Nat)
  | accept (emitted : Nat) (claim : Option Receipt) (world : World)
  deriving DecidableEq, Repr

def Edge.next (w : World) : Edge → World
  | .refuse _ env => {w with environment := env}
  | .accept _ _ next => next

/-- Terminal reports identify the failed ticket and protect the earlier
acknowledged boundaries. Any unreported work on failure remains unknown. -/
structure Retirement where
  epoch : Nat
  registry : Nat
  pending : Ticket
  committed : List Ticket
  inputFloor : Nat
  pcmFloor : Nat
  deriving DecidableEq, Repr

inductive Envelope | reported | unconditional deriving DecidableEq

def handles (mode : Envelope) (l : Ledger) (t : Ticket) (f : Retirement) : Bool :=
  match mode with
  | .unconditional => false
  | .reported => decide (f = ⟨l.epoch,l.registry,t,l.committed,l.input,l.pcm⟩)

structure Model where
  normal : Ledger → Ticket → World → List Edge
  faults : Ledger → Ticket → World → List Retirement
  acoustic : Nat → World → Bool
  /-- The accepted concrete owner snapshot and its registry are trusted inputs,
  separate from the untrusted receipt on the transition. -/
  registryEntry : PublicationCut → World → Nat → Option Receipt

structure Contract where
  menu : List Nat
  slot : Nat
  recipe : Nat
  first : Nat
  past : Nat
  deadline : Nat
  targetPast : Nat → Nat

structure Policy where
  prepare : Block
  continueWith : Nat → Receipt → Ledger → Block

inductive Phase | prepare | play deriving DecidableEq, Repr

structure Position where
  phase : Phase
  ledger : Ledger
  ticket : Ticket
  deriving DecidableEq, Repr

def initial (p : Policy) (l : Ledger) : Position := ⟨.prepare,l,⟨l.input,p.prepare⟩⟩

def eligible (c : Contract) (x : Position) :=
  decide (x.ticket.start = x.ledger.input ∧ x.ticket.past ≤ c.deadline)

def fitsFrontier (c : Contract) (l : Ledger) (r : Receipt) :=
  decide (r.epoch = l.epoch ∧ r.registry = l.registry ∧ r.slot = c.slot ∧ r.recipe = c.recipe ∧
    r.first = c.first ∧ r.past = c.past ∧ r.first < r.past ∧ r.past ≤ l.pcm ∧
    r.finalized = l.pcm ∧ r.input = l.input)

/-- The occurrence belongs to the contract, so the lookup key is independent
of the report. Only the canonical stored value may enter the public history. -/
def resolve (m : Model) (c : Contract) (l : Ledger) (t : Ticket) (n : Nat) (next : World)
    (claim : Receipt) : Option Receipt := do
  let stored ← m.registryEntry (publicationCut l t n) next c.slot
  if claim = stored ∧ fitsFrontier c (l.attempt t (.accepted n none)) stored = true then
    return stored
  else none

theorem resolve_iff (m : Model) (c : Contract) (l : Ledger) (t : Ticket) (n : Nat) (next : World)
    (claim r : Receipt) : resolve m c l t n next claim = some r ↔
      m.registryEntry (publicationCut l t n) next c.slot = some r ∧ claim = r ∧
      fitsFrontier c (l.attempt t (.accepted n none)) r = true := by
  cases found : m.registryEntry (publicationCut l t n) next c.slot with
  | none => simp [resolve,found]
  | some stored =>
    by_cases good : claim = stored ∧ fitsFrontier c (l.attempt t (.accepted n none)) stored = true
    · simp [resolve,found,good]
      rintro rfl
      exact good.2
    · simp [resolve,found,good]
      rintro rfl
      intro equal
      exact Bool.eq_false_iff.mpr (fun valid => good ⟨equal,valid⟩)

/-- An accepted edge can report a value, but publication exposes only the
record returned by resolve. A malformed acceptance blocks the certificate and
provides no public receipt. It cannot be retried as a preflight refusal. -/
def observe (m : Model) (c : Contract) (l : Ledger) (t : Ticket) : Edge → Option Event
  | .refuse reason _ => some (.refused reason)
  | .accept n none _ => some (.accepted n none)
  | .accept n (some claim) next =>
    (resolve m c l t n next claim).map (fun stored => .accepted n (some stored))

theorem observes_issued_iff (m : Model) (c : Contract) (l : Ledger) (t : Ticket) (n : Nat)
    (next : World) (claim r : Receipt) :
    observe m c l t (.accept n (some claim) next) = some (.accepted n (some r)) ↔
      m.registryEntry (publicationCut l t n) next c.slot = some r ∧ claim = r ∧
      fitsFrontier c (l.attempt t (.accepted n none)) r = true := by
  rw [← resolve_iff]
  cases found : resolve m c l t n next claim <;> simp [observe,found]

inductive After | again (next : Position) | complete | invalid deriving DecidableEq, Repr

private def route (c : Contract) (p : Policy) (goal : Nat) (x : Position) : Option Event → After
  | none => .invalid
  | some event =>
    let l := x.ledger.attempt x.ticket event
    match event with
    | .refused _ => .again {x with ledger := l}
    | .accepted _ receipt =>
      match x.phase with
      | .play => if c.targetPast goal ≤ l.pcm then .complete else .invalid
      | .prepare =>
        match receipt with
        | none => .invalid
        | some r => .again ⟨.play,l,⟨l.input,p.continueWith goal r l⟩⟩

/-- Only an owner-resolved preparation receipt reaches the selector. Retries
keep the pending ticket. -/
def dispatch (m : Model) (c : Contract) (p : Policy) (goal : Nat) (x : Position) (e : Edge) : After :=
  route c p goal x (observe m c x.ledger x.ticket e)

/-- Once authenticated, the same stored record is passed to the public
selector and logged on the accepted edge. -/
theorem selects_issued (m : Model) (c : Contract) (p : Policy) (g : Nat) (l : Ledger)
    (t : Ticket) (n : Nat) (next : World) (claim r : Receipt)
    (issued : observe m c l t (.accept n (some claim) next) = some (.accepted n (some r))) :
    m.registryEntry (publicationCut l t n) next c.slot = some r ∧
    r.recipe = c.recipe ∧ claim.sign = r.sign ∧
    dispatch m c p g ⟨.prepare,l,t⟩ (.accept n (some claim) next) =
      (let accepted := l.attempt t (.accepted n (some r))
       .again ⟨.play,accepted,⟨accepted.input,p.continueWith g r accepted⟩⟩) := by
  obtain ⟨stored,same,valid⟩ := (observes_issued_iff ..).mp issued
  simp only [fitsFrontier,decide_eq_true_eq] at valid
  refine ⟨stored,valid.2.2.2.1,congrArg Receipt.sign same,?_⟩
  simp [dispatch,issued,route]

theorem changed_projection_rejected (m : Model) (c : Contract) (p : Policy) (g : Nat) (x : Position)
    (n : Nat) (next : World) (claim stored : Receipt)
    (canonical : m.registryEntry (publicationCut x.ledger x.ticket n) next c.slot = some stored)
    (changed : claim.sign ≠ stored.sign) :
    dispatch m c p g x (.accept n (some claim) next) = .invalid := by
  have different : claim ≠ stored := fun same => changed (congrArg Receipt.sign same)
  simp [dispatch,observe,resolve,canonical,different,route]

theorem refusal_frozen (m : Model) (c : Contract) (p : Policy) (g : Nat) (x : Position)
    (w : World) (reason env : Nat) :
    dispatch m c p g x (.refuse reason env) = .again {x with ledger := x.ledger.attempt x.ticket (.refused reason)} ∧
    (x.ledger.attempt x.ticket (.refused reason)).input = x.ledger.input ∧
    (x.ledger.attempt x.ticket (.refused reason)).pcm = x.ledger.pcm ∧
    (Edge.next w (.refuse reason env)).sound = w.sound := ⟨rfl,rfl,rfl,rfl⟩

def branch (acoustic : World → Bool) (recur : Position → World → Bool) (w : World) :
    After → Bool
  | .again x => recur x w
  | .complete => acoustic w
  | .invalid => false

/-- Rank is remaining attempts across the whole phrase. An attempt with no
normal successor cannot discharge the obligation, even if it always retires. -/
def node (m : Model) (c : Contract) (p : Policy) (mode : Envelope) (g : Nat) :
    Nat → Position → World → Bool
  | 0, _, _ => false
  | k+1, x, w =>
    let normal := m.normal x.ledger x.ticket w
    eligible c x && !normal.isEmpty &&
      (m.faults x.ledger x.ticket w).all (handles mode x.ledger x.ticket) &&
      normal.all (fun e => branch (m.acoustic g) (node m c p mode g k) (e.next w)
        (dispatch m c p g x e))

theorem node_iff (m : Model) (c : Contract) (p : Policy) (mode : Envelope)
    (g k : Nat) (x : Position) (w : World) :
    node m c p mode g (k+1) x w = true ↔
      eligible c x = true ∧ m.normal x.ledger x.ticket w ≠ [] ∧
      (∀ f ∈ m.faults x.ledger x.ticket w, handles mode x.ledger x.ticket f = true) ∧
      ∀ e ∈ m.normal x.ledger x.ticket w,
        branch (m.acoustic g) (node m c p mode g k) (e.next w) (dispatch m c p g x e) = true := by
  simp [node, List.all_eq_true, and_assoc]

def ready (m : Model) (c : Contract) (p : Policy) (mode : Envelope) (k : Nat)
    (l : Ledger) (support : List World) :=
  !support.isEmpty && !c.menu.isEmpty && support.all (fun w =>
    c.menu.all (fun g => node m c p mode g k (initial p l) w))

theorem ready_iff (m : Model) (c : Contract) (p : Policy) (mode : Envelope) (k : Nat)
    (l : Ledger) (support : List World) :
    ready m c p mode k l support = true ↔ support ≠ [] ∧ c.menu ≠ [] ∧
      ∀ w ∈ support, ∀ g ∈ c.menu, node m c p mode g k (initial p l) w = true := by
  simp [ready, List.all_eq_true, and_assoc]

/-- Maximal normal paths. Reaching the attempt limit, a bad receipt, and an
accepted acoustic miss each carry an explicit false result. -/
inductive NormalEnd (m : Model) (c : Contract) (p : Policy) (g : Nat) :
    Nat → Position → World → Bool → Prop
  | exhausted {x : Position} {w : World} : NormalEnd m c p g 0 x w false
  | illegal {k : Nat} {x : Position} {w : World} (bad : eligible c x = false) :
      NormalEnd m c p g (k+1) x w false
  | noNormal {k : Nat} {x : Position} {w : World} (empty : m.normal x.ledger x.ticket w = []) :
      NormalEnd m c p g (k+1) x w false
  | invalid {k : Nat} {x : Position} {w : World} {e : Edge}
      (ok : eligible c x = true) (edge : e ∈ m.normal x.ledger x.ticket w)
      (bad : dispatch m c p g x e = .invalid) : NormalEnd m c p g (k+1) x w false
  | finish {k : Nat} {x : Position} {w : World} {e : Edge}
      (ok : eligible c x = true) (edge : e ∈ m.normal x.ledger x.ticket w)
      (done : dispatch m c p g x e = .complete) :
      NormalEnd m c p g (k+1) x w (m.acoustic g (e.next w))
  | next {k : Nat} {x y : Position} {w : World} {e : Edge} {b : Bool}
      (ok : eligible c x = true) (edge : e ∈ m.normal x.ledger x.ticket w)
      (step : dispatch m c p g x e = .again y) (rest : NormalEnd m c p g k y (e.next w) b) :
      NormalEnd m c p g (k+1) x w b

theorem all_normal_hit (m : Model) (c : Contract) (p : Policy) (mode : Envelope) (g : Nat)
    {k : Nat} {x : Position} {w : World} {b : Bool}
    (run : NormalEnd m c p g k x w b) (ok : node m c p mode g k x w = true) : b = true := by
  induction run with
  | exhausted => contradiction
  | illegal bad => exact False.elim (Bool.noConfusion (bad.symm.trans ((node_iff ..).mp ok).1))
  | noNormal empty => exact False.elim (((node_iff ..).mp ok).2.1 empty)
  | invalid _ member bad =>
    have h := ((node_iff ..).mp ok).2.2.2 _ member
    simp [bad,branch] at h
  | finish _ member done => simpa [done,branch] using ((node_iff ..).mp ok).2.2.2 _ member
  | next _ member step _ ih => exact ih (by simpa [step,branch] using ((node_iff ..).mp ok).2.2.2 _ member)

theorem some_normal_hit (m : Model) (c : Contract) (p : Policy) (mode : Envelope) (g k : Nat)
    (x : Position) (w : World) (ok : node m c p mode g k x w = true) : NormalEnd m c p g k x w true := by
  induction k generalizing x w with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨legal,nonempty,_,all⟩ := (node_iff ..).mp ok
    obtain ⟨e,member⟩ := List.exists_mem_of_ne_nil _ nonempty
    have h := all e member
    cases step : dispatch m c p g x e with
    | invalid => simp [step,branch] at h
    | complete =>
      have hit : m.acoustic g (e.next w) = true := by simpa [step,branch] using h
      exact hit ▸ NormalEnd.finish legal member step
    | again y => exact .next legal member step (ih _ _ (by simpa [step,branch] using h))

/-- A terminal path traverses normal prefixes of the very same strategy. The
record has no outgoing edge and is never a normal acoustic completion. -/
inductive TerminalAt (m : Model) (c : Contract) (p : Policy) (g : Nat) :
    Nat → Position → World → Position → Retirement → Prop
  | here {k : Nat} {x : Position} {w : World} {f : Retirement}
      (ok : eligible c x = true) (fault : f ∈ m.faults x.ledger x.ticket w) :
      TerminalAt m c p g (k+1) x w x f
  | later {k : Nat} {x y atCut : Position} {w : World} {e : Edge} {f : Retirement}
      (ok : eligible c x = true) (edge : e ∈ m.normal x.ledger x.ticket w)
      (step : dispatch m c p g x e = .again y)
      (rest : TerminalAt m c p g k y (e.next w) atCut f) :
      TerminalAt m c p g (k+1) x w atCut f

theorem terminal_audited (m : Model) (c : Contract) (p : Policy) (mode : Envelope) (g : Nat)
    {k : Nat} {x atCut : Position} {w : World} {f : Retirement}
    (path : TerminalAt m c p g k x w atCut f) (ok : node m c p mode g k x w = true) :
    handles mode atCut.ledger atCut.ticket f = true := by
  induction path with
  | here _ fault => exact ((node_iff ..).mp ok).2.2.1 _ fault
  | later _ member step _ ih => exact ih (by simpa [step,branch] using ((node_iff ..).mp ok).2.2.2 _ member)

/-- Exact public posterior for one known attempted ticket and its returned event.
Duplicates do not affect support membership. -/
def post (m : Model) (c : Contract) (l : Ledger) (t : Ticket) (prior : List World) (observed : Event) :=
  prior.flatMap (fun w =>
    ((m.normal l t w).filter (fun e => observe m c l t e == some observed)).map (Edge.next w))

theorem mem_post (m : Model) (c : Contract) (l : Ledger) (t : Ticket) (prior : List World)
    (observed : Event) (after : World) :
    after ∈ post m c l t prior observed ↔ ∃ w ∈ prior, ∃ e ∈ m.normal l t w,
      observe m c l t e = some observed ∧ e.next w = after := by
  simp [post, List.mem_flatMap, List.mem_map, and_assoc]

/-- Local conditions for transporting one named menu and one fixed public policy.
The relation can depend on its public node and goal. A terminal match preserves
the report. A normal match compares the events each model obtained from its
own canonical registry. Equal raw reports alone cannot discharge this check. -/
structure Cover (actual reference : Model) (c : Contract) (p : Policy) where
  relates : Nat → Position → World → World → Prop
  progress : ∀ g ∈ c.menu, ∀ x a r, relates g x a r →
    reference.normal x.ledger x.ticket r ≠ [] → actual.normal x.ledger x.ticket a ≠ []
  normal : ∀ g ∈ c.menu, ∀ x a r, relates g x a r → ∀ e ∈ actual.normal x.ledger x.ticket a,
    ∃ f ∈ reference.normal x.ledger x.ticket r,
      observe actual c x.ledger x.ticket e = observe reference c x.ledger x.ticket f ∧
      (∀ y, dispatch actual c p g x e = .again y → relates g y (e.next a) (f.next r)) ∧
      (dispatch actual c p g x e = .complete → reference.acoustic g (f.next r) = true →
        actual.acoustic g (e.next a) = true)
  faults : ∀ g ∈ c.menu, ∀ x a r, relates g x a r → ∀ f ∈ actual.faults x.ledger x.ticket a,
    f ∈ reference.faults x.ledger x.ticket r

theorem node_transports {actual reference : Model} {c : Contract} {p : Policy}
    (cover : Cover actual reference c p) (mode : Envelope)
    (g : Nat) (inMenu : g ∈ c.menu) (k : Nat) (x : Position) (a r : World)
    (related : cover.relates g x a r) (ok : node reference c p mode g k x r = true) :
    node actual c p mode g k x a = true := by
  induction k generalizing x a r with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨legal,nonempty,safe,all⟩ := (node_iff ..).mp ok
    refine (node_iff ..).mpr ⟨legal,cover.progress g inMenu x a r related nonempty,?_,?_⟩
    · intro f member
      exact safe f (cover.faults g inMenu x a r related f member)
    · intro e member
      obtain ⟨f,supported,same,later,finish⟩ := cover.normal g inMenu x a r related e member
      have h := all f supported
      have routed : dispatch actual c p g x e = dispatch reference c p g x f :=
        congrArg (route c p g x) same
      rw [← routed] at h
      cases step : dispatch actual c p g x e with
      | invalid => simp [step,branch] at h
      | complete => exact finish step (by simpa [step,branch] using h)
      | again y => exact ih _ _ _ (later y step) (by simpa [step,branch] using h)

theorem ready_transports {actual reference : Model} {c : Contract} {p : Policy}
    (cover : Cover actual reference c p) (mode : Envelope) (k : Nat) (l : Ledger)
    (actualStates referenceStates : List World) (nonempty : actualStates ≠ [])
    (initialCover : ∀ a ∈ actualStates, ∃ r ∈ referenceStates,
      ∀ g ∈ c.menu, cover.relates g (initial p l) a r)
    (ok : ready reference c p mode k l referenceStates = true) :
    ready actual c p mode k l actualStates = true := by
  obtain ⟨_,menu,all⟩ := (ready_iff ..).mp ok
  refine (ready_iff ..).mpr ⟨nonempty,menu,?_⟩
  intro a member g inMenu
  obtain ⟨r,hr,related⟩ := initialCover a member
  exact node_transports cover mode g inMenu k _ a r (related g inMenu) (all r hr g inMenu)

theorem certified_phrase (m : Model) (c : Contract) (p : Policy) (mode : Envelope) (k : Nat)
    (l : Ledger) (states : List World) (ok : ready m c p mode k l states = true) :
    states ≠ [] ∧ c.menu ≠ [] ∧ ∀ w ∈ states, ∀ g ∈ c.menu,
      NormalEnd m c p g k (initial p l) w true ∧
      (∀ b, NormalEnd m c p g k (initial p l) w b → b = true) ∧
      ∀ y f, TerminalAt m c p g k (initial p l) w y f → handles mode y.ledger y.ticket f = true := by
  obtain ⟨nonempty,menu,all⟩ := (ready_iff ..).mp ok
  refine ⟨nonempty,menu,?_⟩
  intro w member g inMenu
  have result := all w member g inMenu
  exact ⟨some_normal_hit m c p mode g k _ w result, fun _ run => all_normal_hit m c p mode g run result,
    fun _ _ path => terminal_audited m c p mode g path result⟩

/-- A concrete normal preparation path to its first accepted, valid read.
There is no target argument. Refusals consume credits and preserve the ticket. -/
inductive Reveal (m : Model) (c : Contract) :
    Nat → Ledger → Ticket → World → Nat → Ledger → Receipt → World → Prop
  | accepted {k n : Nat} {l : Ledger} {t : Ticket} {w next : World} {claim r : Receipt}
      (legal : eligible c ⟨.prepare,l,t⟩ = true)
      (edge : Edge.accept n (some claim) next ∈ m.normal l t w)
      (valid : resolve m c l t n next claim = some r) :
      Reveal m c (k+1) l t w k (l.attempt t (.accepted n (some r))) r next
  | refused {k left reason env : Nat} {l atCut : Ledger} {t : Ticket} {w next : World} {r : Receipt}
      (legal : eligible c ⟨.prepare,l,t⟩ = true)
      (edge : Edge.refuse reason env ∈ m.normal l t w)
      (rest : Reveal m c k (l.attempt t (.refused reason)) t {w with environment := env} left atCut r next) :
      Reveal m c (k+1) l t w left atCut r next

theorem reaches_reveal (m : Model) (c : Contract) (p : Policy) (mode : Envelope) (g k : Nat)
    (l : Ledger) (t : Ticket) (w : World) (ok : node m c p mode g k ⟨.prepare,l,t⟩ w = true) :
    ∃ left atCut r next, Reveal m c k l t w left atCut r next := by
  induction k generalizing l t w with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨legal,nonempty,_,all⟩ := (node_iff ..).mp ok
    obtain ⟨e,member⟩ := List.exists_mem_of_ne_nil _ nonempty
    have h := all e member
    cases e with
    | refuse reason env =>
      obtain ⟨left,atCut,r,next,path⟩ := ih _ _ _ h
      exact ⟨left,atCut,r,next,.refused legal member path⟩
    | accept n receipt next =>
      cases receipt with
      | none => simp [dispatch,observe,route,branch] at h
      | some claim =>
        cases valid : resolve m c l t n next claim with
        | some r => exact ⟨k,_,r,next,.accepted legal member valid⟩
        | none => simp [dispatch,observe,route,branch,valid] at h

theorem after_reveal {m : Model} {c : Contract} {k left : Nat} {l atCut : Ledger}
    {t : Ticket} {w next : World} {r : Receipt}
    (path : Reveal m c k l t w left atCut r next)
    (p : Policy) (mode : Envelope) (g : Nat) (ok : node m c p mode g k ⟨.prepare,l,t⟩ w = true) :
    node m c p mode g left ⟨.play,atCut,⟨atCut.input,p.continueWith g r atCut⟩⟩ next = true := by
  induction path with
  | accepted _ member valid =>
    simpa [dispatch,observe,route,Edge.next,valid,branch] using ((node_iff ..).mp ok).2.2.2 _ member
  | refused _ member _ ih => exact ih (((node_iff ..).mp ok).2.2.2 _ member)

theorem common_menu_at_every_reveal {m : Model} {c : Contract} {p : Policy} {mode : Envelope}
    {k : Nat} {l : Ledger} {states : List World}
    (ok : ready m c p mode k l states = true)
    (w : World) (member : w ∈ states) :
    (∃ left atCut r next, Reveal m c k l ⟨l.input,p.prepare⟩ w left atCut r next) ∧
    ∀ left atCut r next, Reveal m c k l ⟨l.input,p.prepare⟩ w left atCut r next →
      ∀ g ∈ c.menu, node m c p mode g left ⟨.play,atCut,⟨atCut.input,p.continueWith g r atCut⟩⟩ next = true := by
  obtain ⟨_,nonempty,all⟩ := (ready_iff ..).mp ok
  obtain ⟨g,hg⟩ := List.exists_mem_of_ne_nil _ nonempty
  exact ⟨reaches_reveal m c p mode g k l _ w (all w member g hg),
    fun _ _ _ _ path choice inMenu => after_reveal path p mode choice (all w member choice inMenu)⟩

namespace Examples

private def attack : Block := ⟨[7],3⟩
private def low : Block := ⟨[11],3⟩
private def high : Block := ⟨[19],3⟩
private def hazard : Block := ⟨[99],3⟩
private def start : Ledger := ⟨10,77,0,0,[],[]⟩
private def phrase : Contract := ⟨[0,1],5,3,0,1,8,fun _ => 6⟩
private def worlds : List World := [⟨0,0⟩,⟨1,0⟩]
private def player : Policy :=
  ⟨attack,fun goal r _ => if (goal == 1) != r.sign then high else low⟩

private def storedAt (cut : PublicationCut) (sign : Bool) : Receipt :=
  ⟨cut.epoch,cut.registry,5,3,0,1,cut.finalized,cut.ticket.past,sign⟩

private def stamp (l : Ledger) (t : Ticket) := storedAt (publicationCut l t 2)

/-- The attack is the only admitted preparation. A continuation first refuses
with an informative mode diagnostic. Its retry accepts. Whether the original
choice can exploit the mode depends on the earlier preparation read. -/
private def instrument (revealMode : Bool) (tail : Nat) : Model where
  normal l t w :=
    if l.committed.isEmpty then
      if t.block = attack then [.accept 2 (some (stamp l t (revealMode && w.sound == 1))) w] else []
    else if t.block = low ∨ t.block = high then
      if w.environment = 0 then [.refuse w.sound 1]
      else [.accept tail none ⟨if t.block = low then w.sound else 1-w.sound,w.environment⟩]
    else []
  faults _ _ _ := []
  acoustic g w := g == w.sound
  registryEntry cut next slot :=
    if cut.ticket.block = attack ∧ slot = 5 then some (storedAt cut (revealMode && next.sound == 1))
    else none

private def attackTicket : Ticket := ⟨0,attack⟩
private def sameRead := stamp start attackTicket false
private def revealLedger := start.attempt attackTicket (.accepted 2 (some sameRead))
private def playing (b : Block) : Position := ⟨.play,revealLedger,⟨4,b⟩⟩
private def afterRefusal (diagnostic : Nat) (b : Block) : Position :=
  ⟨.play,revealLedger.attempt (playing low).ticket (.refused diagnostic),⟨4,b⟩⟩

theorem posterior_and_frozen_counterexample :
    post (instrument false 4) phrase revealLedger (playing low).ticket worlds (.refused 0) = [⟨0,1⟩] ∧
    post (instrument false 4) phrase revealLedger (playing low).ticket worlds (.refused 1) = [⟨1,1⟩] ∧
    dispatch (instrument false 4) phrase player 0 (playing low) (.refuse 1 1) = .again (afterRefusal 1 low) ∧
    dispatch (instrument false 4) phrase player 0 (playing low) (.refuse 1 1) ≠ .again (afterRefusal 1 high) ∧
    node (instrument false 4) phrase player .reported 0 1 (afterRefusal 0 low) ⟨0,1⟩ = true ∧
    node (instrument false 4) phrase player .reported 0 1 (afterRefusal 1 high) ⟨1,1⟩ = true ∧
    node (instrument false 4) phrase player .reported 0 1 (afterRefusal 1 low) ⟨1,1⟩ = false := by
  decide +kernel

/-- At the common reveal even a selector with the entire retained public log
must submit a single ticket. Every admissible ticket loses in one mode. -/
private theorem frozen_choice_loses (p : Policy) (b : Block) :
    ¬ (node (instrument false 4) phrase p .reported 0 2 (playing b) ⟨0,0⟩ = true ∧
      node (instrument false 4) phrase p .reported 0 2 (playing b) ⟨1,0⟩ = true) := by
  rintro ⟨left,right⟩
  by_cases isLow : b = low
  · subst b
    change false = true at right
    contradiction
  by_cases isHigh : b = high
  · subst b
    change false = true at left
    contradiction
  have empty : (instrument false 4).normal (playing b).ledger (playing b).ticket ⟨0,0⟩ = [] := by
    simp [instrument,playing,revealLedger,Ledger.attempt,start,isLow,isHigh]
  exact ((node_iff ..).mp left).2.1 empty

theorem no_legal_blind_policy (p : Policy) :
    ready (instrument false 4) phrase p .reported 3 start worlds = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have all := ((ready_iff ..).mp ok).2.2
  have atZero := all ⟨0,0⟩ (by decide +kernel) 0 (by decide +kernel)
  by_cases first : p.prepare = attack
  · have cont (w : World) (member : w ∈ worlds) :
        node (instrument false 4) phrase p .reported 0 2 (playing (p.continueWith 0 sameRead revealLedger)) w = true := by
      have h := ((node_iff ..).mp (all w member 0 (by decide +kernel))).2.2.2
      let e := Edge.accept 2 (some sameRead) w
      have possible : e ∈ (instrument false 4).normal (initial p start).ledger (initial p start).ticket w := by
        simp [e,instrument,initial,start,first,sameRead,attackTicket,stamp]
      have chosen := h e possible
      have entry : initial p start = ⟨.prepare,start,attackTicket⟩ := by simp [initial,start,attackTicket,first]
      rw [entry] at chosen
      exact chosen
    exact frozen_choice_loses p _ ⟨cont ⟨0,0⟩ (by decide +kernel),cont ⟨1,0⟩ (by decide +kernel)⟩
  · have empty : (instrument false 4).normal (initial p start).ledger (initial p start).ticket ⟨0,0⟩ = [] := by
      simp [instrument,initial,start,first]
    exact ((node_iff ..).mp atZero).2.1 empty

/-- The same diagnostic is actionable when it arrives during preparation and
the frozen attack subsequently succeeds. Both attack receipts have sign false. -/
private def earlyDiagnostic : Model :=
  {instrument false 4 with normal := fun l t w =>
    if l.committed.isEmpty && t.block == attack then
      if w.environment = 0 then [.refuse w.sound 1]
      else [.accept 2 (some (stamp l t false)) {w with environment := 0}]
    else (instrument false 4).normal l t w}

private def listeningPlayer : Policy :=
  {player with continueWith := fun goal _ l =>
    let positive := l.history.any (fun entry => entry.2 == .refused 1)
    if (goal == 1) != positive then high else low}

theorem informative_refusal_can_help_after_acceptance :
    ready earlyDiagnostic phrase listeningPlayer .reported 4 start worlds = true ∧
    ready earlyDiagnostic phrase listeningPlayer .reported 3 start worlds = false ∧
    ready earlyDiagnostic phrase player .reported 4 start worlds = false := by decide +kernel

theorem useful_read_and_attempt_bound :
    (sameRead.past,sameRead.finalized,sameRead.input) = (1,2,4) ∧
    ready (instrument true 4) phrase player .reported 3 start worlds = true ∧
    ready (instrument true 4) phrase player .reported 2 start worlds = false ∧
    ready (instrument true 3) phrase player .reported 3 start worlds = false ∧
    ready (instrument true 4) {phrase with deadline := 7} player .reported 3 start worlds = false := by
  decide +kernel

theorem identical_acceptance_can_miss :
    let m := instrument true 4
    let x := afterRefusal 1 low
    observe m phrase x.ledger x.ticket (.accept 4 none ⟨0,1⟩) =
      observe m phrase x.ledger x.ticket (.accept 4 none ⟨1,1⟩) ∧
    dispatch m phrase player 0 x (.accept 4 none ⟨0,1⟩) = .complete ∧
    dispatch m phrase player 0 x (.accept 3 none ⟨0,1⟩) = .invalid ∧
    (instrument true 4).acoustic 0 ⟨0,1⟩ = true ∧ (instrument true 4).acoustic 0 ⟨1,1⟩ = false := by
  decide +kernel

theorem foreign_registry_and_occurrence :
    let other := {sameRead with registry := 78}
    let next := {sameRead with slot := 6}
    let m := instrument false 4
    let resolveHere := resolve m phrase start attackTicket 2 ⟨0,0⟩
    other.sign = sameRead.sign ∧ other.epoch = sameRead.epoch ∧ other.slot = sameRead.slot ∧
    resolveHere sameRead = some sameRead ∧ resolveHere other = none ∧ resolveHere next = none ∧
    dispatch m phrase player 0 (initial player start) (.accept 2 (some other) ⟨0,0⟩) = .invalid := by
  decide +kernel

private def changeReports (m : Model) (f : Receipt → Receipt) : Model :=
  {m with normal := fun l t w => (m.normal l t w).map (fun e => match e with
    | .accept n (some r) next => .accept n (some (f r)) next
    | other => other)}

private def changeStore (m : Model) (f : Option Receipt → Option Receipt) : Model :=
  {m with registryEntry := fun cut next slot => f (m.registryEntry cut next slot)}

private def flip (r : Receipt) := {r with sign := !r.sign}

theorem claim_and_store_are_independent :
    let m := instrument false 4
    let flipped := flip sameRead
    let wrongRecipe := {sameRead with recipe := 4}
    let foreign := {sameRead with registry := 78}
    let here := fun model r => resolve model phrase start attackTicket 2 ⟨0,0⟩ r
    fitsFrontier phrase revealLedger flipped = true ∧
    here m sameRead = some sameRead ∧ here m flipped = none ∧ here m wrongRecipe = none ∧
    here (changeStore m (fun _ => none)) sameRead = none ∧
    here (changeStore m (fun _ => some wrongRecipe)) wrongRecipe = none ∧
    foreign.sign = sameRead.sign ∧ here (changeStore m (fun _ => some foreign)) foreign = none := by
  decide +kernel

/-- Changing only the reported projection eliminates every published preparation
receipt. Changing only the authoritative stored projection leaves the raw edge
list identical, but also invalidates that preparation. -/
theorem published_events_govern_support :
    let owner := instrument true 4
    let swapped := changeReports owner flip
    let wrongStore := changeStore owner (Option.map flip)
    let e := Edge.accept 2 (some sameRead) ⟨0,0⟩
    wrongStore.normal start attackTicket ⟨0,0⟩ = owner.normal start attackTicket ⟨0,0⟩ ∧
    observe owner phrase start attackTicket e = some (.accepted 2 (some sameRead)) ∧
    observe wrongStore phrase start attackTicket e = none ∧
    post owner phrase start attackTicket worlds (.accepted 2 (some sameRead)) = [⟨0,0⟩] ∧
    post swapped phrase start attackTicket worlds (.accepted 2 (some (flip sameRead))) = [] ∧
    ready owner phrase player .reported 3 start worlds = true ∧
    ready swapped phrase player .reported 3 start worlds = false ∧
    ready wrongStore phrase player .reported 3 start worlds = false := by decide +kernel

private def receiptOfFault (l : Ledger) (t : Ticket) : Retirement :=
  ⟨l.epoch,l.registry,t,l.committed,l.input,l.pcm⟩

private def withFaults (m : Model) (foreign : Bool) : Model :=
  {m with faults := fun l t _ =>
    let f := receiptOfFault l t
    [if foreign then {f with registry := l.registry+1} else f]}

theorem retirement_is_separate :
    ready (withFaults (instrument true 4) false) phrase player .reported 3 start worlds = true ∧
    ready (withFaults (instrument true 4) false) phrase player .unconditional 3 start worlds = false ∧
    ready (withFaults (instrument true 4) true) phrase player .reported 3 start worlds = false ∧
    ready (instrument true 4) {phrase with menu := []} player .reported 3 start worlds = false ∧
    ready (instrument true 4) phrase player .reported 3 start [] = false := by decide +kernel

private def temptation : Model :=
  {instrument true 4 with faults := fun l t _ => if t.block = hazard then [receiptOfFault l t] else []}

theorem choosing_only_retirement_loses :
    let t : Ticket := ⟨0,hazard⟩
    (temptation.normal start t ⟨1,0⟩).all (fun _ => false) = true ∧
    temptation.faults start t ⟨1,0⟩ = [receiptOfFault start t] ∧
    handles .reported start t (receiptOfFault start t) = true ∧
    ready temptation phrase {player with prepare := hazard} .reported 3 start worlds = false ∧
    ready temptation phrase player .reported 3 start worlds = true := by decide +kernel

private def starvesRight : Model :=
  {withFaults (instrument true 4) false with normal := fun l t w =>
    if l.committed.isEmpty && w.sound == 1 then [] else (instrument true 4).normal l t w}

theorem pooled_successors_do_not_establish_progress :
    (worlds.flatMap (starvesRight.normal start attackTicket)).isEmpty = false ∧
    starvesRight.normal start attackTicket ⟨1,0⟩ = [] ∧
    ready starvesRight phrase player .reported 3 start worlds = false ∧
    ready starvesRight phrase player .reported 3 start [⟨0,0⟩] = true := by decide +kernel

private def zeroMenu := {phrase with menu := [0]}
private def onlyZeroSounds : Model :=
  {instrument true 4 with acoustic := fun g w => (g == 0) && (instrument true 4).acoustic g w}

private def zeroCover : Cover onlyZeroSounds (instrument true 4) zeroMenu player where
  relates _ _ a r := a = r
  progress _ _ _ _ _ eq possible := eq ▸ possible
  normal g member x a r eq e present := by
    cases eq
    refine ⟨e,present,rfl,fun _ _ => rfl,?_⟩
    intro _ hit
    have zero : g = 0 := List.mem_singleton.mp member
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr zero,hit⟩
  faults _ _ _ _ _ eq _ present := eq ▸ present

theorem menu_specific_transport :
    ready onlyZeroSounds zeroMenu player .reported 3 start [⟨1,0⟩] = true ∧
    ready onlyZeroSounds phrase player .reported 3 start worlds = false := by
  constructor
  · apply ready_transports zeroCover .reported 3 start _ worlds (by decide +kernel)
    · intro a member
      have isRight : a = ⟨1,0⟩ := by simpa using member
      exact ⟨a, isRight ▸ (by decide +kernel), fun _ _ => rfl⟩
    · decide +kernel
  · decide +kernel

end Examples

/-- info: 'Helena.ReceiptReadiness.observes_issued_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.ReceiptReadiness.observes_issued_iff

/-- info: 'Helena.ReceiptReadiness.selects_issued' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.ReceiptReadiness.selects_issued

/-- info: 'Helena.ReceiptReadiness.Examples.claim_and_store_are_independent' does not depend on any axioms -/
#guard_msgs in
#print axioms Helena.ReceiptReadiness.Examples.claim_and_store_are_independent

/-- info: 'Helena.ReceiptReadiness.refusal_frozen' does not depend on any axioms -/
#guard_msgs in
#print axioms Helena.ReceiptReadiness.refusal_frozen

/-- info: 'Helena.ReceiptReadiness.certified_phrase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.ReceiptReadiness.certified_phrase

/-- info: 'Helena.ReceiptReadiness.common_menu_at_every_reveal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.ReceiptReadiness.common_menu_at_every_reveal

/-- info: 'Helena.ReceiptReadiness.ready_transports' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.ReceiptReadiness.ready_transports

/-- info: 'Helena.ReceiptReadiness.Examples.no_legal_blind_policy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Helena.ReceiptReadiness.Examples.no_legal_blind_policy

/-- info: 'Helena.ReceiptReadiness.Examples.posterior_and_frozen_counterexample' does not depend on any axioms -/
#guard_msgs in
#print axioms Helena.ReceiptReadiness.Examples.posterior_and_frozen_counterexample

/-- info: 'Helena.ReceiptReadiness.Examples.informative_refusal_can_help_after_acceptance' does not depend on any axioms -/
#guard_msgs in
#print axioms Helena.ReceiptReadiness.Examples.informative_refusal_can_help_after_acceptance

end Helena.ReceiptReadiness
