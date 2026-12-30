import Std

set_option autoImplicit false

/-!
# Reusing a live timbre boundary

A directional certificate takes a shared finite catalogue of exact timed blocks.
Every original enabled block must remain attemptable after the rejoin. Every
possible rejoined outcome must match an original outcome at the same live
delivery, including refusal, retirement, finalized samples and any window that
completes. Both sides may carry different private voice states.

Clocks are relative to declared, aligned cut origins. The owner adapter must
cover every permitted outcome, model phase, slew memory and held interpolation,
and bind the same sample units, channels, clock grids and command bytes to the
model. The one signed window starts before or at the seam. Ending a trial keeps
an unfinished window open. This model never finishes a live owner to score it.

Tests may read the entire modeled public log. A restricted controller can
compose its authorized observation projection with its decision rule. Matching
logs preserves that projection. Native issuance identity and authority remain
properties of the owner adapter.
-/

namespace Helena.TimbreRejoin

structure Reading where
  /-- Exclusive sample offset within the emission that completed this read. -/
  offset : Nat
  signedSum : Int
  deriving DecidableEq, Repr

inductive Window
  | clear
  | due (additional : Nat) (partialSum : Int)
  deriving DecidableEq, Repr

def Window.need : Window → Nat | .clear => 0 | .due k _ => k+1

private def later (r : Reading) : Reading := {r with offset := r.offset+1}

def feed (w : Window) : List Int → Window × Option Reading
  | [] => (w,none)
  | a :: more =>
    match w with
    | .clear => (.clear,none)
    | .due 0 prior => (.clear,some ⟨1,prior+a⟩)
    | .due (k+1) prior =>
      let (next,r) := feed (.due k (prior+a)) more
      (next,r.map later)

private theorem completes (k : Nat) (prior : Int) (pcm : List Int) (enough : k+1 ≤ pcm.length) :
    feed (.due k prior) pcm = (.clear,some ⟨k+1,prior+(pcm.take (k+1)).sum⟩) := by
  induction k generalizing prior pcm with
  | zero =>
    cases pcm with
    | nil => simp at enough
    | cons a more => simp [feed]
  | succ k ih =>
    cases pcm with
    | nil => simp at enough
    | cons a more =>
      have rest : k+1 ≤ more.length := by simpa using enough
      simp [feed,ih (prior+a) more rest,later,Int.add_assoc]

/-- One common live chunk, long enough for both pending windows, distinguishes
all residuals of this monitor. The receipt includes its sample offset. -/
theorem residual_iff (a b : Window) (pcm : List Int) (ha : a.need ≤ pcm.length)
    (hb : b.need ≤ pcm.length) : (feed a pcm).2 = (feed b pcm).2 ↔ a = b := by
  have cleared : (feed .clear pcm).2 = none := by cases pcm <;> rfl
  cases a with
  | clear =>
    cases b with
    | clear => simp
    | due k s => simp [cleared,completes k s pcm hb]
  | due j s =>
    cases b with
    | clear => simp [cleared,completes j s pcm ha]
    | due k t =>
      rw [completes j s pcm ha, completes k t pcm hb]
      simp only [Option.some.injEq,Reading.mk.injEq,Window.due.injEq,Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨rfl,eq⟩
        exact ⟨rfl,by omega⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨rfl,rfl⟩

structure Block where
  bytes : List UInt8
  /-- The accepted input extent is positive and equals this field plus one. -/
  extraFrames : Nat
  deriving DecidableEq, Repr

/-- None leaves the failed attempt's final PCM unreported; some [] explicitly
confirms an empty additional report. Previously finalized packets still stand. -/
structure Fault where
  reason : Nat
  finalReport : Option (List Int)
  deriving DecidableEq, Repr

inductive Outcome (S : Type)
  | accepted (pcm : List Int) (next : S)
  | refused (reason : Nat)
  | retired (fault : Fault)
  deriving DecidableEq, Repr

abbrev Voice (S : Type) := S → Block → List (Outcome S)

structure Live (S : Type) where
  privateState : S
  window : Window
  frozen : Option Block
  deriving DecidableEq, Repr

inductive Notice
  | delivery (inputFrames : Nat) (pcm : List Int) (read : Option Reading)
  | refusal (reason : Nat)
  deriving DecidableEq, Repr

inductive Reply (S : Type)
  | more (event : Notice) (next : Live S)
  | retired (fault : Fault)
  deriving DecidableEq, Repr

variable {S T : Type}

def publish (x : Live S) (c : Block) : Outcome S → Reply S
  | .accepted pcm next =>
    let (w,r) := feed x.window pcm
    .more (.delivery (c.extraFrames+1) pcm r) ⟨next,w,none⟩
  | .refused reason => .more (.refusal reason) {x with frozen := some c}
  | .retired reason => .retired reason

def offers (v : Voice S) (x : Live S) (c : Block) : List (Reply S) :=
  if x.frozen = none ∨ x.frozen = some c then (v x.privateState c).map (publish x c) else []

def settled (x : Live S) := x.window == .clear && x.frozen.isNone

abbrev Trail := List (Block × Notice)

structure Test where
  /-- The newest public event is first. None stops on the current live prefix. -/
  choose : Trail → Option Block
  accept : Trail → Bool

private def passed (recur : Live S → Trail → Bool) (t : Trail) (c : Block) : Reply S → Bool
  | .more event x => recur x ((c,event)::t)
  | .retired _ => false

/-- All supported outcomes must complete the live test. An unavailable ticket,
an open obligation at stop, retirement or exhausted attempts cannot pass. -/
def must (voice : Voice S) (catalogue : List Block) (test : Test) :
    Nat → Live S → Trail → Bool
  | 0,x,t => (test.choose t).isNone && settled x && test.accept t
  | k+1,x,t =>
    match test.choose t with
    | none => settled x && test.accept t
    | some c =>
      let branches := offers voice x c
      catalogue.contains c && !branches.isEmpty && branches.all (passed (must voice catalogue test k) t c)

private def matching [DecidableEq S] [DecidableEq T] (pairs : List (Live S × Live T)) :
    Reply S → Reply T → Bool
  | .more e x, .more f y => e == f && pairs.contains (x,y)
  | .retired e, .retired f => e == f
  | _,_ => false

/-- Only commands possible at the original cut constrain the rejoined side.
For such a command the replacement must offer at least one reply. Every reply
must match an original outcome. Matching refusals satisfy this requirement. -/
def check [DecidableEq S] [DecidableEq T] (ref : Voice S) (act : Voice T) (catalogue : List Block)
    (pairs : List (Live S × Live T)) : Bool :=
  pairs.all fun (x,y) =>
    decide (settled x = true → settled y = true) && catalogue.all fun c =>
      let rs := offers ref x c
      let as := offers act y c
      rs.isEmpty || (!as.isEmpty && as.all (fun b => rs.any (fun a => matching pairs a b)))

private theorem local_ok [DecidableEq S] [DecidableEq T] (ref : Voice S) (act : Voice T)
    (cat : List Block) (pairs : List (Live S × Live T)) (ok : check ref act cat pairs = true)
    (x : Live S) (y : Live T) (mem : (x,y) ∈ pairs) :
    (settled x = true → settled y = true) ∧ ∀ c ∈ cat, offers ref x c ≠ [] →
    offers act y c ≠ [] ∧ ∀ b ∈ offers act y c, ∃ a ∈ offers ref x c, matching pairs a b = true := by
  have h := List.all_eq_true.mp ok (x,y) mem
  simp [List.all_eq_true,List.any_eq_true] at h
  refine ⟨fun hx => h.1.resolve_left (by simp [hx]),?_⟩
  intro c allowed enabled
  exact (h.2 c allowed).resolve_left enabled

theorem rejoin [DecidableEq S] [DecidableEq T] (ref : Voice S) (act : Voice T)
    (cat : List Block) (pairs : List (Live S × Live T)) (ok : check ref act cat pairs = true)
    (test : Test) (k : Nat) (x : Live S) (y : Live T) (mem : (x,y) ∈ pairs) (t : Trail)
    (wins : must ref cat test k x t = true) : must act cat test k y t = true := by
  induction k generalizing x y t with
  | zero =>
    have h := (local_ok ref act cat pairs ok x y mem).1
    simp [must] at wins ⊢
    exact ⟨⟨wins.1.1,h wins.1.2⟩,wins.2⟩
  | succ k ih =>
    obtain ⟨atStop,step⟩ := local_ok ref act cat pairs ok x y mem
    cases choice : test.choose t with
    | none =>
      simp [must,choice] at wins ⊢
      exact ⟨atStop wins.1,wins.2⟩
    | some c =>
      simp [must,choice,List.all_eq_true] at wins ⊢
      obtain ⟨nonempty,covered⟩ := step c wins.1.1 wins.1.2
      refine ⟨⟨wins.1.1,nonempty⟩,?_⟩
      intro b present
      obtain ⟨a,member,same⟩ := covered b present
      have h := wins.2 a member
      cases a with
      | retired => simp [passed] at h
      | more e s =>
        cases b with
        | retired => simp [matching] at same
        | more f j =>
          obtain ⟨eq,related⟩ : e = f ∧ (s,j) ∈ pairs := by simpa [matching] using same
          subst f
          exact ih _ _ related _ h

inductive Record
  | notice (value : Notice)
  | retirement (fault : Fault)
  deriving DecidableEq, Repr

/-- A finite live prefix may stop with an open window. Reported retirement is
terminal and carries the exact confirmed-or-unknown final report. -/
inductive Played (v : Voice S) : Live S → List (Block × Record) → Prop
  | stop {x : Live S} : Played v x []
  | live {x y : Live S} {c : Block} {e : Notice} {more : List (Block × Record)}
      (possible : .more e y ∈ offers v x c) (rest : Played v y more) :
      Played v x ((c,.notice e)::more)
  | retired {x : Live S} {c : Block} {f : Fault}
      (possible : .retired f ∈ offers v x c) : Played v x [(c,.retirement f)]

/-- Check whether this particular finite public record is supported. A hit
chooses one outcome per attempt, and may end with an open live obligation. -/
def possible (v : Voice S) : List (Block × Record) → Live S → Bool
  | [],_ => true
  | (c,event)::more,x => (offers v x c).any fun b => match b with
    | .more seen y => Record.notice seen == event && possible v more y
    | .retired f => Record.retirement f == event && more.isEmpty

theorem possible_iff (v : Voice S) (word : List (Block × Record)) (x : Live S) :
    possible v word x = true ↔ Played v x word := by
  induction word generalizing x with
  | nil => exact ⟨fun _ => .stop,fun _ => rfl⟩
  | cons first tail ih =>
    obtain ⟨c,e⟩ := first
    constructor
    · intro ok
      obtain ⟨b,member,good⟩ := List.any_eq_true.mp ok
      cases b with
      | more seen y =>
        obtain ⟨same,rest⟩ := Bool.and_eq_true_iff.mp good
        have eq : Record.notice seen = e := beq_iff_eq.mp same
        subst e
        exact .live member ((ih y).mp rest)
      | retired f =>
        obtain ⟨same,empty⟩ := Bool.and_eq_true_iff.mp good
        have eq : Record.retirement f = e := beq_iff_eq.mp same
        subst e
        have nil : tail = [] := by simpa using empty
        subst tail
        exact .retired member
    · intro history
      cases history with
      | live member rest =>
        exact List.any_eq_true.mpr ⟨_,member,Bool.and_eq_true_iff.mpr ⟨by simp,(ih _).mpr rest⟩⟩
      | retired member => exact List.any_eq_true.mpr ⟨_,member,by simp⟩

/-- Each attempted command is enabled on every surviving original state
compatible with the preceding named events; unrelated branches impose no
requirement on a continuation chosen after a different public history. -/
def licensed (v : Voice S) (cat : List Block) : List (Block × Record) → Live S → Prop
  | [],_ => True
  | (c,event)::more,x => c ∈ cat ∧ offers v x c ≠ [] ∧
    ∀ e y, event = .notice e → .more e y ∈ offers v x c → licensed v cat more y

theorem trace_lifts [DecidableEq S] [DecidableEq T] (ref : Voice S) (act : Voice T)
    (cat : List Block) (pairs : List (Live S × Live T)) (ok : check ref act cat pairs = true)
    {y : Live T} {word : List (Block × Record)}
    (trace : Played act y word) (x : Live S) (mem : (x,y) ∈ pairs)
    (legal : licensed ref cat word x) : Played ref x word := by
  induction trace generalizing x with
  | stop => exact .stop
  | live h _ ih =>
    obtain ⟨a,ha,match_⟩ := ((local_ok ref act cat pairs ok _ _ mem).2 _ legal.1 legal.2.1).2 _ h
    cases a with
    | retired => simp [matching] at match_
    | more e z =>
      obtain ⟨eq,related⟩ := Bool.and_eq_true_iff.mp match_
      have same := beq_iff_eq.mp eq
      subst e
      exact .live ha (ih z (List.contains_iff_mem.mp related) (legal.2.2 _ z rfl ha))
  | retired h =>
    obtain ⟨a,ha,match_⟩ := ((local_ok ref act cat pairs ok _ _ mem).2 _ legal.1 legal.2.1).2 _ h
    cases a with
    | more => simp [matching] at match_
    | retired f =>
      have same := beq_iff_eq.mp match_
      subst f
      exact .retired ha

/-- A timed named replay follows one public trace from one continuous state.
Every supported outcome must have the named notice and continue from its real
successor. An unexpected refusal or retirement fails the named trial. -/
def follow (v : Voice S) (cat : List Block) (after : Live S → Bool) :
    List (Block × Notice) → Live S → Bool
  | [],x => after x
  | (c,expected)::more,x =>
    let branches := offers v x c
    cat.contains c && !branches.isEmpty && branches.all (fun b => match b with
      | .retired _ => false
      | .more seen y => seen == expected && follow v cat after more y)

/-- A passing named tour authenticates the public log used by subsequent tests.
Any actual run of precisely those attempted blocks must have that same log. -/
theorem follow_log (v : Voice S) (cat : List Block) (post : Live S → Bool)
    {x : Live S} {history : List (Block × Record)}
    (actual : Played v x history) (nominal : Trail)
    (sameCommands : history.map Prod.fst = nominal.map Prod.fst)
    (ok : follow v cat post nominal x = true) :
    history = nominal.map (fun (c,e) => (c,Record.notice e)) := by
  induction actual generalizing nominal with
  | stop =>
    cases nominal <;> simp_all
  | live possible_ _ ih =>
    cases nominal with
    | nil => simp at sameCommands
    | cons head tail =>
      obtain ⟨c,expected⟩ := head
      obtain ⟨rfl,tailCommands⟩ := List.cons.inj sameCommands
      simp [follow,List.all_eq_true] at ok
      obtain ⟨same,rest⟩ := Bool.and_eq_true_iff.mp (ok.2 _ possible_)
      have e := beq_iff_eq.mp same
      subst expected
      simp [ih tail tailCommands rest]
  | retired possible_ =>
    cases nominal with
    | nil => simp at sameCommands
    | cons head tail =>
      obtain ⟨c,expected⟩ := head
      obtain ⟨rfl,_⟩ := List.cons.inj sameCommands
      simp [follow,List.all_eq_true] at ok
      have h := ok.2 _ possible_
      contradiction

private theorem follow_mono (v : Voice S) (cat : List Block) (f h : Live S → Bool)
    (lift : ∀ x, f x = true → h x = true) (word : Trail) (x : Live S)
    (ok : follow v cat f word x = true) : follow v cat h word x = true := by
  induction word generalizing x with
  | nil => exact lift x ok
  | cons a more ih =>
    obtain ⟨c,e⟩ := a
    simp [follow,List.all_eq_true] at ok ⊢
    refine ⟨ok.1,?_⟩
    intro b member
    have z := ok.2 b member
    cases b with
    | retired => exact z
    | more seen y =>
      obtain ⟨agree,tail⟩ := Bool.and_eq_true_iff.mp z
      exact Bool.and_eq_true_iff.mpr ⟨agree,ih y tail⟩

def rounds (v : Voice S) (cat : List Block) (word : Trail) (after : Live S → Bool) :
    Nat → Live S → Bool
  | 0,x => after x
  | k+1,x => follow v cat (rounds v cat word after k) word x

/-- Every boundary in the class realizes the same timed tour and lands in the
class. At all of those boundaries a checked rejoin licenses the later test.
The test sees the actual repeated public history at the seam. -/
theorem repeat_then [DecidableEq S] (v : Voice S) (cat : List Block) (pairs : List (Live S × Live S))
    (ok : check v v cat pairs = true) (anchor : Live S) (boundaries : List (Live S))
    (related : ∀ x ∈ boundaries, (anchor,x) ∈ pairs) (word : Trail)
    (closed : boundaries.all (follow v cat (boundaries.contains ·) word) = true)
    (test : Test) (attempts count : Nat) (past : Trail) (x : Live S) (member : x ∈ boundaries)
    (tailOK : must v cat test attempts anchor ((List.replicate count word).flatten.reverse++past) = true) :
    rounds v cat word (fun y => must v cat test attempts y
      ((List.replicate count word).flatten.reverse++past)) count x = true := by
  let journal := (List.replicate count word).flatten.reverse++past
  have run (n : Nat) (z : Live S) (hz : z ∈ boundaries) :
      rounds v cat word (fun y => must v cat test attempts y journal) n z = true := by
    induction n generalizing z with
    | zero => exact rejoin v v cat pairs ok test attempts anchor z (related z hz) journal tailOK
    | succ k ih =>
      exact follow_mono v cat _ _ (fun y inside => ih y (List.contains_iff_mem.mp inside))
        word z (List.all_eq_true.mp closed z hz)
  exact run count x member

namespace Ring

abbrev State := Fin 6

def wrap (n : Nat) : State := ⟨n%6,Nat.mod_lt _ (by decide)⟩
def shade (s : State) : Int := s.val%3
def shift (s : State) : State := wrap (s.val+3)
def neighbors (s : State) : List State := [wrap (s.val+5),s,wrap (s.val+1)]

def traces (s : State) : List Int → List (List State)
  | [] => [[s]]
  | seen::more => ((neighbors s).filter (fun j => shade j == seen)).flatMap
      (fun j => (traces j more).map (s::·))

def forward : Block := ⟨[1],0⟩
def hold : Block := ⟨[0],0⟩
def backward : Block := ⟨[2],0⟩
def named (s : State) : Block := ⟨[3,UInt8.ofNat s.val],0⟩
def cat := [forward,hold,backward]

def rel : Voice State := fun s c =>
  let next := if c = forward then some (wrap (s.val+1)) else if c = hold then some s
    else if c = backward then some (wrap (s.val+5)) else none
  next.toList.map (fun j => .accepted [shade j] j)

def absolute : Voice State := fun s c =>
  ((neighbors s).filter (fun j => named j == c)).map (fun j => .accepted [shade j] j)

def live (s : State) : Live State := ⟨s,.clear,none⟩
def pairs := (List.finRange 6).flatMap (fun i => [(live i,live i),(live i,live (shift i))])
def boundaries := [live 0,live 3]
def tour : Trail := [1,2,0].map (fun i => (forward,.delivery 1 [i] none))

theorem exact_traces :
    traces 0 [1,2,0] = [[0,1,2,3]] ∧ traces 0 [1,2,0,1,2,0] = [[0,1,2,3,4,5,0]] := by decide +kernel

private def representative (i : Nat) (upper : Bool) := wrap (i + if upper then 3 else 0)

theorem no_fixed_representatives : ∀ a b c : Bool,
    ¬ (representative 1 b ∈ neighbors (representative 0 a) ∧
       representative 2 c ∈ neighbors (representative 1 b) ∧
       representative 0 a ∈ neighbors (representative 2 c)) := by decide +kernel

theorem relative_certificate : check rel rel cat pairs = true ∧
    boundaries.all (follow rel cat (boundaries.contains ·) tour) = true := by decide +kernel

theorem playable_again (test : Test) (attempts count : Nat) (past : Trail)
    (wins : must rel cat test attempts (live 0) ((List.replicate count tour).flatten.reverse++past) = true) :
    rounds rel cat tour (fun y => must rel cat test attempts y
      ((List.replicate count tour).flatten.reverse++past)) count (live 0) = true := by
  apply repeat_then rel cat pairs relative_certificate.1 (live 0) boundaries _ tour relative_certificate.2
    test attempts count past (live 0) (by decide +kernel) wins
  decide +kernel

theorem absolute_changes_language :
    (absolute 0 (named 1)).isEmpty = false ∧ (absolute 3 (named 1)).isEmpty = true ∧
    (absolute 3 (named 4)).isEmpty = false ∧ shade (1 : State) = shade (4 : State) ∧
    check absolute absolute ((List.finRange 6).map named) pairs = false := by decide +kernel

/-- A read opened in the previous phrase can survive a three-position rejoin.
The next relative command must settle the same signed sum on the same sample. -/
private def pending (s : State) (sum : Int) : Live State := ⟨s,.due 0 sum,none⟩

theorem pending_rejoin :
    check rel rel cat ((pending 0 7,pending 3 7)::pairs) = true ∧
    check rel rel cat ((pending 0 7,pending 3 8)::pairs) = false ∧
    offers rel (pending 3 7) forward =
      [.more (.delivery 1 [1] (some ⟨1,8⟩)) (live 4)] := by decide +kernel

end Ring

namespace Examples

/-- The abstract class B hides two incompatible representatives. -/
theorem false_join :
    let edge (s t : Fin 3) := (s=0 ∧ t=1) ∨ (s=2 ∧ t=0)
    (∃ b : Fin 3, b ≠ 0 ∧ edge 0 b) ∧ (∃ b : Fin 3, b ≠ 0 ∧ edge b 0) ∧
      ¬ ∃ b : Fin 3, b ≠ 0 ∧ edge 0 b ∧ edge b 0 := by decide

/-- Two integer-scaled samples interpolate one held amplitude with the actual
successor. A terminal endpoint extension would instead repeat the held value. -/
private def hop (held next : Int) := [2*held,held+next]
private def heldVoice : Voice Int := fun held c => if c = Ring.forward then [.accepted (hop held 3) 3] else []
private def waitAt (prior : Int) : Live Int := ⟨0,.due 1 prior,none⟩

theorem live_seam :
    feed (.due 3 0) [3,4] = (.due 1 7,none) ∧ feed (.due 3 0) [2,5] = (.due 1 7,none) ∧
    offers heldVoice (waitAt 7) Ring.forward =
      [.more (.delivery 1 [0,3] (some ⟨2,10⟩)) ⟨3,.clear,none⟩] ∧
    offers heldVoice (waitAt 8) Ring.forward =
      [.more (.delivery 1 [0,3] (some ⟨2,11⟩)) ⟨3,.clear,none⟩] ∧
    feed (.due 1 7) (hop 0 0) = (.clear,some ⟨2,7⟩) := by decide +kernel

theorem missing_offset_alias :
    let p := [0,0]
    (feed (.due 0 7) p).2.map Reading.signedSum = (feed (.due 1 7) p).2.map Reading.signedSum ∧
    (feed (.due 0 7) p).2 ≠ (feed (.due 1 7) p).2 := by decide

private def steady (fault : Bool) : Voice Unit := fun _ _ =>
  [.accepted [0] ()] ++ if fault then [.retired ⟨41,none⟩] else []

theorem extra_fault_is_decisive :
    let s : Live Unit := ⟨(),.clear,none⟩
    possible (steady false) [(Ring.hold,.notice (.delivery 1 [0] none))] s = true ∧
    possible (steady true) [(Ring.hold,.notice (.delivery 1 [0] none))] s = true ∧
    possible (steady true) [(Ring.hold,.retirement ⟨41,none⟩)] s = true ∧
    check (steady false) (steady true) [Ring.hold] [(s,s)] = false ∧
    check (steady true) (steady false) [Ring.hold] [(s,s)] = true ∧
    check (fun _ _ => [.retired ⟨41,none⟩]) (fun _ _ => [.retired ⟨41,some []⟩])
      [Ring.hold] [(s,s)] = false := by decide +kernel

/-- Across two pushes both voices issue PCM [2,1]. In one voice the receipt
authorizes a new decision one accepted block earlier. -/
private def partitioned (late : Bool) : Voice Bool := fun second _ =>
  [.accepted (if second then (if late then [2,1] else [1]) else (if late then [] else [2])) true]

private def waitForRead : Test := ⟨fun t => if t.isEmpty then some Ring.hold else none,fun _ => true⟩

theorem same_pcm_different_live_opportunity :
    let start : Live Bool := ⟨false,.due 0 0,none⟩
    let measured := some (⟨1,2⟩ : Reading)
    follow (partitioned false) Ring.cat (fun _ => true)
      [(Ring.hold,.delivery 1 [2] measured),(Ring.hold,.delivery 1 [1] none)] start = true ∧
    follow (partitioned true) Ring.cat (fun _ => true)
      [(Ring.hold,.delivery 1 [] none),(Ring.hold,.delivery 1 [2,1] measured)] start = true ∧
    must (partitioned false) Ring.cat waitForRead 1 start [] = true ∧
    must (partitioned true) Ring.cat waitForRead 1 start [] = false := by decide +kernel

/-- A finite countdown instrument. Either control accepts at every step.
Only a probe at countdown zero can expose the difference between versions. -/
private def timer (altered : Bool) : Voice Nat := fun left c =>
  [.accepted [if altered && left == 0 && c == Ring.forward then 1 else 0] (left-1)]

private def armed (n : Nat) : Live Nat := ⟨n,.clear,none⟩

theorem all_short_tests_agree (test : Test) (cat : List Block) (k left : Nat)
    (within : k ≤ left) (t : Trail) :
    must (timer false) cat test k (armed left) t = must (timer true) cat test k (armed left) t := by
  induction k generalizing left t with
  | zero => rfl
  | succ k ih =>
    cases left with
    | zero => omega
    | succ n =>
      cases h : test.choose t with
      | none => simp [must,h]
      | some c =>
        have same := ih n (by omega) ((c,.delivery (c.extraFrames+1) [0] none)::t)
        simpa [must,h,offers,timer,armed,publish,feed,passed] using congrArg (cat.contains c && ·) same

private def lateWord (n : Nat) : Trail :=
  List.replicate n (Ring.hold,.delivery 1 [0] none) ++ [(Ring.forward,.delivery 1 [0] none)]

theorem one_more_live_probe_distinguishes (n : Nat) :
    follow (timer false) Ring.cat (fun _ => true) (lateWord n) (armed n) = true ∧
    follow (timer true) Ring.cat (fun _ => true) (lateWord n) (armed n) = false := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have step : lateWord (n+1) = (Ring.hold,.delivery 1 [0] none)::lateWord n := by
      simp [lateWord,List.replicate_succ]
    simpa [step,follow,offers,timer,armed,publish,feed,Ring.cat,Ring.hold] using ih

theorem frozen_ticket_and_clock :
    let x : Live Unit := ⟨(),.due 0 4,none⟩
    let v : Voice Unit := fun _ _ => [.refused 9]
    offers v x Ring.hold = [.more (.refusal 9) ⟨(),.due 0 4,some Ring.hold⟩] ∧
    offers v {x with frozen := some Ring.hold} {Ring.hold with extraFrames := 1} = [] ∧
    must v Ring.cat ⟨fun _ => none,fun _ => true⟩ 1 x [] = false := by decide +kernel

private def refuses : Voice Unit := fun _ _ => [.refused 9]
private def frozenRetry : Live Unit := ⟨(),.clear,some Ring.hold⟩

private def awaitDelivery : Test where
  choose
    | (_, .delivery ..) :: _ => none
    | _ => some Ring.hold
  accept _ := true

theorem matching_refusals_can_exhaust_any_budget (attempts : Nat) :
    check refuses refuses [Ring.hold] [(frozenRetry,frozenRetry)] = true ∧
    must refuses [Ring.hold] awaitDelivery attempts frozenRetry [] = false := by
  refine ⟨by decide +kernel, ?_⟩
  have waiting (n : Nat) (history : Trail) (retry : awaitDelivery.choose history = some Ring.hold) :
      must refuses [Ring.hold] awaitDelivery n frozenRetry history = false := by
    induction n generalizing history with
    | zero => simp [must,retry]
    | succ n ih =>
      have next : awaitDelivery.choose ((Ring.hold,.refusal 9)::history) = some Ring.hold := rfl
      simpa [must,retry,offers,refuses,frozenRetry,publish,passed] using ih _ next
  exact waiting attempts [] rfl

end Examples

/-- info: [[[0, 1, 2, 3]], [[0, 1, 2, 3, 4, 5, 0]]] -/
#guard_msgs in
#eval [Ring.traces 0 [1,2,0],Ring.traces 0 [1,2,0,1,2,0]]

/-- info: [true, false] -/
#guard_msgs in
#eval [check Ring.rel Ring.rel Ring.cat Ring.pairs,
       check Ring.absolute Ring.absolute ((List.finRange 6).map Ring.named) Ring.pairs]

/-- info: [10, 11, 7] -/
#guard_msgs in
#eval [((feed (.due 1 7) [0,3]).2.map Reading.signedSum).getD 0,
       ((feed (.due 1 8) [0,3]).2.map Reading.signedSum).getD 0,
       ((feed (.due 1 7) [0,0]).2.map Reading.signedSum).getD 0]

/-- info: 'Helena.TimbreRejoin.residual_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms residual_iff

/-- info: 'Helena.TimbreRejoin.possible_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms possible_iff

/-- info: 'Helena.TimbreRejoin.follow_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms follow_log

/-- info: 'Helena.TimbreRejoin.rejoin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rejoin

/-- info: 'Helena.TimbreRejoin.trace_lifts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms trace_lifts

/-- info: 'Helena.TimbreRejoin.repeat_then' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms repeat_then

/-- info: 'Helena.TimbreRejoin.Ring.playable_again' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Ring.playable_again

/-- info: 'Helena.TimbreRejoin.Examples.one_more_live_probe_distinguishes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Examples.one_more_live_probe_distinguishes

/-- info: 'Helena.TimbreRejoin.Examples.live_seam' does not depend on any axioms -/
#guard_msgs in
#print axioms Examples.live_seam

/-- info: 'Helena.TimbreRejoin.Examples.matching_refusals_can_exhaust_any_budget' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Examples.matching_refusals_can_exhaust_any_budget

end Helena.TimbreRejoin
