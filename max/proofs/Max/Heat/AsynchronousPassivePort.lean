import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Rat.Lemmas
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Delayed signed means on independent port clocks

The interface owns committed signed fragments, one temporary assembly, and one frozen
reservation per component. Each direction uses a contiguous FIFO and a moving source
cursor. The receipt for a close binds the cell, signed input, and committed state used by
the component. Initial histories and remaining terminal transit are owned assets.

The admitted grids are the chronological, consecutively tiled local steps recorded in
the trace. A native checker must additionally bind those steps to its declared grids and
instantiate the local receipt predicate with the component equations. Terminal admission
requires both committed clocks at the horizon and no assembly or reservation. The queue
remains part of the terminal store.

Existence of a run on each prescribed pair of grids, executable refinement, and the
component-specific incremental return and consistency bounds for strong wave convergence
are separate obligations.
-/

namespace Max.AsynchronousPassivePort

set_option autoImplicit false

/-- The squared-wave credit of a constant signed sample. -/
def waveCredit (z duration wave : ℚ) : ℚ := duration * wave ^ 2 / z

theorem waveCredit_nonneg {z duration wave : ℚ} (hz : 0 < z) (hd : 0 ≤ duration) :
    0 ≤ waveCredit z duration wave := by
  unfold waveCredit
  positivity

/-- Inward flow gives the same signed work as the change of wave credit. -/
theorem wave_work (z duration effort flow : ℚ) (hz : z ≠ 0) :
    waveCredit z duration ((effort + z * flow) / 2) -
      waveCredit z duration ((effort - z * flow) / 2) = duration * effort * flow := by
  unfold waveCredit
  field_simp
  ring

section WeightedMean

variable {α : Type*}

def totalDuration (duration : α → ℚ) (xs : List α) : ℚ := (xs.map duration).sum

def signedMoment (duration wave : α → ℚ) (xs : List α) : ℚ :=
  (xs.map fun x => duration x * wave x).sum

def weightedCredit (z : ℚ) (duration wave : α → ℚ) (xs : List α) : ℚ :=
  (xs.map fun x => waveCredit z (duration x) (wave x)).sum

def signedMean (duration wave : α → ℚ) (xs : List α) (length : ℚ) : ℚ :=
  signedMoment duration wave xs / length

def varianceLoss (z : ℚ) (duration wave : α → ℚ) (xs : List α) (length : ℚ) : ℚ :=
  weightedCredit z duration (fun x => wave x - signedMean duration wave xs length) xs

theorem weightedCredit_nonneg {z : ℚ} (hz : 0 < z) {duration wave : α → ℚ} {xs : List α}
    (hd : ∀ x ∈ xs, 0 ≤ duration x) : 0 ≤ weightedCredit z duration wave xs := by
  apply List.sum_nonneg
  simp only [List.mem_map]
  rintro _ ⟨x, hx, rfl⟩
  exact waveCredit_nonneg hz (hd x hx)

private theorem centered_credit (z : ℚ) (duration wave : α → ℚ) (xs : List α) (a : ℚ) :
    weightedCredit z duration (fun x => wave x - a) xs =
      weightedCredit z duration wave xs - 2 * a * signedMoment duration wave xs / z +
        waveCredit z (totalDuration duration xs) a := by
  induction xs with
  | nil => simp [weightedCredit, signedMoment, waveCredit, totalDuration]
  | cons x xs ih =>
      simp only [weightedCredit, signedMoment, totalDuration, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      unfold waveCredit
      ring

theorem signedMean_preserves_moment {duration wave : α → ℚ} {xs : List α} {length : ℚ}
    (hl : length ≠ 0) :
    length * signedMean duration wave xs length = signedMoment duration wave xs := by
  unfold signedMean
  field_simp

/-- A full duration-weighted reservation and the variance partition the source credit. -/
theorem weightedMean_certificate {z length : ℚ} {duration wave : α → ℚ} {xs : List α}
    (hz : 0 < z) (hl : 0 < length) (cover : totalDuration duration xs = length)
    (hd : ∀ x ∈ xs, 0 ≤ duration x) :
    weightedCredit z duration wave xs =
        waveCredit z length (signedMean duration wave xs length) +
          varianceLoss z duration wave xs length ∧
      0 ≤ varianceLoss z duration wave xs length := by
  refine ⟨?_, weightedCredit_nonneg hz hd⟩
  have hmoment := signedMean_preserves_moment (duration := duration) (wave := wave)
    (xs := xs) hl.ne'
  rw [varianceLoss, centered_credit, cover, ← hmoment]
  unfold waveCredit
  ring

/-- A constant other than the signed mean incurs exactly its squared displacement cost. -/
theorem weightedMean_optimal {z length : ℚ} {duration wave : α → ℚ} {xs : List α}
    (hz : 0 < z) (hl : 0 < length) (cover : totalDuration duration xs = length)
    (hd : ∀ x ∈ xs, 0 ≤ duration x) (a : ℚ) :
    weightedCredit z duration (fun x => wave x - a) xs =
      varianceLoss z duration wave xs length +
        waveCredit z length (signedMean duration wave xs length - a) := by
  have partition := (weightedMean_certificate (wave := wave) hz hl cover hd).1
  have hmoment := signedMean_preserves_moment (duration := duration) (wave := wave)
    (xs := xs) hl.ne'
  rw [centered_credit, partition, cover, ← hmoment]
  unfold waveCredit
  ring

theorem varianceLoss_eq_zero_iff {z length : ℚ} {duration wave : α → ℚ} {xs : List α}
    (hz : 0 < z) (hd : ∀ x ∈ xs, 0 < duration x) :
    varianceLoss z duration wave xs length = 0 ↔
      ∀ x ∈ xs, wave x = signedMean duration wave xs length := by
  constructor
  · intro hzsum x hx
    have hterms : ∀ y ∈ xs.map (fun y => waveCredit z (duration y)
        (wave y - signedMean duration wave xs length)), 0 ≤ y := by
      intro _ hy
      obtain ⟨y, hmem, rfl⟩ := List.mem_map.mp hy
      exact waveCredit_nonneg hz (hd y hmem).le
    have hzero := List.all_zero_of_le_zero_le_of_sum_eq_zero hterms
      hzsum (List.mem_map.mpr ⟨x, hx, rfl⟩)
    apply sub_eq_zero.mp
    by_contra hne
    have hpositive : 0 < waveCredit z (duration x)
        (wave x - signedMean duration wave xs length) := by
      exact div_pos (mul_pos (hd x hx) (sq_pos_of_ne_zero hne)) hz
    exact hpositive.ne' hzero
  · intro heq
    have hzmap : (xs.map fun x => waveCredit z (duration x)
        (wave x - signedMean duration wave xs length)) = xs.map (fun _ => 0) := by
      apply List.map_congr_left
      intro x hx
      simp [heq x hx, waveCredit]
    unfold varianceLoss weightedCredit
    rw [hzmap]
    simp

end WeightedMean

/-- Nonempty half-open rational support. -/
structure Cell where
  start : ℚ
  stop : ℚ
  increasing : start < stop
  deriving DecidableEq

def Cell.length (cell : Cell) : ℚ := cell.stop - cell.start

theorem Cell.length_pos (cell : Cell) : 0 < cell.length := sub_pos.mpr cell.increasing

/-- Any sending cell meeting the delayed receive support has closed by the receive open. -/
theorem delayed_close_available {send receive : Cell} {h delay : ℚ}
    (hs : send.length ≤ h) (hr : receive.length ≤ h) (hd : 2 * h ≤ delay)
    (overlap : send.start < receive.stop - delay) : send.stop ≤ receive.start := by
  dsimp [Cell.length] at hs hr
  linarith

structure Fragment where
  cell : Cell
  wave : ℚ
  published : ℚ
  deriving DecidableEq

def Fragment.duration (f : Fragment) : ℚ := f.cell.length

def Fragment.credit (z : ℚ) (f : Fragment) : ℚ := waveCredit z f.duration f.wave

def Fragment.totalCredit (z : ℚ) (xs : List Fragment) : ℚ :=
  weightedCredit z Fragment.duration Fragment.wave xs

theorem Fragment.totalCredit_nonneg {z : ℚ} (hz : 0 < z) (xs : List Fragment) :
    0 ≤ Fragment.totalCredit z xs :=
  weightedCredit_nonneg hz (fun f _ => f.cell.length_pos.le)

@[simp] theorem Fragment.totalCredit_nil (z : ℚ) : Fragment.totalCredit z [] = 0 := rfl

@[simp] theorem Fragment.totalCredit_cons (z : ℚ) (f : Fragment) (xs : List Fragment) :
    Fragment.totalCredit z (f :: xs) = f.credit z + Fragment.totalCredit z xs := rfl

@[simp] theorem Fragment.totalCredit_append (z : ℚ) (xs ys : List Fragment) :
    Fragment.totalCredit z (xs ++ ys) = Fragment.totalCredit z xs + Fragment.totalCredit z ys := by
  simp [Fragment.totalCredit, weightedCredit]

/-- The ordered fragments cover the interval between the given cursor and frontier. -/
inductive Tiles : ℚ → List Fragment → ℚ → Prop where
  | nil (t : ℚ) : Tiles t [] t
  | cons (f : Fragment) {xs : List Fragment} {stop : ℚ} :
      Tiles f.cell.stop xs stop → Tiles f.cell.start (f :: xs) stop

theorem Tiles.single (f : Fragment) : Tiles f.cell.start [f] f.cell.stop :=
  .cons f (.nil _)

theorem Tiles.append {lo mid hi : ℚ} {xs ys : List Fragment}
    (left : Tiles lo xs mid) (right : Tiles mid ys hi) : Tiles lo (xs ++ ys) hi := by
  induction left with
  | nil => exact right
  | cons f _ ih => exact .cons f (ih right)

theorem Tiles.duration_eq {lo hi : ℚ} {xs : List Fragment} (cover : Tiles lo xs hi) :
    totalDuration Fragment.duration xs = hi - lo := by
  induction cover with
  | nil => simp [totalDuration]
  | cons f _ ih =>
      rw [show totalDuration Fragment.duration (f :: _) =
        f.duration + totalDuration Fragment.duration _ from rfl, ih]
      unfold Fragment.duration Cell.length
      ring

theorem Tiles.nonempty_span {lo hi : ℚ} {xs : List Fragment} (cover : Tiles lo xs hi) :
    lo ≤ hi := by
  induction cover with
  | nil => rfl
  | cons f _ ih => exact f.cell.increasing.le.trans ih

theorem Tiles.bounds {lo hi : ℚ} {xs : List Fragment} (cover : Tiles lo xs hi) :
    ∀ f ∈ xs, lo ≤ f.cell.start ∧ f.cell.stop ≤ hi := by
  induction cover with
  | nil => simp
  | cons head tail ih =>
      intro f hf
      rcases List.mem_cons.mp hf with (rfl | hf)
      · exact ⟨le_rfl, tail.nonempty_span⟩
      · exact ⟨head.cell.increasing.le.trans (ih f hf).1, (ih f hf).2⟩

theorem Tiles.disjoint {lo hi : ℚ} {xs : List Fragment} (cover : Tiles lo xs hi) :
    xs.Pairwise (fun first next => first.cell.stop ≤ next.cell.start) := by
  induction cover with
  | nil => exact .nil
  | cons f tail ih => exact .cons (fun p hp => (tail.bounds p hp).1) ih

theorem Tiles.tail {lo hi : ℚ} {f : Fragment} {xs : List Fragment}
    (cover : Tiles lo (f :: xs) hi) : Tiles f.cell.stop xs hi := by
  cases cover with
  | cons _ rest => exact rest

/-- Claim only a prefix of the current parent. Splitting copies sign and publication time. -/
inductive Take : Fragment → Fragment → List Fragment → Prop where
  | whole (f : Fragment) : Take f f []
  | split (f : Fragment) (atTime : ℚ) (before : f.cell.start < atTime)
      (after : atTime < f.cell.stop) :
      Take f ⟨⟨f.cell.start, atTime, before⟩, f.wave, f.published⟩
        [⟨⟨atTime, f.cell.stop, after⟩, f.wave, f.published⟩]

theorem Take.start_eq {f piece : Fragment} {rest : List Fragment} (take : Take f piece rest) :
    piece.cell.start = f.cell.start := by cases take <;> rfl

theorem Take.published_eq {f piece : Fragment} {rest : List Fragment} (take : Take f piece rest) :
    piece.published = f.published := by cases take <;> rfl

theorem Take.remainder_tiles {f piece : Fragment} {rest : List Fragment} (take : Take f piece rest) :
    Tiles piece.cell.stop rest f.cell.stop := by
  cases take with
  | whole => exact .nil _
  | split atTime _ after => exact Tiles.single ⟨⟨atTime, f.cell.stop, after⟩, f.wave, f.published⟩

theorem Take.credit_eq {z : ℚ} {f piece : Fragment} {rest : List Fragment}
    (take : Take f piece rest) : f.credit z = piece.credit z + Fragment.totalCredit z rest := by
  cases take
  · simp
  · simp [Fragment.credit, Fragment.duration, Cell.length, waveCredit]
    ring

theorem Take.remainder_published {f piece : Fragment} {rest : List Fragment}
    (take : Take f piece rest) : ∀ p ∈ rest, p.published = f.published := by
  cases take <;> simp

inductive Side where
  | left
  | right
  deriving DecidableEq, Repr

def Side.other : Side → Side
  | .left => .right
  | .right => .left

def Side.order : Side → ℕ
  | .left => 0
  | .right => 1

def Side.sum (f : Side → ℚ) : ℚ := f .left + f .right

private theorem Side.sum_update {α : Type*} (f : Side → α) (g : Side → α → ℚ)
    (i : Side) (v : α) :
    Side.sum (fun j => g j (Function.update f i v j)) =
      Side.sum (fun j => g j (f j)) - g i (f i) + g i v := by
  cases i <;> simp [Side.sum, Function.update]
  ring

/-- At one time, left/right closes precede left/right opens. Terminal is last. -/
structure Stamp where
  time : ℚ
  order : ℕ

def Stamp.closeAt (time : ℚ) (side : Side) : Stamp := ⟨time, side.order⟩

def Stamp.openAt (time : ℚ) (side : Side) : Stamp := ⟨time, 2 + side.order⟩

def Stamp.terminalAt (time : ℚ) : Stamp := ⟨time, 4⟩

def Stamp.precedes (earlier later : Stamp) : Prop :=
  earlier.time < later.time ∨ earlier.time = later.time ∧ earlier.order ≤ later.order

theorem Stamp.precedes_refl (stamp : Stamp) : stamp.precedes stamp := Or.inr ⟨rfl, le_rfl⟩

theorem Stamp.time_le {earlier later : Stamp} (ordered : earlier.precedes later) :
    earlier.time ≤ later.time := ordered.elim le_of_lt (fun h => h.1.le)

theorem Stamp.close_before_open (time : ℚ) (closing opening : Side) :
    (Stamp.closeAt time closing).precedes (Stamp.openAt time opening) := by
  cases closing <;> cases opening <;> simp [Stamp.precedes, Stamp.closeAt, Stamp.openAt, Side.order]

theorem Stamp.open_forbids_close (time : ℚ) (opening closing : Side) :
    ¬ (Stamp.openAt time opening).precedes (Stamp.closeAt time closing) := by
  cases opening <;> cases closing <;> simp [Stamp.precedes, Stamp.closeAt, Stamp.openAt, Side.order]

structure Receipt (σ : Type*) where
  cell : Cell
  before : σ
  after : σ
  input : ℚ
  output : ℚ
  externalWork : ℚ
  loss : ℚ

def Receipt.packet {σ : Type*} (r : Receipt σ) : Fragment := ⟨r.cell, r.output, r.cell.stop⟩

structure Config (σ : Type*) where
  impedance : ℚ
  impedance_pos : 0 < impedance
  delay : ℚ
  delay_nonneg : 0 ≤ delay
  horizon : ℚ
  energy : Side → σ → ℚ
  localStep : Side → Receipt σ → Prop

structure Reservation where
  cell : Cell
  input : ℚ

def Reservation.credit (z : ℚ) (r : Reservation) : ℚ := waveCredit z r.cell.length r.input

structure Receipt.Checked {σ : Type*} (cfg : Config σ) (side : Side) (committed : σ)
    (reserved : Reservation) (r : Receipt σ) : Prop where
  sameCell : r.cell = reserved.cell
  sameBefore : r.before = committed
  sameInput : r.input = reserved.input
  localStep : cfg.localStep side r
  energy_nonneg : 0 ≤ cfg.energy side r.after
  loss_nonneg : 0 ≤ r.loss
  energy_eq : cfg.energy side r.after - cfg.energy side r.before =
    waveCredit cfg.impedance r.cell.length r.input - r.packet.credit cfg.impedance +
      r.externalWork - r.loss

structure Channel where
  cursor : ℚ
  queue : List Fragment

structure Assembly where
  receiver : Side
  cell : Cell
  pieces : List Fragment

def Assembly.source (a : Assembly) : Side := a.receiver.other

def Assembly.reservation (a : Assembly) : Reservation :=
  ⟨a.cell, signedMean Fragment.duration Fragment.wave a.pieces a.cell.length⟩

def Assembly.variance (z : ℚ) (a : Assembly) : ℚ :=
  varianceLoss z Fragment.duration Fragment.wave a.pieces a.cell.length

theorem Assembly.certificate {z delay : ℚ} {a : Assembly} (hz : 0 < z)
    (cover : Tiles (a.cell.start - delay) a.pieces (a.cell.stop - delay)) :
    Fragment.totalCredit z a.pieces = a.reservation.credit z + a.variance z ∧
      0 ≤ a.variance z := by
  have length : totalDuration Fragment.duration a.pieces = a.cell.length := by
    rw [cover.duration_eq]
    unfold Cell.length
    ring
  exact weightedMean_certificate hz a.cell.length_pos length (fun f _ => f.cell.length_pos.le)

structure State (σ : Type*) where
  stamp : Stamp
  clock : Side → ℚ
  committed : Side → σ
  channel : Side → Channel
  assembly : Option Assembly
  reserved : Side → Option Reservation
  componentLoss : ℚ
  interfaceLoss : ℚ
  externalWork : ℚ
  sealed : Bool

variable {σ : Type*}

def State.initial (cfg : Config σ) (initial : Side → σ) (history : Side → List Fragment) : State σ :=
  { stamp := ⟨0, 0⟩
    clock := fun _ => 0
    committed := initial
    channel := fun side => ⟨-cfg.delay, history side⟩
    assembly := none
    reserved := fun _ => none
    componentLoss := 0
    interfaceLoss := 0
    externalWork := 0
    sealed := false }

def State.canAdvance (s : State σ) (stamp : Stamp) : Prop :=
  s.sealed = false ∧ s.stamp.precedes stamp

def State.beginOpen (s : State σ) (side : Side) (cell : Cell) : State σ :=
  { s with stamp := .openAt cell.start side, assembly := some ⟨side, cell, []⟩ }

def State.deliver (s : State σ) (a : Assembly) (piece : Fragment) (queue : List Fragment) : State σ :=
  { s with channel := Function.update s.channel a.source ⟨piece.cell.stop, queue⟩
           assembly := some { a with pieces := a.pieces ++ [piece] } }

def State.freeze (s : State σ) (z : ℚ) (a : Assembly) : State σ :=
  { s with assembly := none
           reserved := Function.update s.reserved a.receiver (some a.reservation)
           interfaceLoss := s.interfaceLoss + a.variance z }

def State.close (s : State σ) (side : Side) (r : Receipt σ) : State σ :=
  { s with stamp := .closeAt r.cell.stop side
           clock := Function.update s.clock side r.cell.stop
           committed := Function.update s.committed side r.after
           channel := Function.update s.channel side
             { (s.channel side) with queue := (s.channel side).queue ++ [r.packet] }
           reserved := Function.update s.reserved side none
           componentLoss := s.componentLoss + r.loss
           externalWork := s.externalWork + r.externalWork }

def State.terminate (s : State σ) (time : ℚ) : State σ :=
  { s with stamp := .terminalAt time, sealed := true }

inductive Event (σ : Type*) where
  | beginOpen (side : Side) (cell : Cell)
  | deliver (source : Side) (parent piece : Fragment)
  | freeze (side : Side)
  | close (side : Side) (r : Receipt σ)
  | rejectStale (source : Side) (claim : Cell)
  | terminal

/-- Admission checks the whole receive support at freeze. A delivery claims the current
head at the cursor and keeps its exact signed value and previously committed publication.
All subevents of the one outstanding assembly occur at its opening time. -/
inductive Step (cfg : Config σ) : State σ → Event σ → State σ → Prop where
  | beginOpen {s : State σ} (side : Side) (cell : Cell)
      (ordered : s.canAdvance (.openAt cell.start side))
      (idle : s.assembly = none) (unreserved : s.reserved side = none)
      (next : cell.start = s.clock side) (horizon : cell.stop ≤ cfg.horizon)
      (cursor : (s.channel side.other).cursor = cell.start - cfg.delay)
      (frontier : cell.stop - cfg.delay ≤ s.clock side.other) :
      Step cfg s (.beginOpen side cell) (s.beginOpen side cell)
  | deliver {s : State σ} (a : Assembly) (parent piece : Fragment) (rest queue : List Fragment)
      (live : s.sealed = false) (active : s.assembly = some a)
      (head : (s.channel a.source).queue = parent :: queue)
      (cursor : parent.cell.start = (s.channel a.source).cursor)
      (visible : parent.published ≤ a.cell.start) (take : Take parent piece rest)
      (within : piece.cell.stop ≤ a.cell.stop - cfg.delay) :
      Step cfg s (.deliver a.source parent piece) (s.deliver a piece (rest ++ queue))
  | freeze {s : State σ} (a : Assembly)
      (live : s.sealed = false) (active : s.assembly = some a)
      (unreserved : s.reserved a.receiver = none)
      (cover : Tiles (a.cell.start - cfg.delay) a.pieces (a.cell.stop - cfg.delay))
      (complete : (s.channel a.source).cursor = a.cell.stop - cfg.delay) :
      Step cfg s (.freeze a.receiver) (s.freeze cfg.impedance a)
  | close {s : State σ} (side : Side) (r : Receipt σ) (reservation : Reservation)
      (ordered : s.canAdvance (.closeAt r.cell.stop side)) (idle : s.assembly = none)
      (active : s.reserved side = some reservation) (next : r.cell.start = s.clock side)
      (checked : r.Checked cfg side (s.committed side) reservation) :
      Step cfg s (.close side r) (s.close side r)
  | rejectStale {s : State σ} (source : Side) (claim : Cell)
      (live : s.sealed = false) (spent : claim.start < (s.channel source).cursor) :
      Step cfg s (.rejectStale source claim) s
  | terminal {s : State σ} (ordered : s.canAdvance (.terminalAt cfg.horizon))
      (idle : s.assembly = none) (unreserved : ∀ side, s.reserved side = none)
      (arrived : ∀ side, s.clock side = cfg.horizon) :
      Step cfg s .terminal (s.terminate cfg.horizon)

def State.physicalEnergy (s : State σ) (cfg : Config σ) : ℚ :=
  Side.sum fun side => cfg.energy side (s.committed side)

def State.queueCredit (s : State σ) (z : ℚ) : ℚ :=
  Side.sum fun side => Fragment.totalCredit z (s.channel side).queue

def State.assemblyCredit (s : State σ) (z : ℚ) : ℚ :=
  (s.assembly.map fun a => Fragment.totalCredit z a.pieces).getD 0

def State.reservedCredit (s : State σ) (z : ℚ) : ℚ :=
  Side.sum fun side => ((s.reserved side).map (Reservation.credit z)).getD 0

def State.ownedCredit (s : State σ) (z : ℚ) : ℚ :=
  s.queueCredit z + s.assemblyCredit z + s.reservedCredit z

def State.accountedEnergy (s : State σ) (cfg : Config σ) : ℚ :=
  s.physicalEnergy cfg + s.ownedCredit cfg.impedance + s.componentLoss + s.interfaceLoss

theorem State.ownedCredit_nonneg {s : State σ} {z : ℚ} (hz : 0 < z) :
    0 ≤ s.ownedCredit z := by
  have queue : 0 ≤ s.queueCredit z :=
    add_nonneg (Fragment.totalCredit_nonneg hz _) (Fragment.totalCredit_nonneg hz _)
  have assembly : 0 ≤ s.assemblyCredit z := by
    unfold State.assemblyCredit
    cases s.assembly with
    | none => exact le_rfl
    | some a => exact Fragment.totalCredit_nonneg hz a.pieces
  have reserve (side : Side) : 0 ≤ ((s.reserved side).map (Reservation.credit z)).getD 0 := by
    cases s.reserved side with
    | none => exact le_rfl
    | some r => exact waveCredit_nonneg hz r.cell.length_pos.le
  exact add_nonneg (add_nonneg queue assembly) (add_nonneg (reserve .left) (reserve .right))

variable {cfg : Config σ} {s t : State σ} {event : Event σ}

/-- Splitting a committed parent and delivering its prefix moves the same owned credit. -/
theorem Step.delivery_credit (side : Side) (parent piece : Fragment)
    (step : Step cfg s (.deliver side parent piece) t) :
    t.ownedCredit cfg.impedance = s.ownedCredit cfg.impedance := by
  cases step with
  | deliver a _ _ rest queue _ active head _ _ take _ =>
      simp only [State.ownedCredit, State.queueCredit, State.assemblyCredit, State.reservedCredit,
        State.deliver]
      rw [Side.sum_update s.channel (fun _ c => Fragment.totalCredit cfg.impedance c.queue)]
      simp only [active, head, Fragment.totalCredit_cons,
        Fragment.totalCredit_append, Fragment.totalCredit_nil, Option.map_some, Option.getD_some]
      linarith [take.credit_eq (z := cfg.impedance)]

/-- A conversion moves exactly the lost variance from the assembly to the loss account. -/
theorem Step.freeze_credit (side : Side) (step : Step cfg s (.freeze side) t) :
    t.ownedCredit cfg.impedance + t.interfaceLoss = s.ownedCredit cfg.impedance + s.interfaceLoss := by
  cases step with
  | freeze a _ active unreserved cover _ =>
      have partition := (a.certificate cfg.impedance_pos cover).1
      simp only [State.ownedCredit, State.queueCredit, State.assemblyCredit, State.reservedCredit,
        State.freeze]
      rw [Side.sum_update s.reserved (fun _ x => (x.map (Reservation.credit cfg.impedance)).getD 0)]
      simp only [active, unreserved, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none]
      linarith

/-- A checked event changes the total accounted energy by exactly its signed external work. -/
theorem Step.energy_eq (step : Step cfg s event t) :
    t.accountedEnergy cfg - t.externalWork = s.accountedEnergy cfg - s.externalWork := by
  cases step with
  | beginOpen _ _ _ idle _ _ _ _ _ =>
      simp [State.accountedEnergy, State.physicalEnergy, State.ownedCredit, State.queueCredit,
        State.assemblyCredit, State.reservedCredit, State.beginOpen, idle]
  | deliver a parent piece rest queue live active head cursor visible take within =>
      have sameCredit := Step.delivery_credit a.source parent piece
        (Step.deliver a parent piece rest queue live active head cursor visible take within)
      simp only [State.accountedEnergy, State.physicalEnergy, State.deliver] at ⊢
      exact congrArg (fun x => s.physicalEnergy cfg + x + s.componentLoss + s.interfaceLoss -
        s.externalWork) sameCredit
  | freeze a live active unreserved cover complete =>
      have sameCredit := Step.freeze_credit a.receiver
        (Step.freeze a live active unreserved cover complete)
      simp only [State.accountedEnergy, State.physicalEnergy, State.freeze] at ⊢
      change _ + (s.freeze cfg.impedance a).ownedCredit cfg.impedance + _ +
        (s.freeze cfg.impedance a).interfaceLoss - _ = _
      linarith
  | close side r reserved _ _ active _ checked =>
      have certificate := checked.energy_eq
      rw [checked.sameBefore, checked.sameInput, checked.sameCell] at certificate
      change _ = reserved.credit cfg.impedance - r.packet.credit cfg.impedance + _ - _ at certificate
      simp only [State.accountedEnergy, State.physicalEnergy, State.ownedCredit, State.queueCredit,
        State.assemblyCredit, State.reservedCredit, State.close, Side.sum_update]
      rw [Side.sum_update s.channel (fun _ c => Fragment.totalCredit cfg.impedance c.queue),
        Side.sum_update s.reserved (fun _ x => (x.map (Reservation.credit cfg.impedance)).getD 0)]
      simp only [active, Fragment.totalCredit_append, Fragment.totalCredit_cons, Fragment.totalCredit_nil,
        Option.map_some, Option.getD_some, Option.map_none, Option.getD_none]
      linarith
  | rejectStale => rfl
  | terminal => rfl

theorem Step.cursor_monotone (step : Step cfg s event t) (side : Side) :
    (s.channel side).cursor ≤ (t.channel side).cursor := by
  cases step with
  | deliver a _ piece _ _ _ _ _ cursor _ take _ =>
      by_cases hs : side = a.source
      · subst side
        simpa [State.deliver, ← cursor, ← take.start_eq] using piece.cell.increasing.le
      · simp [State.deliver, Function.update_of_ne hs]
  | close closing =>
      by_cases hs : side = closing
      · subst side
        simp [State.close]
      · simp [State.close, Function.update_of_ne hs]
  | beginOpen _ _ => rfl
  | freeze _ => rfl
  | rejectStale => rfl
  | terminal => rfl

theorem Step.time_monotone (step : Step cfg s event t) : s.stamp.time ≤ t.stamp.time := by
  cases step with
  | beginOpen _ _ ordered => exact Stamp.time_le ordered.2
  | close _ _ _ ordered => exact Stamp.time_le ordered.2
  | terminal ordered => exact Stamp.time_le ordered.2
  | deliver => rfl
  | freeze => rfl
  | rejectStale => rfl

/-- A repeated or overlapping claim that starts behind the cursor cannot deliver. -/
theorem Step.no_stale_delivery {side : Side} {parent piece : Fragment}
    (past : parent.cell.start < (s.channel side).cursor) :
    ¬ Step cfg s (.deliver side parent piece) t := by
  intro step
  cases step with
  | deliver _ _ _ _ _ _ _ _ atCursor _ _ _ => exact past.ne atCursor

theorem Step.rejection_unchanged {side : Side} {claim : Cell}
    (step : Step cfg s (.rejectStale side claim) t) : t = s := by
  cases step
  rfl

theorem Step.terminal_credit (step : Step cfg s .terminal t) (z : ℚ) :
    t.ownedCredit z = s.ownedCredit z := by
  cases step
  rfl

/-- FIFO and assembly support is disjoint within each direction. Publication is public by
the current timestamp. The assembly may advance only within its translated receive cell. -/
structure State.Owned (s : State σ) (cfg : Config σ) : Prop where
  queue_tiles : ∀ side, Tiles (s.channel side).cursor (s.channel side).queue (s.clock side)
  queue_public : ∀ side f, f ∈ (s.channel side).queue → f.published ≤ s.stamp.time
  assembly_tiles : ∀ a, s.assembly = some a →
    Tiles (a.cell.start - cfg.delay) a.pieces (s.channel a.source).cursor ∧
      (s.channel a.source).cursor ≤ a.cell.stop - cfg.delay ∧
      s.stamp = Stamp.openAt a.cell.start a.receiver

theorem State.Owned.assembly_disjoint_queue (owned : s.Owned cfg) {a : Assembly}
    (active : s.assembly = some a) {piece packet : Fragment}
    (taken : piece ∈ a.pieces) (queued : packet ∈ (s.channel a.source).queue) :
    piece.cell.stop ≤ packet.cell.start :=
  ((owned.assembly_tiles a active).1.bounds piece taken).2.trans
    ((owned.queue_tiles a.source).bounds packet queued).1

theorem Step.owned (step : Step cfg s event t) (owned : s.Owned cfg) : t.Owned cfg := by
  have time := step.time_monotone
  cases step with
  | beginOpen side cell _ _ _ _ _ cursor _ =>
      refine ⟨owned.queue_tiles, fun side f hf => (owned.queue_public side f hf).trans time, ?_⟩
      intro a ha
      simp only [State.beginOpen, Option.some.injEq] at ha
      subst a
      refine ⟨?_, ?_, rfl⟩
      · change Tiles (cell.start - cfg.delay) [] (s.channel side.other).cursor
        rw [cursor]
        exact .nil _
      · change (s.channel side.other).cursor ≤ cell.stop - cfg.delay
        rw [cursor]
        exact sub_le_sub_right cell.increasing.le _
  | deliver a parent piece rest queue _ active head cursor _ take within =>
      have part := owned.assembly_tiles a active
      refine ⟨?_, ?_, ?_⟩
      · intro side
        by_cases hs : side = a.source
        · subst side
          have ht := owned.queue_tiles a.source
          rw [head] at ht
          simpa only [State.deliver, Function.update_self] using take.remainder_tiles.append ht.tail
        · simpa only [State.deliver, Function.update_of_ne hs] using owned.queue_tiles side
      · intro side f hf
        by_cases hs : side = a.source
        · subst side
          simp only [State.deliver, Function.update_self, List.mem_append] at hf
          have parentPublic := owned.queue_public a.source parent (by rw [head]; exact List.mem_cons_self)
          rcases hf with (hr | hq)
          · simpa only [State.deliver, take.remainder_published f hr] using parentPublic
          · apply owned.queue_public a.source f
            rw [head]
            exact List.mem_cons_of_mem _ hq
        · simp only [State.deliver, Function.update_of_ne hs] at hf
          exact owned.queue_public side f hf
      · intro next activeNext
        simp only [State.deliver, Option.some.injEq] at activeNext
        subst next
        have one := Tiles.single piece
        rw [take.start_eq, cursor] at one
        have ht := part.1.append one
        simpa only [State.deliver, Assembly.source, Function.update_self] using
          And.intro ht (And.intro within part.2.2)
  | freeze _ =>
      exact ⟨owned.queue_tiles, owned.queue_public, fun _ h => by cases h⟩
  | close closing r _ _ idle _ next _ =>
      refine ⟨?_, ?_, fun a ha => by rw [State.close, idle] at ha; cases ha⟩
      · intro side
        by_cases hs : side = closing
        · subst side
          have ht := owned.queue_tiles closing
          rw [← next] at ht
          simpa only [State.close, Function.update_self, Receipt.packet] using ht.append (Tiles.single r.packet)
        · simpa only [State.close, Function.update_of_ne hs] using owned.queue_tiles side
      · intro side f hf
        by_cases hs : side = closing
        · subst side
          simp only [State.close, Function.update_self, List.mem_append, List.mem_singleton] at hf
          rcases hf with (hq | rfl)
          · exact (owned.queue_public closing f hq).trans time
          · exact le_rfl
        · simp only [State.close, Function.update_of_ne hs] at hf
          exact (owned.queue_public side f hf).trans time
  | rejectStale => exact owned
  | terminal _ idle =>
      exact ⟨owned.queue_tiles, fun side f hf => (owned.queue_public side f hf).trans time,
        fun _ h => by rw [State.terminate, idle] at h; cases h⟩

theorem Step.no_tied_close_after_open {time : ℚ} {opening closing : Side} {r : Receipt σ}
    (phase : s.stamp = Stamp.openAt time opening) (tied : r.cell.stop = time) :
    ¬ Step cfg s (.close closing r) t := by
  intro step
  cases step with
  | close _ _ _ ordered =>
      apply Stamp.open_forbids_close time opening closing
      simpa only [phase, tied] using ordered.2

/-- The translated receive cell begins at the live cursor and lies within committed support. -/
theorem Step.open_checks_committed_support {side : Side} {cell : Cell}
    (step : Step cfg s (.beginOpen side cell) t) (owned : s.Owned cfg) :
    Tiles (cell.start - cfg.delay) (s.channel side.other).queue (s.clock side.other) ∧
      cell.stop - cfg.delay ≤ s.clock side.other ∧
      ∀ f ∈ (s.channel side.other).queue, f.published ≤ cell.start := by
  cases step with
  | beginOpen _ _ ordered _ _ _ _ cursor frontier =>
      refine ⟨?_, frontier, fun f hf => (owned.queue_public side.other f hf).trans ?_⟩
      · rw [← cursor]
        exact owned.queue_tiles side.other
      · exact Stamp.time_le ordered.2

/-- A freeze reserves the full signed mean, and all remaining source support starts after
the claimed interval. -/
theorem Step.freeze_reserves_whole_cell {side : Side} (step : Step cfg s (.freeze side) t)
    (owned : s.Owned cfg) :
    ∃ a, s.assembly = some a ∧ a.receiver = side ∧ t.reserved side = some a.reservation ∧
      Tiles (a.cell.start - cfg.delay) a.pieces (a.cell.stop - cfg.delay) ∧
      ∀ f ∈ (t.channel a.source).queue, a.cell.stop - cfg.delay ≤ f.cell.start := by
  cases step with
  | freeze a _ active _ cover complete =>
      refine ⟨a, active, rfl, by simp [State.freeze], cover, ?_⟩
      intro f hf
      rw [← complete]
      exact ((owned.queue_tiles a.source).bounds f hf).1

structure InitialAdmission (cfg : Config σ) (initial : Side → σ)
    (history : Side → List Fragment) : Prop where
  history_support : ∀ side, Tiles (-cfg.delay) (history side) 0
  history_public : ∀ side f, f ∈ history side → f.published ≤ 0
  energy_nonneg : ∀ side, 0 ≤ cfg.energy side (initial side)

structure State.Safe (s : State σ) (cfg : Config σ) : Prop where
  owned : s.Owned cfg
  energy_nonneg : ∀ side, 0 ≤ cfg.energy side (s.committed side)
  componentLoss_nonneg : 0 ≤ s.componentLoss
  interfaceLoss_nonneg : 0 ≤ s.interfaceLoss

theorem InitialAdmission.safe {initial : Side → σ} {history : Side → List Fragment}
    (admitted : InitialAdmission cfg initial history) : (State.initial cfg initial history).Safe cfg :=
  ⟨⟨admitted.history_support, admitted.history_public, fun _ h => by cases h⟩,
    admitted.energy_nonneg, le_rfl, le_rfl⟩

theorem Step.safe (step : Step cfg s event t) (safe : s.Safe cfg) : t.Safe cfg := by
  have owned := step.owned safe.owned
  cases step with
  | beginOpen => exact ⟨owned, safe.energy_nonneg, safe.componentLoss_nonneg, safe.interfaceLoss_nonneg⟩
  | deliver => exact ⟨owned, safe.energy_nonneg, safe.componentLoss_nonneg, safe.interfaceLoss_nonneg⟩
  | freeze a _ _ _ cover _ =>
      exact ⟨owned, safe.energy_nonneg, safe.componentLoss_nonneg,
        add_nonneg safe.interfaceLoss_nonneg (a.certificate cfg.impedance_pos cover).2⟩
  | close closing r _ _ _ _ _ checked =>
      refine ⟨owned, ?_, add_nonneg safe.componentLoss_nonneg checked.loss_nonneg, safe.interfaceLoss_nonneg⟩
      intro side
      by_cases hs : side = closing
      · subst side
        simpa only [State.close, Function.update_self] using checked.energy_nonneg
      · simpa only [State.close, Function.update_of_ne hs] using safe.energy_nonneg side
  | rejectStale => exact safe
  | terminal => exact ⟨owned, safe.energy_nonneg, safe.componentLoss_nonneg, safe.interfaceLoss_nonneg⟩

theorem Step.unsealed (step : Step cfg s event t) : s.sealed = false := by
  cases step with
  | beginOpen _ _ ordered => exact ordered.1
  | deliver _ _ _ _ _ live => exact live
  | freeze _ live => exact live
  | close _ _ _ ordered => exact ordered.1
  | rejectStale _ _ live => exact live
  | terminal ordered => exact ordered.1

theorem Step.sealed_iff_terminal (step : Step cfg s event t) : t.sealed = true ↔ event = .terminal := by
  have live := step.unsealed
  cases step <;> simp [State.beginOpen, State.deliver, State.freeze, State.close, State.terminate, live]

inductive Run (cfg : Config σ) : State σ → List (Event σ) → State σ → Prop where
  | nil (s : State σ) : Run cfg s [] s
  | cons {s m t : State σ} {event : Event σ} {rest : List (Event σ)} :
      Step cfg s event m → Run cfg m rest t → Run cfg s (event :: rest) t

variable {events : List (Event σ)}

theorem Run.energy_eq (run : Run cfg s events t) :
    t.accountedEnergy cfg - t.externalWork = s.accountedEnergy cfg - s.externalWork := by
  induction run with
  | nil => rfl
  | cons step _ ih => exact ih.trans step.energy_eq

theorem Run.safe (run : Run cfg s events t) (safe : s.Safe cfg) : t.Safe cfg := by
  induction run with
  | nil => exact safe
  | cons step _ ih => exact ih (step.safe safe)

theorem Run.cursor_monotone (run : Run cfg s events t) (side : Side) :
    (s.channel side).cursor ≤ (t.channel side).cursor := by
  induction run with
  | nil => rfl
  | cons step _ ih => exact (step.cursor_monotone side).trans ih

theorem Run.split_prefix {pre suffix : List (Event σ)} (run : Run cfg s (pre ++ suffix) t) :
    ∃ m, Run cfg s pre m ∧ Run cfg m suffix t := by
  induction pre generalizing s with
  | nil => exact ⟨s, .nil _, run⟩
  | cons _ _ ih =>
      cases run with
      | cons step rest =>
          obtain ⟨m, before, after⟩ := ih rest
          exact ⟨m, .cons step before, after⟩

/-- At every event prefix, committed energy, owned storage, and both losses equal initial
committed energy, prehistory credit, and the signed external work to date. -/
theorem Run.every_prefix {initial : Side → σ} {history : Side → List Fragment}
    (admitted : InitialAdmission cfg initial history) {pre suffix : List (Event σ)}
    (run : Run cfg (State.initial cfg initial history) (pre ++ suffix) t) :
    ∃ atPrefix, Run cfg (State.initial cfg initial history) pre atPrefix ∧
      Run cfg atPrefix suffix t ∧ atPrefix.Safe cfg ∧ 0 ≤ atPrefix.ownedCredit cfg.impedance ∧
      atPrefix.accountedEnergy cfg =
        Side.sum (fun side => cfg.energy side (initial side)) +
        Side.sum (fun side => Fragment.totalCredit cfg.impedance (history side)) + atPrefix.externalWork := by
  obtain ⟨atPrefix, before, after⟩ := run.split_prefix
  refine ⟨atPrefix, before, after, before.safe admitted.safe,
    State.ownedCredit_nonneg cfg.impedance_pos, ?_⟩
  have eq := before.energy_eq
  have base : (State.initial cfg initial history).accountedEnergy cfg =
      Side.sum (fun side => cfg.energy side (initial side)) +
        Side.sum (fun side => Fragment.totalCredit cfg.impedance (history side)) := by
    simp [State.initial, State.accountedEnergy, State.physicalEnergy, State.ownedCredit,
      State.queueCredit, State.assemblyCredit, State.reservedCredit, Side.sum]
  rw [base] at eq
  change atPrefix.accountedEnergy cfg - atPrefix.externalWork = _ - (0 : ℚ) at eq
  linarith

/-- An accepted audit starts from admitted initial data and ends with the terminal
observation at the declared horizon. -/
def Complete (cfg : Config σ) (initial : Side → σ) (history : Side → List Fragment)
    (events : List (Event σ)) : Prop :=
  InitialAdmission cfg initial history ∧
    ∃ final, Run cfg (State.initial cfg initial history) events final ∧ final.sealed = true

theorem Run.no_events_after_seal (run : Run cfg s events t) (sealed : s.sealed = true) : events = [] := by
  cases run with
  | nil => rfl
  | cons step _ =>
      have live := step.unsealed
      simp [sealed] at live

theorem Run.ends_in_terminal (run : Run cfg s events t) (live : s.sealed = false)
    (sealed : t.sealed = true) : ∃ pre, events = pre ++ [.terminal] := by
  induction run with
  | nil => simp [live] at sealed
  | @cons s mid t event rest step run ih =>
      cases hmid : mid.sealed with
      | false =>
          obtain ⟨pre, hp⟩ := ih hmid sealed
          exact ⟨event :: pre, congrArg (event :: ·) hp⟩
      | true =>
          have he := step.sealed_iff_terminal.mp hmid
          exact ⟨[], by rw [he, run.no_events_after_seal hmid]; rfl⟩

theorem Complete.ends_in_terminal {initial : Side → σ} {history : Side → List Fragment}
    (complete : Complete cfg initial history events) :
    ∃ pre, events = pre ++ [.terminal] := by
  obtain ⟨_, _, run, sealed⟩ := complete
  exact run.ends_in_terminal rfl sealed

/-- info: 'Max.AsynchronousPassivePort.weightedMean_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AsynchronousPassivePort.weightedMean_certificate

/-- info: 'Max.AsynchronousPassivePort.Run.every_prefix' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AsynchronousPassivePort.Run.every_prefix

end Max.AsynchronousPassivePort
