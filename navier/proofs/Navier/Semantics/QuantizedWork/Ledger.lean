import Lean.Elab.Tactic.Omega

/-! Exact metering in integer multiples of a finer energy unit. The coarse and
remainder fields have fixed finite ranges. A cut's gross charge comes from a
prior hold, and only its checked posting admits the credit. A successful midpoint
carries the held endpoint funds into the next checkpoint. The physical protocol
binds the receipt amounts to the authorized plan and the actual committed cut. -/

namespace Navier.Semantics.QuantizedWork.Ledger

set_option autoImplicit false

structure Format where
  modulus : Nat
  modulus_pos : 0 < modulus
  coarseSlots : Nat

/-- Exclusive upper limit in finer units. -/
def Format.limit (f : Format) : Nat := f.modulus * f.coarseSlots

structure Balance (f : Format) where
  coarse : Fin f.coarseSlots
  remainder : Fin f.modulus

namespace Balance

variable {f : Format}

/-- The lower reporting view, measured in finer units. -/
def lower (b : Balance f) : Nat := f.modulus * b.coarse.val

def decode (b : Balance f) : Nat := b.lower + b.remainder.val

theorem decode_lt_limit (b : Balance f) : b.decode < f.limit := by
  calc
    b.decode < b.lower + f.modulus := Nat.add_lt_add_left b.remainder.isLt _
    _ = f.modulus * (b.coarse.val + 1) := by rw [lower, Nat.mul_add, Nat.mul_one]
    _ ≤ f.limit := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt b.coarse.isLt)

/-- Canonical quotient and remainder of an in-range exact balance. -/
def encode (units : Nat) (inRange : units < f.limit) : Balance f where
  coarse := ⟨units / f.modulus, (Nat.div_lt_iff_lt_mul f.modulus_pos).mpr (by
    rw [Nat.mul_comm]
    exact inRange)⟩
  remainder := ⟨units % f.modulus, Nat.mod_lt _ f.modulus_pos⟩

theorem decode_encode {units : Nat} (inRange : units < f.limit) :
    (encode units inRange).decode = units := Nat.div_add_mod units f.modulus

theorem decode_div (b : Balance f) : b.decode / f.modulus = b.coarse.val := by
  rw [decode, lower, Nat.mul_add_div f.modulus_pos, Nat.div_eq_of_lt b.remainder.isLt, Nat.add_zero]

theorem decode_mod (b : Balance f) : b.decode % f.modulus = b.remainder.val := by
  rw [decode, lower, Nat.mul_add_mod, Nat.mod_eq_of_lt b.remainder.isLt]

theorem eq_of_decode_eq {a b : Balance f} (same : a.decode = b.decode) : a = b := by
  have coarse : a.coarse = b.coarse := Fin.ext (by rw [← a.decode_div, ← b.decode_div, same])
  have remainder : a.remainder = b.remainder :=
    Fin.ext (by rw [← a.decode_mod, ← b.decode_mod, same])
  cases a
  cases b
  cases coarse
  cases remainder
  rfl

theorem lower_error (b : Balance f) : b.lower ≤ b.decode ∧ b.decode - b.lower < f.modulus := by
  have bounded := b.remainder.isLt
  unfold decode
  constructor <;> omega

end Balance

structure Receipt where
  ordinaryDebit : Nat
  repairDebit : Nat
  credit : Nat

def Receipt.charge (receipt : Receipt) : Nat := receipt.ordinaryDebit + receipt.repairDebit

def Receipt.increment (receipt : Receipt) : Int := (receipt.credit : Int) - receipt.charge

variable {f : Format}

/-- `otherHeld` remains earmarked after this posting, for example for a later cut. -/
structure Reservation (before : Balance f) where
  held : Nat
  otherHeld : Nat
  funded : held + otherHeld ≤ before.decode

/-- Reserve against the prior exact pair, including its remainder. -/
def reserve (before : Balance f) (held otherHeld : Nat) :
    Except (Balance f) (Reservation before) :=
  if h : held + otherHeld ≤ before.decode then .ok ⟨held, otherHeld, h⟩ else .error before

theorem reserve_at_equality (before : Balance f) (held otherHeld : Nat)
    (equality : held + otherHeld = before.decode) :
    reserve before held otherHeld = .ok ⟨held, otherHeld, Nat.le_of_eq equality⟩ := by
  simp [reserve, Nat.le_of_eq equality]

theorem reserve_refuses (before : Balance f) (held otherHeld : Nat)
    (insufficient : before.decode < held + otherHeld) :
    reserve before held otherHeld = .error before := by
  simp [reserve, Nat.not_le_of_lt insufficient]

inductive Refusal where
  | chargeExceedsHold
  | capacityExhausted

namespace Reservation

variable {before : Balance f}

/-- Subtract the funded gross charge, add credit, then normalize once. -/
def post (r : Reservation before) (receipt : Receipt) : Except Refusal (Balance f) :=
  if receipt.charge ≤ r.held then
    let units := before.decode - receipt.charge + receipt.credit
    if inRange : units < f.limit then .ok (Balance.encode units inRange)
    else .error .capacityExhausted
  else .error .chargeExceedsHold

theorem post_refuses_charge (r : Reservation before) (receipt : Receipt)
    (insufficient : r.held < receipt.charge) :
    r.post receipt = .error .chargeExceedsHold := by
  simp [post, Nat.not_le_of_lt insufficient]

theorem post_refuses_capacity (r : Reservation before) (receipt : Receipt)
    (covered : receipt.charge ≤ r.held)
    (outOfRange : f.limit ≤ before.decode - receipt.charge + receipt.credit) :
    r.post receipt = .error .capacityExhausted := by
  simp [post, covered, Nat.not_lt_of_ge outOfRange]

theorem post_ok_iff (r : Reservation before) (receipt : Receipt) (after : Balance f) :
    r.post receipt = .ok after ↔
    receipt.charge ≤ r.held ∧ after.decode = before.decode - receipt.charge + receipt.credit := by
  constructor
  · intro posted
    unfold post at posted
    split at posted
    next covered =>
      dsimp only at posted
      split at posted
      next inRange =>
        have same := Except.ok.inj posted
        exact ⟨covered, same ▸ Balance.decode_encode inRange⟩
      next => cases posted
    next => cases posted
  · rintro ⟨covered, exactBalance⟩
    have inRange : before.decode - receipt.charge + receipt.credit < f.limit := by
      rw [← exactBalance]
      exact after.decode_lt_limit
    simp only [post, if_pos covered, dif_pos inRange]
    exact congrArg Except.ok (Balance.eq_of_decode_eq
      ((Balance.decode_encode inRange).trans exactBalance.symm))

theorem post_succeeds_iff (r : Reservation before) (receipt : Receipt) :
    (∃ after, r.post receipt = .ok after) ↔
      receipt.charge ≤ r.held ∧ before.decode - receipt.charge + receipt.credit < f.limit := by
  constructor
  · rintro ⟨after, posted⟩
    obtain ⟨covered, exactBalance⟩ := (r.post_ok_iff receipt after).mp posted
    exact ⟨covered, exactBalance ▸ after.decode_lt_limit⟩
  · rintro ⟨covered, inRange⟩
    exact ⟨Balance.encode _ inRange, by simp [post, covered, inRange]⟩

/-- The retained hold is covered even at the debit-before-credit intermediate balance. -/
theorem otherHeld_le_after_debit (r : Reservation before) {receipt : Receipt}
    (covered : receipt.charge ≤ r.held) : r.otherHeld ≤ before.decode - receipt.charge := by
  have funded := r.funded
  omega

theorem post_exact_increment (r : Reservation before) {receipt : Receipt} {after : Balance f}
    (posted : r.post receipt = .ok after) :
    (after.decode : Int) = (before.decode : Int) + receipt.increment := by
  obtain ⟨covered, exactBalance⟩ := (r.post_ok_iff receipt after).mp posted
  have funded := r.funded
  have debit_le : receipt.charge ≤ before.decode := by omega
  rw [exactBalance, Int.natCast_add, Int.natCast_sub debit_le, Receipt.increment]
  omega

/-- Normalize the signed increment against the old remainder, then carry its
Euclidean quotient into the coarse field. -/
theorem post_euclidean_carry (r : Reservation before) {receipt : Receipt} {after : Balance f}
    (posted : r.post receipt = .ok after) :
    (after.coarse.val : Int) = (before.coarse.val : Int) +
      ((before.remainder.val : Int) + receipt.increment) / (f.modulus : Int) ∧
    (after.remainder.val : Int) =
      ((before.remainder.val : Int) + receipt.increment) % (f.modulus : Int) := by
  have nonzero : (f.modulus : Int) ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr f.modulus_pos)
  have exactSum : (after.decode : Int) = (f.modulus : Int) * before.coarse.val +
      ((before.remainder.val : Int) + receipt.increment) := by
    rw [r.post_exact_increment posted]
    simp only [Balance.decode, Balance.lower, Int.natCast_add, Int.natCast_mul, Int.add_assoc]
  constructor
  · rw [← after.decode_div, Int.natCast_ediv, exactSum, Int.mul_add_ediv_left _ _ nonzero]
  · rw [← after.decode_mod, Int.natCast_emod, exactSum, Int.mul_add_emod_self_left]

/-- A funded zero net receipt preserves the exact pair, including its remainder. -/
theorem post_balanced (r : Reservation before) (receipt : Receipt)
    (covered : receipt.charge ≤ r.held) (balanced : receipt.credit = receipt.charge) :
    r.post receipt = .ok before := by
  have funded := r.funded
  exact (r.post_ok_iff receipt before).mpr ⟨covered, by omega⟩

/-- The balance projection of a canceled or checked posting. -/
def resolve (r : Reservation before) (candidate : Option Receipt) : Balance f :=
  match candidate with
  | none => before
  | some receipt =>
      match r.post receipt with
      | .error _ => before
      | .ok after => after

theorem resolve_canceled (r : Reservation before) : r.resolve none = before := rfl

theorem resolve_refused (r : Reservation before) {receipt : Receipt} {reason : Refusal}
    (refused : r.post receipt = .error reason) : r.resolve (some receipt) = before := by
  simp [resolve, refused]

end Reservation

/-- Endpoint authority records the original hold and the checked midpoint that retained it. -/
structure EndpointHold (f : Format) where
  opening : Balance f
  reservation : Reservation opening
  midpointReceipt : Receipt
  balance : Balance f
  posted : reservation.post midpointReceipt = .ok balance

namespace EndpointHold

def held (authority : EndpointHold f) : Nat := authority.reservation.otherHeld

theorem held_le_balance (authority : EndpointHold f) : authority.held ≤ authority.balance.decode := by
  obtain ⟨covered, exactBalance⟩ :=
    (authority.reservation.post_ok_iff authority.midpointReceipt authority.balance).mp authority.posted
  have retained := authority.reservation.otherHeld_le_after_debit covered
  unfold held
  omega

def endpointReservation (authority : EndpointHold f) : Reservation authority.balance :=
  ⟨authority.held, 0, by simpa using authority.held_le_balance⟩

end EndpointHold

inductive Phase where
  | available
  | endpoint
  | canceledMidpoint

inductive Checkpoint (f : Format) : Phase → Type where
  | available (balance : Balance f) : Checkpoint f .available
  | endpointHeld (hold : EndpointHold f) : Checkpoint f .endpoint
  | canceledMidpoint (balance : Balance f) : Checkpoint f .canceledMidpoint

namespace Checkpoint

def endpointHold : Checkpoint f .endpoint → EndpointHold f
  | .endpointHeld hold => hold

def balance : {phase : Phase} → Checkpoint f phase → Balance f
  | .available, .available b => b
  | .endpoint, c => c.endpointHold.balance
  | .canceledMidpoint, .canceledMidpoint b => b

/-- Fine units free of the outstanding endpoint hold. -/
def availableUnits : {phase : Phase} → Checkpoint f phase → Nat
  | .available, c => c.balance.decode
  | .endpoint, c => c.balance.decode - c.endpointHold.held
  | .canceledMidpoint, c => c.balance.decode

/-- A new window reserves at a common boundary. -/
def reserve (c : Checkpoint f .available) (held otherHeld : Nat) :
    Except (Checkpoint f .available) (Reservation c.balance) :=
  (Ledger.reserve c.balance held otherHeld).mapError fun _ => c

theorem reserve_accepts (c : Checkpoint f .available) (held otherHeld : Nat)
    (funded : held + otherHeld ≤ c.balance.decode) :
    c.reserve held otherHeld = .ok ⟨held, otherHeld, funded⟩ := by
  simp [reserve, Ledger.reserve, funded, Except.mapError]

theorem reserve_refuses (c : Checkpoint f .available) (held otherHeld : Nat)
    (insufficient : c.balance.decode < held + otherHeld) :
    c.reserve held otherHeld = .error c := by
  rw [reserve, Ledger.reserve_refuses _ _ _ insufficient]
  rfl

def postMidpoint (c : Checkpoint f .available) (r : Reservation c.balance) (receipt : Receipt) :
    Except (Refusal × Checkpoint f .available) (Checkpoint f .endpoint) :=
  match posted : r.post receipt with
  | .ok after => .ok (.endpointHeld ⟨c.balance, r, receipt, after, posted⟩)
  | .error reason => .error (reason, c)

theorem postMidpoint_accepts (c : Checkpoint f .available) (r : Reservation c.balance)
    (receipt : Receipt) (after : Balance f) (posted : r.post receipt = .ok after) :
    c.postMidpoint r receipt = .ok (.endpointHeld ⟨c.balance, r, receipt, after, posted⟩) := by
  unfold postMidpoint
  split
  · rename_i b arithmetic
    cases Except.ok.inj (arithmetic.symm.trans posted)
    rfl
  · rename_i reason arithmetic
    cases arithmetic.symm.trans posted

theorem postMidpoint_refuses (c : Checkpoint f .available) (r : Reservation c.balance)
    {receipt : Receipt} {reason : Refusal} (refused : r.post receipt = .error reason) :
    c.postMidpoint r receipt = .error (reason, c) := by
  unfold postMidpoint
  split
  · rename_i b arithmetic
    cases arithmetic.symm.trans refused
  · rename_i reason' arithmetic
    cases Except.error.inj (arithmetic.symm.trans refused)
    rfl

theorem postMidpoint_retains (c : Checkpoint f .available) (r : Reservation c.balance)
    {receipt : Receipt} {after : Checkpoint f .endpoint}
    (posted : c.postMidpoint r receipt = .ok after) : after.endpointHold.held = r.otherHeld := by
  unfold postMidpoint at posted
  split at posted
  · cases Except.ok.inj posted
    rfl
  · cases posted

theorem postMidpoint_exact_increment (c : Checkpoint f .available) (r : Reservation c.balance)
    {receipt : Receipt} {after : Checkpoint f .endpoint}
    (posted : c.postMidpoint r receipt = .ok after) :
    (after.balance.decode : Int) = (c.balance.decode : Int) + receipt.increment := by
  unfold postMidpoint at posted
  split at posted
  · rename_i b arithmetic
    cases Except.ok.inj posted
    exact r.post_exact_increment arithmetic
  · cases posted

/-- Settle against this checkpoint's retained endpoint hold and release any surplus. -/
def postEndpoint (c : Checkpoint f .endpoint) (receipt : Receipt) :
    Except (Refusal × Checkpoint f .endpoint) (Checkpoint f .available) :=
  match c.endpointHold.endpointReservation.post receipt with
  | .ok after => .ok (.available after)
  | .error reason => .error (reason, c)

theorem postEndpoint_ok_iff (c : Checkpoint f .endpoint) (receipt : Receipt) (after : Balance f) :
    c.postEndpoint receipt = .ok (.available after) ↔
      receipt.charge ≤ c.endpointHold.held ∧
      after.decode = c.balance.decode - receipt.charge + receipt.credit := by
  change _ ↔ receipt.charge ≤ c.endpointHold.endpointReservation.held ∧
    after.decode = c.endpointHold.balance.decode - receipt.charge + receipt.credit
  rw [← c.endpointHold.endpointReservation.post_ok_iff]
  unfold postEndpoint
  cases c.endpointHold.endpointReservation.post receipt <;> simp

theorem postEndpoint_refuses (c : Checkpoint f .endpoint) {receipt : Receipt} {reason : Refusal}
    (refused : c.endpointHold.endpointReservation.post receipt = .error reason) :
    c.postEndpoint receipt = .error (reason, c) := by
  simp [postEndpoint, refused]

theorem postEndpoint_exact_increment (c : Checkpoint f .endpoint) {receipt : Receipt}
    {after : Checkpoint f .available} (posted : c.postEndpoint receipt = .ok after) :
    (after.balance.decode : Int) = (c.balance.decode : Int) + receipt.increment := by
  cases after with
  | available b =>
    have exactPost := (c.postEndpoint_ok_iff receipt b).mp posted
    exact c.endpointHold.endpointReservation.post_exact_increment
      ((c.endpointHold.endpointReservation.post_ok_iff receipt b).mpr exactPost)

/-- Cancellation releases the retained hold and preserves the accepted fine midpoint. -/
def cancel (c : Checkpoint f .endpoint) : Checkpoint f .canceledMidpoint :=
  .canceledMidpoint c.balance

@[simp] theorem cancel_balance (c : Checkpoint f .endpoint) : c.cancel.balance = c.balance := rfl

@[simp] theorem cancel_availableUnits (c : Checkpoint f .endpoint) :
    c.cancel.availableUnits = c.balance.decode := rfl

end Checkpoint

/-- An accepted cut uses the posting check for its checkpoint's phase. -/
inductive Transition {f : Format} :
    {start finish : Phase} → Checkpoint f start → Receipt → Checkpoint f finish → Prop where
  | midpoint {before : Checkpoint f .available} {after : Checkpoint f .endpoint}
      {receipt : Receipt} (r : Reservation before.balance)
      (posted : before.postMidpoint r receipt = .ok after) : Transition before receipt after
  | endpoint {before : Checkpoint f .endpoint} {after : Checkpoint f .available}
      {receipt : Receipt} (posted : before.postEndpoint receipt = .ok after) :
      Transition before receipt after

namespace Transition

theorem exact_increment {start finish : Phase} {before : Checkpoint f start}
    {after : Checkpoint f finish} {receipt : Receipt} (step : Transition before receipt after) :
    (after.balance.decode : Int) = (before.balance.decode : Int) + receipt.increment := by
  cases step with
  | midpoint r posted => exact Checkpoint.postMidpoint_exact_increment _ r posted
  | endpoint posted => exact Checkpoint.postEndpoint_exact_increment _ posted

theorem endpoint_charge_le_held {finish : Phase} {before : Checkpoint f .endpoint}
    {after : Checkpoint f finish} {receipt : Receipt} (step : Transition before receipt after) :
    receipt.charge ≤ before.endpointHold.held := by
  cases step with
  | endpoint posted =>
    rename_i resolved
    cases resolved with
    | available b => exact ((before.postEndpoint_ok_iff receipt b).mp posted).1

end Transition

inductive Event where
  | post (receipt : Receipt)
  | cancel

def Event.increment : Event → Int
  | .post receipt => receipt.increment
  | .cancel => 0

/-- A finite accepted trace carries the actual checkpoint between cuts and records cancellation. -/
inductive AcceptedPrefix {f : Format} :
    {start finish : Phase} → Checkpoint f start → List Event → Checkpoint f finish → Prop where
  | nil {phase : Phase} (c : Checkpoint f phase) : AcceptedPrefix c [] c
  | cons {start middle finish : Phase} {before : Checkpoint f start}
      {after : Checkpoint f middle} {last : Checkpoint f finish}
      {receipt : Receipt} {events : List Event} (step : Transition before receipt after)
      (tail : AcceptedPrefix after events last) : AcceptedPrefix before (.post receipt :: events) last
  | cancel {finish : Phase} (before : Checkpoint f .endpoint) {last : Checkpoint f finish}
      {events : List Event} (tail : AcceptedPrefix before.cancel events last) :
      AcceptedPrefix before (.cancel :: events) last

namespace AcceptedPrefix

variable {start finish : Phase} {before : Checkpoint f start} {last : Checkpoint f finish}
  {events : List Event}

theorem append {final : Phase} {endCheckpoint : Checkpoint f final} {more : List Event}
    (trace : AcceptedPrefix before events last) (rest : AcceptedPrefix last more endCheckpoint) :
    AcceptedPrefix before (events ++ more) endCheckpoint := by
  induction trace with
  | nil => exact rest
  | cons step _ ih => exact .cons step (ih rest)
  | cancel c _ ih => exact .cancel c (ih rest)

theorem first_endpoint_charge_le_held {pending : Checkpoint f .endpoint} {receipt : Receipt}
    (trace : AcceptedPrefix pending (.post receipt :: events) last) :
    receipt.charge ≤ pending.endpointHold.held := by
  cases trace with
  | cons step _ => exact step.endpoint_charge_le_held

/-- Within a two-cut window, a canceled midpoint has no outgoing transition. -/
theorem canceledMidpoint_events_eq_nil {c : Checkpoint f .canceledMidpoint}
    (trace : AcceptedPrefix c events last) : events = [] := by
  cases trace with
  | nil => rfl
  | cons step _ => cases step

theorem decode_eq (trace : AcceptedPrefix before events last) :
    (last.balance.decode : Int) = (before.balance.decode : Int) +
      (events.map Event.increment).sum := by
  induction trace with
  | nil => simp
  | cons step _ ih =>
    rw [ih, step.exact_increment]
    simp only [List.map_cons, List.sum_cons, Event.increment]
    omega
  | cancel _ _ ih =>
    simpa only [List.map_cons, List.sum_cons, Event.increment, Int.zero_add,
      Checkpoint.cancel_balance] using ih

/-- The lower view differs from cumulative exact posting by the change in remainder. -/
theorem lower_telescope (trace : AcceptedPrefix before events last) :
    (last.balance.lower : Int) = (before.balance.lower : Int) +
      (events.map Event.increment).sum -
      ((last.balance.remainder.val : Int) - before.balance.remainder.val) := by
  have exactTrace := trace.decode_eq
  have firstDecode :
      (before.balance.decode : Int) = (before.balance.lower : Int) + before.balance.remainder.val := rfl
  have lastDecode :
      (last.balance.decode : Int) = (last.balance.lower : Int) + last.balance.remainder.val := rfl
  omega

/-- Strictly less than one reporting unit of cumulative error in either direction. -/
theorem lower_error (trace : AcceptedPrefix before events last) :
    let error := (last.balance.lower : Int) -
      ((before.balance.lower : Int) + (events.map Event.increment).sum);
    -(f.modulus : Int) < error ∧ error < (f.modulus : Int) := by
  have telescopes := trace.lower_telescope
  have firstBound := before.balance.remainder.isLt
  have lastBound := last.balance.remainder.isLt
  dsimp only
  constructor <;> omega

end AcceptedPrefix

/-- A prefix consisting of checked postings only. -/
abbrev AcceptedPosts {start finish : Phase} (before : Checkpoint f start)
    (receipts : List Receipt) (last : Checkpoint f finish) : Prop :=
  AcceptedPrefix before (receipts.map Event.post) last

namespace AcceptedPosts

variable {start finish : Phase} {before : Checkpoint f start} {last : Checkpoint f finish}
  {receipts : List Receipt}

theorem append {final : Phase} {endCheckpoint : Checkpoint f final} {more : List Receipt}
    (trace : AcceptedPosts before receipts last) (rest : AcceptedPosts last more endCheckpoint) :
    AcceptedPosts before (receipts ++ more) endCheckpoint := by
  unfold AcceptedPosts
  rw [List.map_append]
  exact AcceptedPrefix.append trace rest

theorem decode_eq (trace : AcceptedPosts before receipts last) :
    (last.balance.decode : Int) = (before.balance.decode : Int) +
      (receipts.map Receipt.increment).sum := by
  simpa [List.map_map, Function.comp_def, Event.increment] using AcceptedPrefix.decode_eq trace

end AcceptedPosts

namespace Controls

private def smallFormat : Format := ⟨4, by decide, 3⟩
private def before : Balance smallFormat := ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩
private def hold : Reservation before := ⟨3, 2, by decide⟩
private def after : Balance smallFormat := ⟨⟨0, by decide⟩, ⟨3, by decide⟩⟩
private def negativeReceipt : Receipt := ⟨2, 1, 1⟩

/-- Exact hold equality includes the retained funds. Posting a negative increment
borrows a coarse unit and raises the remainder from one to three. -/
theorem negative_carry_at_exact_hold :
    reserve before 3 2 = .ok hold ∧ negativeReceipt.increment = -2 ∧
    hold.post negativeReceipt = .ok after ∧
    after.coarse.val = 0 ∧ after.remainder.val = 3 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private def atCapacity : Balance smallFormat := ⟨⟨2, by decide⟩, ⟨3, by decide⟩⟩

/-- A funded gross debit permits the last representable balance. One more unit of
credit exceeds capacity, and its refusal retains the exact prior pair. -/
theorem capacity_checks_after_debit :
    hold.post ⟨2, 1, 9⟩ = .ok atCapacity ∧
    hold.post ⟨2, 1, 10⟩ = .error .capacityExhausted ∧
    hold.resolve (some ⟨2, 1, 10⟩) = before := by
  exact ⟨rfl, rfl, rfl⟩

/-- This equal gross debit and credit would leave the balance unchanged if netted
first. The repair charge is still subject to the prior hold. -/
theorem same_cut_credit_cannot_cover_repair :
    hold.post ⟨2, 2, 4⟩ = .error .chargeExceedsHold ∧
    hold.resolve (some ⟨2, 2, 4⟩) = before ∧ hold.resolve none = before := by
  exact ⟨rfl, rfl, rfl⟩

private def availableBefore : Checkpoint smallFormat .available := .available before
private def heldAfterMidpoint : Checkpoint smallFormat .endpoint :=
  .endpointHeld ⟨before, hold, negativeReceipt, after, rfl⟩
private def overdrawReceipt : Receipt := ⟨3, 0, 0⟩

/-- A balance of five funds the opening holds of three and two. After the first
receipt debits three and credits one, the accepted balance is three and two
units are still held. No posting can debit all three from that checkpoint. -/
theorem retained_hold_blocks_uncanceled_overdraw {finish : Phase}
    (last : Checkpoint smallFormat finish) :
    availableBefore.balance.decode = 5 ∧
    availableBefore.reserve 3 2 = .ok hold ∧
    availableBefore.postMidpoint hold negativeReceipt = .ok heldAfterMidpoint ∧
    heldAfterMidpoint.balance.decode = 3 ∧
    heldAfterMidpoint.endpointHold.held = 2 ∧
    heldAfterMidpoint.availableUnits = 1 ∧
    heldAfterMidpoint.postEndpoint overdrawReceipt = .error (.chargeExceedsHold, heldAfterMidpoint) ∧
    ¬ AcceptedPosts heldAfterMidpoint [overdrawReceipt] last := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro trace
  exact (by decide : ¬ overdrawReceipt.charge ≤ heldAfterMidpoint.endpointHold.held)
    (AcceptedPrefix.first_endpoint_charge_le_held trace)

private def endpointReceipt : Receipt := ⟨2, 0, 0⟩
private def afterEndpoint : Balance smallFormat := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩

/-- The endpoint spends the retained two units. Cancellation releases them at
the exact midpoint balance and preserves the fine-midpoint cut. -/
theorem retained_hold_finishes_or_cancels :
    heldAfterMidpoint.postEndpoint endpointReceipt = .ok (.available afterEndpoint) ∧
    afterEndpoint.decode = 1 ∧
    AcceptedPosts availableBefore [negativeReceipt, endpointReceipt] (.available afterEndpoint) ∧
    heldAfterMidpoint.cancel = .canceledMidpoint after ∧
    heldAfterMidpoint.cancel.availableUnits = 3 ∧
    AcceptedPrefix availableBefore [.post negativeReceipt, .cancel] (.canceledMidpoint after) := by
  have midpoint : Transition availableBefore negativeReceipt heldAfterMidpoint := .midpoint hold rfl
  exact ⟨rfl, rfl, .cons midpoint (.cons (.endpoint rfl) (.nil _)), rfl, rfl,
    .cons midpoint (.cancel _ (.nil _))⟩

private def balancedMidpointReceipt : Receipt := ⟨2, 1, 3⟩
private def unchangedMidpoint : Checkpoint smallFormat .endpoint :=
  .endpointHeld ⟨before, hold, balancedMidpointReceipt, before, rfl⟩

/-- The midpoint debits and credits three units, preserving the exact pair.
Cancellation still leaves a fine midpoint and blocks a second midpoint post. -/
theorem canceled_midpoint_cannot_reopen {finish : Phase} (last : Checkpoint smallFormat finish) :
    availableBefore.reserve 3 2 = .ok hold ∧
    availableBefore.postMidpoint hold balancedMidpointReceipt = .ok unchangedMidpoint ∧
    unchangedMidpoint.cancel = .canceledMidpoint before ∧
    AcceptedPrefix availableBefore [.post balancedMidpointReceipt, .cancel] (.canceledMidpoint before) ∧
    ¬ AcceptedPrefix availableBefore
      [.post balancedMidpointReceipt, .cancel, .post balancedMidpointReceipt] last := by
  have midpoint : Transition availableBefore balancedMidpointReceipt unchangedMidpoint :=
    .midpoint hold rfl
  refine ⟨rfl, rfl, rfl, .cons midpoint (.cancel _ (.nil _)), ?_⟩
  intro trace
  cases trace with
  | cons _ tail =>
    cases tail with
    | cancel _ rest => cases rest.canceledMidpoint_events_eq_nil

private def roundDebit (exact : Nat) : Nat := (exact + 1) / 2
private def roundCredit (exact : Nat) : Nat := exact / 2

private def roundedCut (balance exact : Nat) : Nat :=
  balance - roundDebit exact + roundCredit exact

/-- Rounding the equal debit up and credit down at a half reporting unit loses one
unit of balance per funded cut. -/
theorem split_rounding_odd_cut (k balance : Nat) (funded : k + 1 ≤ balance) :
    roundedCut balance (2 * k + 1) = balance - 1 := by
  unfold roundedCut roundDebit roundCredit
  omega

/-- At stationary wave one, midpoint and tied-endpoint receipts are respectively
`2*k+1` and `3*(2*k+1)` in half reporting units. -/
def roundedStationaryHold (k : Nat) : Nat := roundDebit (2 * k + 1) + roundDebit (3 * (2 * k + 1))

def roundedStationaryWindow (k balance : Nat) : Option Nat :=
  if roundedStationaryHold k ≤ balance then
    some (roundedCut (roundedCut balance (2 * k + 1)) (3 * (2 * k + 1)))
  else none

theorem roundedStationaryHold_eq (k : Nat) : roundedStationaryHold k = 4 * k + 3 := by
  unfold roundedStationaryHold roundDebit
  omega

theorem roundedStationaryWindow_eq (k balance : Nat) :
    roundedStationaryWindow k balance = if 4 * k + 3 ≤ balance then some (balance - 2) else none := by
  rw [roundedStationaryWindow, roundedStationaryHold_eq]
  by_cases funded : 4 * k + 3 ≤ balance
  · simp only [if_pos funded, Option.some.injEq]
    unfold roundedCut roundDebit roundCredit
    omega
  · simp [funded]

def roundedStationaryRun (k : Nat) : Nat → Nat → Option Nat
  | 0, balance => some balance
  | n + 1, balance => (roundedStationaryWindow k balance).bind (roundedStationaryRun k n)

theorem roundedStationaryRun_succ (k n balance : Nat) :
    roundedStationaryRun k (n + 1) balance =
      if 4 * k + 3 + 2 * n ≤ balance then some (balance - 2 * (n + 1)) else none := by
  induction n generalizing balance with
  | zero => simp [roundedStationaryRun, roundedStationaryWindow_eq]
  | succ n ih =>
      rw [roundedStationaryRun, roundedStationaryWindow_eq]
      by_cases funded : 4 * k + 3 ≤ balance
      · rw [if_pos funded]
        change roundedStationaryRun k (n + 1) (balance - 2) = _
        rw [ih]
        have lastFunded : 4 * k + 3 + 2 * n ≤ balance - 2 ↔
            4 * k + 3 + 2 * (n + 1) ≤ balance := by
          constructor <;> intro enough <;> omega
        have totalLoss : 2 + 2 * (n + 1) = 2 * (n + 1 + 1) := by omega
        simp only [lastFunded, Nat.sub_sub, totalLoss]
      · have lastRefused : ¬ 4 * k + 3 + 2 * (n + 1) ≤ balance := by omega
        simp [funded, lastRefused]

private def halfUnitFormat : Format := ⟨2, by decide, 1001⟩
private def exactThreshold : Balance halfUnitFormat := ⟨⟨126, by decide⟩, ⟨0, by decide⟩⟩
private def midpointHold : Reservation exactThreshold := ⟨63, 189, by decide⟩
private def endpointHold : Reservation exactThreshold := ⟨189, 0, by decide⟩

/-- The report's split rounding holds 127 coarse units for the K=31 window.
At 126 coarse units the exact ledger funds and preserves both equal-receipt cuts. -/
theorem stationary_rounding_at_31 :
    roundedStationaryHold 31 = 127 ∧
    roundedStationaryRun 31 437 1000 = some 126 ∧
    roundedStationaryWindow 31 126 = none ∧
    reserve exactThreshold 63 189 = .ok midpointHold ∧
    midpointHold.post ⟨63, 0, 63⟩ = .ok exactThreshold ∧
    endpointHold.post ⟨189, 0, 189⟩ = .ok exactThreshold := by
  refine ⟨rfl, (roundedStationaryRun_succ 31 436 1000).trans rfl, rfl, ?_, ?_, ?_⟩
  · exact reserve_at_equality exactThreshold 63 189 rfl
  · exact midpointHold.post_balanced ⟨63, 0, 63⟩ (by decide) rfl
  · exact endpointHold.post_balanced ⟨189, 0, 189⟩ (by decide) rfl

end Controls
end Navier.Semantics.QuantizedWork.Ledger
