import Navier.Arithmetic.PolygonConstructionAdmission
import Navier.Arithmetic.PolygonSlabUpdate
import Navier.Arithmetic.PolygonCellGuard

/-!
The emitted constructor performs a complete ascending chain on one history.
Its stored charges, absolute radii and cuts are obtained from actual slab updates.
-/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.PolygonConstructionAdmission
open reference.operations reference.transport.periodic.audit.polygon

namespace Navier.SourceProofs.Arithmetic.PolygonConstruction

set_option autoImplicit false
set_option exponentiation.threshold 16384
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : Inhabited FiniteBinary64 := ⟨FiniteBinary64.ZERO⟩

def initialHistory (inherited : reference.history.AmountRadius) : PolygonHistory :=
  { charges := Array.repeat 8#usize (reference.Register.ZERO 132#usize),
    radii := Array.repeat 8#usize (reference.Register.ZERO 132#usize),
    cuts := Array.repeat 8#usize (reference.Register.ZERO 34#usize),
    radius := inherited, elapsed := reference.history.ElapsedTime.ZERO }

def writtenHistory (history : PolygonHistory) (slab : Std.Usize) (update : SlabUpdate) :
    PolygonHistory :=
  { charges := history.charges.set slab update.charge,
    radii := history.radii.set slab update.radius,
    cuts := history.cuts.set slab update.elapsed,
    radius := update.radius, elapsed := update.elapsed }

def boundOf (input : PolygonInput) (history : PolygonHistory) : PolygonBound :=
  { source := input.source, rates := input.rates, slabs := input.slabs, inherited := input.inherited,
    charges := history.charges, radii := history.radii, cuts := history.cuts }

def firstAt (input : PolygonInput) (index : Nat) : Slice FiniteBinary64 :=
  if index = 0 then input.source else (slabAt input (index - 1)).endpoint

private theorem firstAt_next (input : PolygonInput) (index : Nat) :
    firstAt input (index + 1) = (slabAt input index).endpoint := by
  simp only [firstAt, Nat.succ_ne_zero, ↓reduceIte,
    Nat.add_sub_cancel]

private theorem new_history (inherited : reference.history.AmountRadius) :
    PolygonHistory.new inherited = ok (initialHistory inherited) := by
  simp only [PolygonHistory.new, reference.history.AmountRadius.Insts.CoreCloneClone.clone,
    clone_spec, bind_tc_ok, initialHistory, reference.Register.ZERO]

private theorem update_array {α : Type} {width : Std.Usize} (array : Array α width)
    (slab : Std.Usize) (value : α) (inside : slab.val < width.val) :
    Array.update array slab value = ok (array.set slab value) := by
  obtain ⟨updated, called, same⟩ := spec_imp_exists
    (Array.update_spec array slab value (by simpa using inside))
  simpa only [same] using called

theorem history_advance_success (history : PolygonHistory) (first last : Slice FiniteBinary64)
    (rates : Array Std.U64 2#usize) (duration : reference.duration.Duration) (slab : Std.Usize)
    (update : SlabUpdate) (inside : slab.val < 8)
    (called : advance_slab first last rates duration slab history.radius history.elapsed = ok (.Ok update)) :
    PolygonHistory.advance history first last rates duration slab =
      ok (.Ok (), writtenHistory history slab update) := by
  simp! only [PolygonHistory.advance, called, core.result.Result.Insts.CoreOpsTry.branch,
    bind_tc_ok, update_array history.charges slab update.charge inside,
    update_array history.radii slab update.radius inside,
    update_array history.cuts slab update.elapsed inside,
    reference.history.AmountRadius.Insts.CoreCloneClone.clone,
    reference.history.ElapsedTime.Insts.CoreCloneClone.clone, clone_spec, writtenHistory]

theorem history_advance_refusal (history : PolygonHistory) (first last : Slice FiniteBinary64)
    (rates : Array Std.U64 2#usize) (duration : reference.duration.Duration) (slab : Std.Usize)
    (error : PolygonError)
    (called : advance_slab first last rates duration slab history.radius history.elapsed = ok (.Err error)) :
    PolygonHistory.advance history first last rates duration slab = ok (.Err error, history) := by
  simp! only [PolygonHistory.advance, called, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from, bind_tc_ok]

private theorem read_slab (input : PolygonInput) (slab : Std.Usize)
    (inside : slab.val < input.slabs.val.length) :
    Slice.index_usize input.slabs slab = ok (slabAt input slab.val) := by
  obtain ⟨current, called, same⟩ := spec_imp_exists
    (Slice.index_usize_spec input.slabs slab inside)
  simpa only [slabAt, List.getElem?_eq_getElem inside, Option.getD_some, same] using called

private theorem construct_terminal (input : PolygonInput) (slab : Std.Usize)
    (first : Slice FiniteBinary64) (history : PolygonHistory)
    (finished : slab ≥ Slice.len input.slabs) :
    PolygonInput.construct_from input slab first history = ok (.Ok (), history) := by
  rw [PolygonInput.construct_from.eq_def]
  simp only [if_pos finished]

private theorem construct_refusal (input : PolygonInput) (slab : Std.Usize)
    (first : Slice FiniteBinary64) (history : PolygonHistory) (error : PolygonError)
    (inside : slab.val < input.slabs.val.length)
    (called : advance_slab first (slabAt input slab.val).endpoint input.rates
      (slabAt input slab.val).duration slab history.radius history.elapsed = ok (.Err error)) :
    PolygonInput.construct_from input slab first history = ok (.Err error, history) := by
  rw [PolygonInput.construct_from.eq_def]
  simp! only [if_neg (show ¬slab ≥ Slice.len input.slabs by scalar_tac),
    read_slab input slab inside, history_advance_refusal _ _ _ _ _ _ _ called,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from, bind_tc_ok]

private theorem construct_next (input : PolygonInput) (slab next : Std.Usize)
    (first : Slice FiniteBinary64) (history : PolygonHistory) (update : SlabUpdate)
    (inside : slab.val < input.slabs.val.length) (slot : slab.val < 8)
    (called : advance_slab first (slabAt input slab.val).endpoint input.rates
      (slabAt input slab.val).duration slab history.radius history.elapsed = ok (.Ok update))
    (increment : slab + 1#usize = ok next) :
    PolygonInput.construct_from input slab first history =
      PolygonInput.construct_from input next (slabAt input slab.val).endpoint
        (writtenHistory history slab update) := by
  rw [PolygonInput.construct_from.eq_def]
  simp! only [if_neg (show ¬slab ≥ Slice.len input.slabs by scalar_tac),
    read_slab input slab inside, history_advance_success _ _ _ _ _ _ _ slot called,
    core.result.Result.Insts.CoreOpsTry.branch, increment, bind_tc_ok]

/-- Each successful frame writes one absolute slot before carrying that history onward. -/
inductive Chain (input : PolygonInput) : Std.Usize → Slice FiniteBinary64 → PolygonHistory →
    core.result.Result Unit PolygonError → PolygonHistory → Nat → Prop
  | terminal (slab : Std.Usize) (first : Slice FiniteBinary64) (history : PolygonHistory)
      (finished : slab ≥ Slice.len input.slabs) : Chain input slab first history (.Ok ()) history 1
  | refusal (slab : Std.Usize) (first : Slice FiniteBinary64) (history : PolygonHistory)
      (error : PolygonError) (inside : slab.val < input.slabs.val.length)
      (called : advance_slab first (slabAt input slab.val).endpoint input.rates
        (slabAt input slab.val).duration slab history.radius history.elapsed = ok (.Err error)) :
      Chain input slab first history (.Err error) history 1
  | next (slab next : Std.Usize) (first : Slice FiniteBinary64) (history : PolygonHistory)
      (update : SlabUpdate) (returned : core.result.Result Unit PolygonError)
      (final : PolygonHistory) (frames : Nat)
      (inside : slab.val < input.slabs.val.length) (slot : slab.val < 8)
      (called : advance_slab first (slabAt input slab.val).endpoint input.rates
        (slabAt input slab.val).duration slab history.radius history.elapsed = ok (.Ok update))
      (increment : slab + 1#usize = ok next) (advanced : next.val = slab.val + 1)
      (rest : Chain input next (slabAt input slab.val).endpoint
        (writtenHistory history slab update) returned final frames) :
      Chain input slab first history returned final (frames + 1)

theorem chain_called (input : PolygonInput) (slab : Std.Usize) (first : Slice FiniteBinary64)
    (history : PolygonHistory) (returned : core.result.Result Unit PolygonError)
    (final : PolygonHistory) (frames : Nat) (chain : Chain input slab first history returned final frames) :
    PolygonInput.construct_from input slab first history = ok (returned, final) := by
  induction chain with
  | terminal slab first history finished => exact construct_terminal input slab first history finished
  | refusal slab first history error inside called => exact construct_refusal input slab first history error inside called
  | next slab next first history update returned final frames inside slot called increment advanced rest ih =>
    exact (construct_next input slab next first history update inside slot called increment).trans ih

theorem chain_frames_bound (input : PolygonInput) (slab : Std.Usize) (first : Slice FiniteBinary64)
    (history : PolygonHistory) (returned : core.result.Result Unit PolygonError)
    (final : PolygonHistory) (frames : Nat) (chain : Chain input slab first history returned final frames) :
    frames ≤ input.slabs.val.length - slab.val + 1 := by
  induction chain with
  | terminal => omega
  | refusal => omega
  | next slab next first history update returned final frames inside slot called increment advanced rest ih => omega

def SlabAdmissions (input : PolygonInput) : Prop :=
  ∀ index, index < input.slabs.val.length →
    PolygonTraversal.Admitted (firstAt input index) (slabAt input index).endpoint input.rates
      (slabAt input index).duration

def CoherentSlabs (input : PolygonInput) : Prop :=
  ∀ index, index < input.slabs.val.length →
    PeriodicReference.ValidValues (slabAt input index).endpoint.val ∧
      Duration.Valid (slabAt input index).duration

private theorem finite_nodes (nodes : Slice FiniteBinary64) (valid : PeriodicReference.ValidValues nodes.val) :
    PolygonTraversal.FiniteNodes nodes := by
  intro cell inside
  have admitted := valid cell inside
  have finite := admitted.1.1.1
  simpa only [getElem!_pos nodes.val cell inside, FiniteDecoding.unsigned_exponent] using finite

theorem original_slab_admissions (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius)
    (valid : PeriodicAdmission.ValidInput model)
    (shape : PolygonConstructionAdmission.Admitted (originalInput model slabs inherited))
    (coherent : CoherentSlabs (originalInput model slabs inherited)) :
    SlabAdmissions (originalInput model slabs inherited) := by
  let input := originalInput model slabs inherited
  have rate_finite : ∀ index : Fin 2, Word.exponent (PolygonCharge.rateWord input.rates index) < 2047 := by
    intro index
    fin_cases index
    · simpa only [input, originalInput, PolygonCharge.rateWord, PolygonCharge.arrayWord,
        Array.make, List.getElem_cons_zero, FiniteDecoding.unsigned_exponent] using valid.right.1.1.1
    · simpa only [input, originalInput, PolygonCharge.rateWord, PolygonCharge.arrayWord,
        Array.make, List.getElem_cons_succ, List.getElem_cons_zero, FiniteDecoding.unsigned_exponent]
        using valid.left.1.1.1
  intro index inside
  have current_shape := (shape.shape index (Nat.zero_le _) inside).1
  have current_valid := coherent index inside
  have predecessor_shape : (firstAt input index).val.length = model.source.val.length := by
    unfold firstAt
    split_ifs with zero
    · rfl
    · exact (shape.shape (index - 1) (Nat.zero_le _) (by omega)).1
  have predecessor_finite : PolygonTraversal.FiniteNodes (firstAt input index) := by
    unfold firstAt
    split_ifs with zero
    · exact finite_nodes model.source valid.source
    · exact finite_nodes _ (coherent (index - 1) (by omega)).1
  refine ⟨current_shape.trans predecessor_shape.symm, ?_, ?_, predecessor_finite,
    finite_nodes _ current_valid.1, rate_finite, current_valid.2⟩
  · rw [predecessor_shape]; have := valid.minimum; omega
  · rw [predecessor_shape]; exact valid.maximum

theorem construct_from_spec (input : PolygonInput) (slab : Std.Usize) (history : PolygonHistory)
    (bounded : input.slabs.val.length ≤ 8) (admissions : SlabAdmissions input) :
    ∃ returned final frames,
      PolygonInput.construct_from input slab (firstAt input slab.val) history = ok (returned, final) ∧
      Chain input slab (firstAt input slab.val) history returned final frames ∧ frames ≤ 9 := by
  generalize remaining_eq : input.slabs.val.length - slab.val = remaining
  induction remaining using Nat.strong_induction_on generalizing slab history with
  | h remaining ih =>
    by_cases finished : slab ≥ Slice.len input.slabs
    · have chain := Chain.terminal (input := input) slab (firstAt input slab.val) history finished
      exact ⟨.Ok (), history, 1, chain_called _ _ _ _ _ _ _ chain, chain, by omega⟩
    have inside : slab.val < input.slabs.val.length := by scalar_tac
    obtain ⟨returned, called, checked⟩ := spec_imp_exists
      (PolygonSlabUpdate.advance_slab_spec (firstAt input slab.val) (slabAt input slab.val).endpoint
        input.rates (slabAt input slab.val).duration slab history.radius history.elapsed
        (admissions slab.val inside))
    cases returned with
    | Err error =>
      have chain := Chain.refusal (input := input) slab (firstAt input slab.val) history error inside called
      exact ⟨.Err error, history, 1, chain_called _ _ _ _ _ _ _ chain, chain, by omega⟩
    | Ok update =>
      have large : 8 ≤ Std.Usize.max := by scalar_tac
      obtain ⟨next, increment, arithmetic⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := slab) (y := 1#usize) (by change slab.val + 1 ≤ Std.Usize.max; omega))
      have advanced : next.val = slab.val + 1 := by scalar_tac
      have smaller : input.slabs.val.length - next.val < remaining := by omega
      obtain ⟨result, final, frames, rest_called, rest, frame_bound⟩ :=
        ih (input.slabs.val.length - next.val) smaller next (writtenHistory history slab update) rfl
      have next_first : firstAt input next.val = (slabAt input slab.val).endpoint := by
        rw [advanced]; exact firstAt_next input slab.val
      rw [next_first] at rest
      have chain := Chain.next slab next (firstAt input slab.val) history update result final frames
        inside (by omega) called increment advanced rest
      refine ⟨result, final, frames + 1, chain_called _ _ _ _ _ _ _ chain, chain, ?_⟩
      have := chain_frames_bound _ _ _ _ _ _ _ chain
      omega

def slabNumerator (input : PolygonInput) (index : Nat) : Nat :=
  PolygonSlabUpdate.chargeNumerator (firstAt input index) (slabAt input index).endpoint input.rates
    (slabAt input index).duration.bits

def chargePrefix (input : PolygonInput) (count : Nat) : Nat :=
  ∑ index ∈ Finset.range count, slabNumerator input index

def timePrefix (input : PolygonInput) (count : Nat) : Nat :=
  ∑ index ∈ Finset.range count, Word.magnitude (slabAt input index).duration.bits

def slot {width : Std.Usize} (array : Array (reference.Register width) 8#usize) (index : Nat) :
    reference.Register width :=
  (array.val[index]?).getD (reference.Register.ZERO width)

/-- The radius and cut at a slot are absolute prefixes, including the inherited radius. -/
structure StoredPrefix (input : PolygonInput) (count : Nat) (history : PolygonHistory) : Prop where
  radius : denote history.radius = denote input.inherited + chargePrefix input count
  elapsed : denote history.elapsed = timePrefix input count
  charges : ∀ index, index < count → denote (slot history.charges index) = slabNumerator input index
  radii : ∀ index, index < count →
    denote (slot history.radii index) = denote input.inherited + chargePrefix input (index + 1)
  cuts : ∀ index, index < count → denote (slot history.cuts index) = timePrefix input (index + 1)
  unused : ∀ index, count ≤ index → index < 8 →
    slot history.charges index = reference.Register.ZERO 132#usize ∧
    slot history.radii index = reference.Register.ZERO 132#usize ∧
    slot history.cuts index = reference.Register.ZERO 34#usize

private theorem chargePrefix_succ (input : PolygonInput) (count : Nat) :
    chargePrefix input (count + 1) = chargePrefix input count + slabNumerator input count :=
  Finset.sum_range_succ _ count

private theorem timePrefix_succ (input : PolygonInput) (count : Nat) :
    timePrefix input (count + 1) = timePrefix input count + Word.magnitude (slabAt input count).duration.bits :=
  Finset.sum_range_succ _ count

private theorem chargePrefix_zero (input : PolygonInput) : chargePrefix input 0 = 0 := rfl
private theorem timePrefix_zero (input : PolygonInput) : timePrefix input 0 = 0 := rfl

private theorem slot_set_self {width : Std.Usize} (array : Array (reference.Register width) 8#usize)
    (slab : Std.Usize) (value : reference.Register width) (inside : slab.val < 8) :
    slot (array.set slab value) slab.val = value := by
  have bound : slab.val < array.val.length := by rw [array.property]; exact inside
  simp only [slot, Array.set_val_eq, List.getElem?_set_self bound, Option.getD_some]

private theorem slot_set_other {width : Std.Usize} (array : Array (reference.Register width) 8#usize)
    (slab : Std.Usize) (value : reference.Register width) (index : Nat) (different : slab.val ≠ index) :
    slot (array.set slab value) index = slot array index := by
  simp only [slot, Array.set_val_eq, List.getElem?_set_ne different]

private theorem slot_repeat {width : Std.Usize} (value : reference.Register width) (index : Nat)
    (inside : index < 8) : slot (Array.repeat 8#usize value) index = value := by
  have bound : index < (8#usize).val := inside
  simp only [slot, Array.repeat, List.getElem?_replicate, bound, ↓reduceIte, Option.getD_some]

private theorem zero_register (width : Std.Usize) : denote (reference.Register.ZERO width) = 0 := by
  unfold reference.Register.ZERO denote
  exact Tolerance.value_repeat_zero (N := width) width.val (le_refl _)

theorem initial_stored_prefix (input : PolygonInput) :
    StoredPrefix input 0 (initialHistory input.inherited) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change denote input.inherited = denote input.inherited + chargePrefix input 0
    rw [chargePrefix_zero, Nat.add_zero]
  · change denote reference.history.ElapsedTime.ZERO = timePrefix input 0
    rw [reference.history.ElapsedTime.ZERO, zero_register, timePrefix_zero]
  · intro index inside; exact False.elim (Nat.not_lt_zero index inside)
  · intro index inside; exact False.elim (Nat.not_lt_zero index inside)
  · intro index inside; exact False.elim (Nat.not_lt_zero index inside)
  · intro index lower inside
    change slot (Array.repeat 8#usize (reference.Register.ZERO 132#usize)) index =
        reference.Register.ZERO 132#usize ∧
      slot (Array.repeat 8#usize (reference.Register.ZERO 132#usize)) index =
        reference.Register.ZERO 132#usize ∧
      slot (Array.repeat 8#usize (reference.Register.ZERO 34#usize)) index =
        reference.Register.ZERO 34#usize
    exact ⟨slot_repeat _ index inside, slot_repeat _ index inside, slot_repeat _ index inside⟩

theorem stored_prefix_next (input : PolygonInput) (slab : Std.Usize) (history : PolygonHistory)
    (update : SlabUpdate) (inside : slab.val < 8) (prior : StoredPrefix input slab.val history)
    (checked : PolygonSlabUpdate.Outcome (firstAt input slab.val) (slabAt input slab.val).endpoint
      input.rates (slabAt input slab.val).duration slab history.radius history.elapsed (.Ok update)) :
    StoredPrefix input (slab.val + 1) (writtenHistory history slab update) := by
  have charge : denote update.charge = slabNumerator input slab.val := checked.1
  have radius : denote update.radius = denote input.inherited + chargePrefix input (slab.val + 1) := by
    rw [chargePrefix_succ]
    exact checked.2.1.trans (by rw [prior.radius, Nat.add_assoc]; rfl)
  have elapsed : denote update.elapsed = timePrefix input (slab.val + 1) := by
    rw [timePrefix_succ]
    exact checked.2.2.1.trans (by rw [prior.elapsed])
  refine ⟨radius, elapsed, ?_, ?_, ?_, ?_⟩
  · intro index visited
    change denote (slot (history.charges.set slab update.charge) index) = slabNumerator input index
    by_cases current : index = slab.val
    · rw [current, slot_set_self _ _ _ inside]; exact charge
    · rw [slot_set_other _ _ _ _ (Ne.symm current)]
      exact prior.charges index (by omega)
  · intro index visited
    change denote (slot (history.radii.set slab update.radius) index) =
      denote input.inherited + chargePrefix input (index + 1)
    by_cases current : index = slab.val
    · rw [current, slot_set_self _ _ _ inside]; exact radius
    · rw [slot_set_other _ _ _ _ (Ne.symm current)]
      exact prior.radii index (by omega)
  · intro index visited
    change denote (slot (history.cuts.set slab update.elapsed) index) = timePrefix input (index + 1)
    by_cases current : index = slab.val
    · rw [current, slot_set_self _ _ _ inside]; exact elapsed
    · rw [slot_set_other _ _ _ _ (Ne.symm current)]
      exact prior.cuts index (by omega)
  · intro index later bound
    change slot (history.charges.set slab update.charge) index = reference.Register.ZERO 132#usize ∧
      slot (history.radii.set slab update.radius) index = reference.Register.ZERO 132#usize ∧
      slot (history.cuts.set slab update.elapsed) index = reference.Register.ZERO 34#usize
    rw [slot_set_other _ _ _ _ (by omega), slot_set_other _ _ _ _ (by omega),
      slot_set_other _ _ _ _ (by omega)]
    exact prior.unused index (by omega) bound

def NumericalRefusalAt (input : PolygonInput) (slab : Std.Usize) (history : PolygonHistory)
    (error : PolygonError) : Prop :=
  PolygonSlabUpdate.Outcome (firstAt input slab.val) (slabAt input slab.val).endpoint input.rates
    (slabAt input slab.val).duration slab history.radius history.elapsed (.Err error)

theorem chain_meaning (input : PolygonInput) (slab : Std.Usize) (first : Slice FiniteBinary64)
    (history : PolygonHistory) (returned : core.result.Result Unit PolygonError)
    (final : PolygonHistory) (frames : Nat) (admissions : SlabAdmissions input)
    (chain : Chain input slab first history returned final frames)
    (predecessor : first = firstAt input slab.val) (within : slab.val ≤ input.slabs.val.length)
    (prior : StoredPrefix input slab.val history) :
    match returned with
    | .Ok _ => StoredPrefix input input.slabs.val.length final ∧
      frames = input.slabs.val.length - slab.val + 1
    | .Err error => ∃ failed : Std.Usize,
      slab.val ≤ failed.val ∧ failed.val < input.slabs.val.length ∧
      StoredPrefix input failed.val final ∧ NumericalRefusalAt input failed final error ∧
      frames = failed.val - slab.val + 1 := by
  induction chain with
  | terminal slab first history finished =>
    have terminal : input.slabs.val.length ≤ slab.val := by scalar_tac
    have same : slab.val = input.slabs.val.length := by omega
    exact ⟨same ▸ prior, by omega⟩
  | refusal slab first history error inside called =>
    rw [predecessor] at called
    have checked := PolygonSlabUpdate.advance_slab_spec (firstAt input slab.val)
      (slabAt input slab.val).endpoint input.rates (slabAt input slab.val).duration slab
      history.radius history.elapsed (admissions slab.val inside)
    simp only [called, spec_ok] at checked
    exact ⟨slab, le_refl _, inside, prior, checked, by omega⟩
  | next slab next first history update returned final frames inside slot called increment advanced rest ih =>
    rw [predecessor] at called
    have checked := PolygonSlabUpdate.advance_slab_spec (firstAt input slab.val)
      (slabAt input slab.val).endpoint input.rates (slabAt input slab.val).duration slab
      history.radius history.elapsed (admissions slab.val inside)
    simp only [called, spec_ok] at checked
    have next_prefix := stored_prefix_next input slab history update slot prior checked
    rw [← advanced] at next_prefix
    have next_first : (slabAt input slab.val).endpoint = firstAt input next.val := by
      rw [advanced]; exact (firstAt_next input slab.val).symm
    have meaning := ih next_first (by omega) next_prefix
    cases returned with
    | Ok value => exact ⟨meaning.1, by have := meaning.2; omega⟩
    | Err error =>
      obtain ⟨failed, lower, upper, stored, refusal, counted⟩ := meaning
      exact ⟨failed, by omega, upper, stored, refusal, by omega⟩

def Constructed (input : PolygonInput) (bound : PolygonBound) : Prop :=
  ∃ history frames, bound = boundOf input history ∧
    Chain input 0#usize input.source (initialHistory input.inherited) (.Ok ()) history frames ∧
    StoredPrefix input input.slabs.val.length history ∧ frames = input.slabs.val.length + 1

def NumericalRefusal (input : PolygonInput) (error : PolygonError) : Prop :=
  ∃ history frames failed,
    Chain input 0#usize input.source (initialHistory input.inherited) (.Err error) history frames ∧
    failed.val < input.slabs.val.length ∧ StoredPrefix input failed.val history ∧
    NumericalRefusalAt input failed history error ∧ frames = failed.val + 1

def EvaluationOutcome (input : PolygonInput) (budget : PolygonBudget) :
    core.result.Result PolygonBound PolygonError × PolygonBudget → Prop
  | (.Ok bound, updated) => PolygonConstructionAdmission.Admitted input ∧
      Paid budget updated ∧ Constructed input bound
  | (.Err error, updated) =>
      (budget.remaining = 0#usize ∧ error = .Exhausted ∧ updated = budget) ∨
      (Paid budget updated ∧ (PolygonConstructionAdmission.Refusal input error ∨
        (PolygonConstructionAdmission.Admitted input ∧ NumericalRefusal input error)))

def finishedResult (input : PolygonInput) (history : PolygonHistory) :
    core.result.Result Unit PolygonError → core.result.Result PolygonBound PolygonError
  | .Ok _ => .Ok (boundOf input history)
  | .Err error => .Err error

private theorem evaluate_capture_refused (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius)
    (budget updated : PolygonBudget) (error : PolygonError)
    (captured : capture_input model slabs inherited budget = ok (.Err error, updated)) :
    evaluate model slabs inherited budget = ok (.Err error, updated) := by
  simp! only [evaluate, captured, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

private theorem evaluate_capture_constructed (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius)
    (budget updated : PolygonBudget) (input : PolygonInput) (history : PolygonHistory)
    (returned : core.result.Result Unit PolygonError)
    (captured : capture_input model slabs inherited budget = ok (.Ok input, updated))
    (constructed : PolygonInput.construct_from input 0#usize input.source
      (initialHistory input.inherited) = ok (returned, history)) :
    evaluate model slabs inherited budget = ok (finishedResult input history returned, updated) := by
  cases returned <;>
    simp! only [evaluate, captured, constructed, new_history, boundOf, finishedResult, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]

theorem evaluate_chain (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius) (budget : PolygonBudget)
    (returned : core.result.Result Unit PolygonError) (history : PolygonHistory) (frames : Nat)
    (positive : 0 < budget.remaining.val)
    (admitted : PolygonConstructionAdmission.Admitted (originalInput model slabs inherited))
    (chain : Chain (originalInput model slabs inherited) 0#usize model.source (initialHistory inherited)
      returned history frames) :
    ∃ updated, evaluate model slabs inherited budget =
      ok (finishedResult (originalInput model slabs inherited) history returned, updated) ∧ Paid budget updated := by
  obtain ⟨updated, captured, paid⟩ := capture_admitted model slabs inherited budget positive admitted
  exact ⟨updated, evaluate_capture_constructed model slabs inherited budget updated
    (originalInput model slabs inherited) history returned captured (chain_called _ _ _ _ _ _ _ chain), paid⟩

theorem evaluate_structural_refusal (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius) (budget : PolygonBudget)
    (error : PolygonError) (positive : 0 < budget.remaining.val)
    (validated : PolygonInput.validate (originalInput model slabs inherited) = ok (.Err error)) :
    ∃ updated, evaluate model slabs inherited budget = ok (.Err error, updated) ∧ Paid budget updated := by
  obtain ⟨remaining, charged, paid⟩ := GuardBudgets.polygon_charge_positive budget positive
  exact ⟨⟨remaining⟩, evaluate_capture_refused model slabs inherited budget ⟨remaining⟩ error
    (capture_validation_result model slabs inherited budget ⟨remaining⟩ (.Err error) charged validated), paid⟩

/-- Every numerical refusal retains the successful prefix and the first actual failing update. -/
theorem evaluate_spec (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius) (budget : PolygonBudget)
    (valid : PeriodicAdmission.ValidInput model)
    (coherent : CoherentSlabs (originalInput model slabs inherited)) :
    evaluate model slabs inherited budget ⦃ returned =>
      EvaluationOutcome (originalInput model slabs inherited) budget returned ⦄ := by
  obtain ⟨captured, capture_call, checked⟩ := spec_imp_exists
    (capture_input_spec model slabs inherited budget)
  rcases captured with ⟨captured, updated⟩
  cases captured with
  | Err error =>
    rw [evaluate_capture_refused model slabs inherited budget updated error capture_call]
    simp only [spec_ok, EvaluationOutcome]
    rcases checked with exhausted | ⟨paid, refused⟩
    · exact Or.inl exhausted
    · exact Or.inr ⟨paid, Or.inl refused⟩
  | Ok input =>
    obtain ⟨same, shape, paid⟩ := checked
    subst input
    have admissions := original_slab_admissions model slabs inherited valid shape coherent
    obtain ⟨returned, history, frames, construct_call, chain, frame_bound⟩ :=
      construct_from_spec (originalInput model slabs inherited) 0#usize
        (initialHistory inherited) shape.bounded admissions
    have first_zero : firstAt (originalInput model slabs inherited) (0#usize).val = model.source := by
      rfl
    rw [first_zero] at construct_call chain
    have meaning := chain_meaning (originalInput model slabs inherited) 0#usize model.source
      (initialHistory inherited) returned history frames admissions chain first_zero.symm
      (Nat.zero_le _) (initial_stored_prefix _)
    rw [evaluate_capture_constructed model slabs inherited budget updated
      (originalInput model slabs inherited) history returned capture_call construct_call]
    cases returned with
    | Ok value =>
      simp only [finishedResult, spec_ok, EvaluationOutcome]
      exact ⟨shape, paid, history, frames, rfl, chain, meaning.1, by simpa using meaning.2⟩
    | Err error =>
      simp only [finishedResult, spec_ok, EvaluationOutcome]
      obtain ⟨failed, lower, upper, stored, refused, counted⟩ := meaning
      exact Or.inr ⟨paid, Or.inr ⟨shape, history, frames, failed, chain, upper, stored, refused,
        by simpa using counted⟩⟩

theorem public_polygon_spec (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius) (budget : PolygonBudget)
    (valid : PeriodicAdmission.ValidInput model)
    (coherent : CoherentSlabs (originalInput model slabs inherited)) :
    Periodic.polygon model slabs inherited budget ⦃ returned =>
      EvaluationOutcome (originalInput model slabs inherited) budget returned ⦄ := by
  simpa only [Periodic.polygon] using evaluate_spec model slabs inherited budget valid coherent

theorem evaluate_exhausted (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius) (budget : PolygonBudget)
    (empty : budget.remaining = 0#usize) :
    evaluate model slabs inherited budget = ok (.Err .Exhausted, budget) :=
  evaluate_capture_refused model slabs inherited budget budget .Exhausted
    (capture_exhausted model slabs inherited budget empty)

/-- Successful construction retains the admitted shape even without decoder-coherence hypotheses. -/
theorem evaluate_success_shape (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius)
    (budget updated : PolygonBudget) (bound : PolygonBound)
    (called : evaluate model slabs inherited budget = ok (.Ok bound, updated)) :
    ∃ history, bound = boundOf (originalInput model slabs inherited) history ∧
      PolygonConstructionAdmission.Admitted (originalInput model slabs inherited) ∧ Paid budget updated := by
  obtain ⟨captured, capture_call, checked⟩ := spec_imp_exists
    (capture_input_spec model slabs inherited budget)
  rcases captured with ⟨captured, paid_budget⟩
  cases captured with
  | Err error =>
    have refused := evaluate_capture_refused model slabs inherited budget paid_budget error capture_call
    rw [refused] at called
    simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at called
  | Ok input =>
    obtain ⟨same, shape, paid⟩ := checked
    subst input
    unfold evaluate at called
    simp! only [capture_call, new_history, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch] at called
    cases constructed : PolygonInput.construct_from (originalInput model slabs inherited) 0#usize
        (originalInput model slabs inherited).source (initialHistory (originalInput model slabs inherited).inherited) with
    | fail error => simp only [constructed, bind_tc_fail, reduceCtorEq] at called
    | div => simp only [constructed, bind_tc_div, reduceCtorEq] at called
    | ok returned =>
      rcases returned with ⟨returned, history⟩
      cases returned with
      | Err error =>
        simp! only [constructed, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, Result.ok.injEq, reduceCtorEq, Prod.mk.injEq, false_and] at called
      | Ok value =>
        simp! only [constructed, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
          Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at called
        obtain ⟨same, budget_same⟩ := called
        refine ⟨history, same.symm, shape, ?_⟩
        simpa only [← budget_same] using paid

theorem successful_guard_admission (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius)
    (budget updated : PolygonBudget) (bound : PolygonBound) (cells : model.source.val.length ≤ 64)
    (called : evaluate model slabs inherited budget = ok (.Ok bound, updated)) :
    PolygonCellGuard.Admitted bound := by
  obtain ⟨history, same, shape, paid⟩ := evaluate_success_shape model slabs inherited budget updated bound called
  rw [same]
  refine ⟨shape.nonempty, shape.bounded, cells, ?_⟩
  intro index inside
  exact (shape.shape index (Nat.zero_le _) inside).1

/-- Every actual return keeps the caller's one debit, including malformed numerical inputs. -/
theorem retained_debit (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius)
    (budget updated : PolygonBudget) (returned : core.result.Result PolygonBound PolygonError)
    (called : evaluate model slabs inherited budget = ok (returned, updated)) :
    if budget.remaining = 0#usize then returned = .Err .Exhausted ∧ updated = budget
    else Paid budget updated := by
  obtain ⟨captured, capture_call, checked⟩ := spec_imp_exists
    (capture_input_spec model slabs inherited budget)
  rcases captured with ⟨captured, paid_budget⟩
  cases captured with
  | Err error =>
    have refused := evaluate_capture_refused model slabs inherited budget paid_budget error capture_call
    rw [refused] at called
    simp only [Result.ok.injEq, Prod.mk.injEq] at called
    obtain ⟨result_same, budget_same⟩ := called
    rw [← result_same, ← budget_same]
    rcases checked with ⟨empty, exhausted, unchanged⟩ | ⟨paid, refused⟩
    · simp only [if_pos empty, exhausted, unchanged, and_self]
    · have nonempty : budget.remaining ≠ 0#usize := by
        intro empty
        unfold Paid at paid
        rw [empty] at paid
        contradiction
      rw [if_neg nonempty]
      exact paid
  | Ok input =>
    obtain ⟨same, shape, paid⟩ := checked
    subst input
    have nonempty : budget.remaining ≠ 0#usize := by
      intro empty
      unfold Paid at paid
      rw [empty] at paid
      contradiction
    rw [if_neg nonempty]
    unfold evaluate at called
    simp! only [capture_call, new_history, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch] at called
    cases constructed : PolygonInput.construct_from (originalInput model slabs inherited) 0#usize
        (originalInput model slabs inherited).source
        (initialHistory (originalInput model slabs inherited).inherited) with
    | fail error => simp only [constructed, bind_tc_fail, reduceCtorEq] at called
    | div => simp only [constructed, bind_tc_div, reduceCtorEq] at called
    | ok result =>
      rcases result with ⟨result, history⟩
      cases result <;>
        simp! only [constructed, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, Result.ok.injEq, Prod.mk.injEq] at called <;>
        simpa only [← called.2] using paid

theorem public_successful_guard_admission (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius)
    (budget updated : PolygonBudget) (bound : PolygonBound) (cells : model.source.val.length ≤ 64)
    (called : Periodic.polygon model slabs inherited budget = ok (.Ok bound, updated)) :
    PolygonCellGuard.Admitted bound := by
  exact successful_guard_admission model slabs inherited budget updated bound cells
    (by simpa only [Periodic.polygon] using called)

end Navier.SourceProofs.Arithmetic.PolygonConstruction

/-! Exported theorem axiom guards. -/

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstruction.history_advance_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstruction.history_advance_success

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstruction.history_advance_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstruction.history_advance_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstruction.chain_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstruction.chain_called

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstruction.chain_frames_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstruction.chain_frames_bound

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstruction.original_slab_admissions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstruction.original_slab_admissions

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstruction.construct_from_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstruction.construct_from_spec

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstruction.initial_stored_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstruction.initial_stored_prefix

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstruction.stored_prefix_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstruction.stored_prefix_next

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstruction.chain_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstruction.chain_meaning

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstruction.evaluate_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstruction.evaluate_chain

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstruction.evaluate_structural_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstruction.evaluate_structural_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstruction.evaluate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstruction.evaluate_spec

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstruction.public_polygon_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstruction.public_polygon_spec

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstruction.evaluate_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstruction.evaluate_exhausted

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstruction.evaluate_success_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstruction.evaluate_success_shape

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstruction.successful_guard_admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstruction.successful_guard_admission

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstruction.retained_debit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstruction.retained_debit

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonConstruction.public_successful_guard_admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonConstruction.public_successful_guard_admission
