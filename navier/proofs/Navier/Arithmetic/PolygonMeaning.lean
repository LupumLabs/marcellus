import Navier.Arithmetic.PolygonConstruction
import Navier.Endpoint.PolygonGuard
import Navier.Rhs.Meaning

/-!
The stored polygon arithmetic denotes the continuous operator with the actual
stored rates. Chains below are constructed from the source and slab words;
decoder coherence is representation evidence, not physical-family membership.
-/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.Signed Navier.SourceProofs.Arithmetic.TripleRow
open Navier.SourceProofs.Arithmetic.PolygonCharge Navier.SourceProofs.Arithmetic.PolygonTraversal
open Navier.SourceProofs.Arithmetic.PolygonConstructionAdmission
open Navier.SourceProofs.Arithmetic.PolygonConstruction
open reference.operations reference.transport.periodic.audit.polygon
open scoped NNReal

namespace Navier.SourceProofs.Arithmetic.PolygonMeaning

set_option autoImplicit false
set_option exponentiation.threshold 16384
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : Inhabited FiniteBinary64 := ⟨FiniteBinary64.ZERO⟩

def inputRing (model : reference.transport.periodic.Periodic)
    (valid : PeriodicAdmission.ValidInput model) : Navier.Endpoint.Ring :=
  ⟨model.source.val.length, valid.minimum, valid.maximum,
    ⟨model.right_rate.bits, valid.right_nonnegative⟩,
    ⟨model.left_rate.bits, valid.left_nonnegative⟩⟩

noncomputable def storedState (ring : Navier.Endpoint.Ring) (nodes : Slice FiniteBinary64) :
    Navier.Endpoint.State ring :=
  fun cell => PolygonCellGuard.wordValue nodes.val[cell.val]!.bits

noncomputable def node (input : PolygonInput) (ring : Navier.Endpoint.Ring) (count : Nat) :
    Navier.Endpoint.State ring := storedState ring (firstAt input count)

noncomputable def exactDuration (duration : reference.duration.Duration) : ℝ≥0 :=
  ⟨(Word.magnitude duration.bits : ℝ) / 2 ^ 1074, by positivity⟩

noncomputable def amountRadius (radius : reference.history.AmountRadius) : ℝ≥0 :=
  ⟨(denote radius : ℝ) / 2 ^ 4297, by positivity⟩

theorem rationalWord_real (word : Std.U64) :
    (rationalWord word : ℝ) = PolygonCellGuard.wordValue word := by
  simp only [rationalWord, PolygonCellGuard.wordValue, Rat.cast_div,
    Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]

theorem storedState_decoded (ring : Navier.Endpoint.Ring) (nodes : Slice FiniteBinary64)
    (valid : PeriodicReference.ValidValues nodes.val) (cell : Fin ring.cells)
    (inside : cell.val < nodes.val.length) :
    storedState ring nodes cell = AffineGuard.finiteValue nodes.val[cell.val]!.decoded := by
  have coherent : FiniteOperand.Valid nodes.val[cell.val]! := by
    simpa only [getElem!_pos nodes.val cell.val inside] using valid cell.val inside
  rw [storedState, AffineGuard.finiteValue, decoded_signed _ _ coherent]
  rfl

theorem storedState_cellAt (ring : Navier.Endpoint.Ring) (nodes : Slice FiniteBinary64)
    (cell : Fin ring.cells) (inside : cell.val < nodes.val.length) :
    storedState ring nodes cell = PolygonCellGuard.wordValue (PolygonCellGuard.cellAt nodes cell.val).bits := by
  simp only [storedState, PolygonCellGuard.cellAt, getElem!_pos nodes.val cell.val inside,
    List.getElem?_eq_getElem inside, Option.getD_some]

private theorem rationalWord_nonnegative (word : Std.U64) (valid : Word.Admitted word) :
    rationalWord word = Navier.Endpoint.decode word := by
  unfold rationalWord signedWord Navier.Endpoint.decode
  rcases valid.2 with sign | ⟨exponent, fraction⟩
  · simp only [if_pos sign, Int.cast_natCast]
  · have zero : Word.magnitude word = 0 := by simp [Word.magnitude, exponent, fraction]
    simp [zero]

private theorem nextCell_rotation {count : Nat} (cell : Fin count) :
    nextCell count cell.val = (finRotate count cell).val := by
  rw [Navier.SourceProofs.RhsAudit.rotation_next_value]
  unfold nextCell
  split_ifs with last
  · rw [last, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega)]

def endpointParameter (endpoint : PolygonEndpoint) : ℝ :=
  match endpoint with | .Start => 0 | .Finish => 1

theorem rationalResidual_denotes (ring : Navier.Endpoint.Ring)
    (first last : Slice FiniteBinary64) (rates : Array Std.U64 2#usize)
    (duration : reference.duration.Duration) (valid : Duration.Valid duration)
    (shape : first.val.length = ring.cells)
    (right : rateWord rates 0 = ring.right.val) (left : rateWord rates 1 = ring.left.val)
    (endpoint : PolygonEndpoint) (cell : Fin ring.cells) :
    (rationalResidual (cellWords first last endpoint cell.val) rates duration.bits : ℝ) =
      ring.polygonResidual (storedState ring first) (storedState ring last)
        (exactDuration duration) (endpointParameter endpoint) cell := by
  have duration_value := rationalWord_nonnegative duration.bits valid.1
  have right_value := rationalWord_nonnegative ring.right.val ring.right.property
  have left_value := rationalWord_nonnegative ring.left.val ring.left.property
  have first_word : (cellWords first last endpoint cell.val).first = first.val[cell.val]!.bits := rfl
  have last_word : (cellWords first last endpoint cell.val).last = last.val[cell.val]!.bits := rfl
  have at0 : atWord (cellWords first last endpoint cell.val) 0 =
      (endpointNodes first last endpoint).val[previousCell first.val.length cell.val]!.bits := rfl
  have at1 : atWord (cellWords first last endpoint cell.val) 1 =
      (endpointNodes first last endpoint).val[cell.val]!.bits := rfl
  have at2 : atWord (cellWords first last endpoint cell.val) 2 =
      (endpointNodes first last endpoint).val[nextCell first.val.length cell.val]!.bits := rfl
  have time_value : (exactDuration duration : ℝ) = (Navier.Endpoint.decode duration.bits : ℝ) := by
    simp only [Navier.Endpoint.decode, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
    rfl
  have previous := Navier.SourceProofs.RhsAudit.rotation_previous_value cell
  have next := nextCell_rotation cell
  rw [rationalResidual, first_word, last_word, at0, at1, at2, right, left]
  simp only [duration_value, right_value, left_value, Rat.cast_sub, Rat.cast_mul,
    rationalWord_real, time_value]
  cases endpoint <;>
    simp only [endpointParameter, Navier.Endpoint.Ring.polygonResidual_first,
      Navier.Endpoint.Ring.polygonResidual_last, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Navier.Endpoint.Ring.generator_apply, Navier.Endpoint.Ring.outgoing, Rat.cast_add,
      storedState, endpointNodes, previous, ← next, shape, previousCell] <;> ring

theorem partialNorm_denotes (ring : Navier.Endpoint.Ring)
    (first last : Slice FiniteBinary64) (rates : Array Std.U64 2#usize)
    (duration : reference.duration.Duration) (valid : Duration.Valid duration)
    (shape : first.val.length = ring.cells)
    (right : rateWord rates 0 = ring.right.val) (left : rateWord rates 1 = ring.left.val)
    (endpoint : PolygonEndpoint) :
    (partialNorm first last rates duration.bits endpoint first.val.length : ℝ) =
      Navier.Semantics.AmountComparison.amount
        (ring.polygonResidual (storedState ring first) (storedState ring last)
          (exactDuration duration) (endpointParameter endpoint)) := by
  simp only [partialNorm, Rat.cast_sum, Rat.cast_abs, shape,
    Navier.Semantics.AmountComparison.amount]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro cell _
  rw [rationalResidual_denotes ring first last rates duration valid shape right left endpoint cell]

theorem chargeNumerator_denotes (ring : Navier.Endpoint.Ring)
    (first last : Slice FiniteBinary64) (rates : Array Std.U64 2#usize)
    (duration : reference.duration.Duration) (admitted : PolygonTraversal.Admitted first last rates duration)
    (shape : first.val.length = ring.cells)
    (right : rateWord rates 0 = ring.right.val) (left : rateWord rates 1 = ring.left.val) :
    (PolygonSlabUpdate.chargeNumerator first last rates duration.bits : ℝ) / 2 ^ 4297 =
      ring.polygonCharge (storedState ring first) (storedState ring last) (exactDuration duration) := by
  obtain ⟨charge, _, numerator, lattice⟩ := slab_charge_success first last rates duration 0#usize admitted
  change denote charge = PolygonSlabUpdate.chargeNumerator first last rates duration.bits at numerator
  have real_lattice := congrArg (fun value : ℚ => (value : ℝ)) lattice
  simp only [PolygonCharge.radiusValue, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_add, numerator] at real_lattice
  rw [partialNorm_denotes ring first last rates duration admitted.duration_valid shape right left .Start,
    partialNorm_denotes ring first last rates duration admitted.duration_valid shape right left .Finish] at real_lattice
  exact real_lattice

theorem successful_slab_denotes (ring : Navier.Endpoint.Ring)
    (first last : Slice FiniteBinary64) (rates : Array Std.U64 2#usize)
    (duration : reference.duration.Duration) (slab : Std.Usize)
    (radius : reference.history.AmountRadius) (elapsed : reference.history.ElapsedTime)
    (admitted : PolygonTraversal.Admitted first last rates duration)
    (shape : first.val.length = ring.cells)
    (right : rateWord rates 0 = ring.right.val) (left : rateWord rates 1 = ring.left.val)
    (update : SlabUpdate)
    (called : advance_slab first last rates duration slab radius elapsed = ok (.Ok update)) :
    (denote update.charge : ℝ) / 2 ^ 4297 =
        ring.polygonCharge (storedState ring first) (storedState ring last) (exactDuration duration) ∧
      (amountRadius update.radius : ℝ) = (amountRadius radius : ℝ) +
        ring.polygonCharge (storedState ring first) (storedState ring last) (exactDuration duration) ∧
      (denote update.elapsed : ℝ) / 2 ^ 1074 =
        (denote elapsed : ℝ) / 2 ^ 1074 + (exactDuration duration : ℝ) := by
  have checked := PolygonSlabUpdate.advance_slab_spec first last rates duration slab radius elapsed admitted
  simp only [called, spec_ok, PolygonSlabUpdate.Outcome] at checked
  have charged := chargeNumerator_denotes ring first last rates duration admitted shape right left
  refine ⟨by rw [checked.1]; exact charged, ?_, ?_⟩
  · change (denote update.radius : ℝ) / 2 ^ 4297 = (denote radius : ℝ) / 2 ^ 4297 + _
    rw [checked.2.1, Nat.cast_add, add_div, charged]
  · change (denote update.elapsed : ℝ) / 2 ^ 1074 =
      (denote elapsed : ℝ) / 2 ^ 1074 + (Word.magnitude duration.bits : ℝ) / 2 ^ 1074
    rw [checked.2.2.1, Nat.cast_add, add_div]

theorem node_zero (input : PolygonInput) (ring : Navier.Endpoint.Ring) :
    node input ring 0 = storedState ring input.source := rfl

theorem node_succ (input : PolygonInput) (ring : Navier.Endpoint.Ring) (count : Nat) :
    node input ring (count + 1) = storedState ring (slabAt input count).endpoint := by
  simp only [node, firstAt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]

theorem node_shape (input : PolygonInput)
    (shape : PolygonConstructionAdmission.Admitted input) (count : Nat)
    (within : count ≤ input.slabs.val.length) :
    (firstAt input count).val.length = input.source.val.length := by
  unfold firstAt
  split_ifs with zero
  · rfl
  · exact (shape.shape (count - 1) (Nat.zero_le _) (by omega)).1

theorem slabNumerator_denotes (model : reference.transport.periodic.Periodic)
    (valid : PeriodicAdmission.ValidInput model) (slabs : Slice PolygonSlab)
    (inherited : reference.history.AmountRadius)
    (shape : PolygonConstructionAdmission.Admitted (originalInput model slabs inherited))
    (coherent : CoherentSlabs (originalInput model slabs inherited))
    (index : Nat) (inside : index < slabs.val.length) :
    (slabNumerator (originalInput model slabs inherited) index : ℝ) / 2 ^ 4297 =
      (inputRing model valid).polygonCharge
        (node (originalInput model slabs inherited) (inputRing model valid) index)
        (node (originalInput model slabs inherited) (inputRing model valid) (index + 1))
        (exactDuration (slabAt (originalInput model slabs inherited) index).duration) := by
  let input := originalInput model slabs inherited
  have admitted := original_slab_admissions model slabs inherited valid shape coherent index inside
  rw [node_succ]
  exact chargeNumerator_denotes (inputRing model valid) (firstAt input index)
    (slabAt input index).endpoint input.rates (slabAt input index).duration admitted
    (node_shape input shape index inside.le) rfl rfl

theorem slab_duration_positive (input : PolygonInput)
    (shape : PolygonConstructionAdmission.Admitted input) (coherent : CoherentSlabs input)
    (index : Nat) (inside : index < input.slabs.val.length) :
    0 < (exactDuration (slabAt input index).duration : ℝ) := by
  have nonzero := (shape.shape index (Nat.zero_le _) inside).2
  have significand : 0 < (slabAt input index).duration.decoded.significand.val := by scalar_tac
  have magnitude : 0 < Word.magnitude (slabAt input index).duration.bits := by
    rw [← (coherent index inside).2.2.1]
    exact Nat.mul_pos significand (Nat.two_pow_pos _)
  exact div_pos (Nat.cast_pos.mpr magnitude) (by positivity)

private def reindexChain {ring : Navier.Endpoint.Ring} {first last other : Navier.Endpoint.State ring}
    (same : last = other) (chain : Navier.Endpoint.PolygonChain ring first last) :
    Navier.Endpoint.PolygonChain ring first other := same ▸ chain

private theorem reindex_length {ring : Navier.Endpoint.Ring} {first last other : Navier.Endpoint.State ring}
    (same : last = other) (chain : Navier.Endpoint.PolygonChain ring first last) :
    (reindexChain same chain).length = chain.length := by cases same; rfl

private theorem reindex_elapsed {ring : Navier.Endpoint.Ring} {first last other : Navier.Endpoint.State ring}
    (same : last = other) (chain : Navier.Endpoint.PolygonChain ring first last) :
    (reindexChain same chain).elapsed = chain.elapsed := by cases same; rfl

private theorem reindex_charge {ring : Navier.Endpoint.Ring} {first last other : Navier.Endpoint.State ring}
    (same : last = other) (chain : Navier.Endpoint.PolygonChain ring first last) :
    (reindexChain same chain).charge = chain.charge := by cases same; rfl

private theorem reindex_guarded {ring : Navier.Endpoint.Ring} {first last other : Navier.Endpoint.State ring}
    (same : last = other) (chain : Navier.Endpoint.PolygonChain ring first last)
    (cell : Fin ring.cells) (inherited : ℝ≥0) (threshold : ℝ) :
    (reindexChain same chain).CellGuarded cell inherited threshold ↔ chain.CellGuarded cell inherited threshold := by
  cases same; rfl

private def reindexStart {ring : Navier.Endpoint.Ring} {first last other : Navier.Endpoint.State ring}
    (same : first = other) (chain : Navier.Endpoint.PolygonChain ring first last) :
    Navier.Endpoint.PolygonChain ring other last := same ▸ chain

private theorem reindexStart_length {ring : Navier.Endpoint.Ring} {first last other : Navier.Endpoint.State ring}
    (same : first = other) (chain : Navier.Endpoint.PolygonChain ring first last) :
    (reindexStart same chain).length = chain.length := by cases same; rfl

private theorem reindexStart_elapsed {ring : Navier.Endpoint.Ring} {first last other : Navier.Endpoint.State ring}
    (same : first = other) (chain : Navier.Endpoint.PolygonChain ring first last) :
    (reindexStart same chain).elapsed = chain.elapsed := by cases same; rfl

private theorem reindexStart_charge {ring : Navier.Endpoint.Ring} {first last other : Navier.Endpoint.State ring}
    (same : first = other) (chain : Navier.Endpoint.PolygonChain ring first last) :
    (reindexStart same chain).charge = chain.charge := by cases same; rfl

private theorem reindexStart_guarded {ring : Navier.Endpoint.Ring} {first last other : Navier.Endpoint.State ring}
    (same : first = other) (chain : Navier.Endpoint.PolygonChain ring first last)
    (cell : Fin ring.cells) (inherited : ℝ≥0) (threshold : ℝ) :
    (reindexStart same chain).CellGuarded cell inherited threshold ↔ chain.CellGuarded cell inherited threshold := by
  cases same; rfl

/-- The suffix is built from the exact stored duration words and shared decoded nodes. -/
noncomputable def chainFrom (input : PolygonInput) (ring : Navier.Endpoint.Ring)
    (shape : PolygonConstructionAdmission.Admitted input) (coherent : CoherentSlabs input)
    (start : Nat) : (count : Nat) → start + count ≤ input.slabs.val.length →
      Navier.Endpoint.PolygonChain ring (node input ring start) (node input ring (start + count))
  | 0, _ => .nil (node input ring start)
  | count + 1, within => by
      have endpoint_eq : start + (count + 1) = (start + 1) + count := by omega
      exact reindexChain (congrArg (node input ring) endpoint_eq.symm)
        (Navier.Endpoint.PolygonChain.cons
          (exactDuration (slabAt input start).duration)
          (slab_duration_positive input shape coherent start (by omega))
          (chainFrom input ring shape coherent (start + 1) count (by omega)))
termination_by count => count

noncomputable def decodedChain (model : reference.transport.periodic.Periodic)
    (valid : PeriodicAdmission.ValidInput model) (slabs : Slice PolygonSlab)
    (inherited : reference.history.AmountRadius)
    (shape : PolygonConstructionAdmission.Admitted (originalInput model slabs inherited))
    (coherent : CoherentSlabs (originalInput model slabs inherited))
    (count : Nat) (within : count ≤ slabs.val.length) :
    Navier.Endpoint.PolygonChain (inputRing model valid) (storedState (inputRing model valid) model.source)
      (node (originalInput model slabs inherited) (inputRing model valid) count) :=
  reindexStart (node_zero (originalInput model slabs inherited) (inputRing model valid))
    (reindexChain (congrArg (node (originalInput model slabs inherited) (inputRing model valid))
      (Nat.zero_add count))
      (chainFrom (originalInput model slabs inherited) (inputRing model valid) shape coherent 0 count
        (by simpa only [Nat.zero_add, originalInput] using within)))

theorem chainFrom_length (input : PolygonInput) (ring : Navier.Endpoint.Ring)
    (shape : PolygonConstructionAdmission.Admitted input) (coherent : CoherentSlabs input)
    (start count : Nat) (within : start + count ≤ input.slabs.val.length) :
    (chainFrom input ring shape coherent start count within).length = count := by
  induction count generalizing start with
  | zero => simp [chainFrom, Navier.Endpoint.PolygonChain.length]
  | succ count ih => simp [chainFrom, reindex_length, Navier.Endpoint.PolygonChain.length, ih]

private theorem timePrefix_next (input : PolygonInput) (count : Nat) :
    timePrefix input (count + 1) = timePrefix input count + Word.magnitude (slabAt input count).duration.bits :=
  Finset.sum_range_succ _ count

private theorem chargePrefix_next (input : PolygonInput) (count : Nat) :
    chargePrefix input (count + 1) = chargePrefix input count + slabNumerator input count :=
  Finset.sum_range_succ _ count

theorem chainFrom_elapsed (input : PolygonInput) (ring : Navier.Endpoint.Ring)
    (shape : PolygonConstructionAdmission.Admitted input) (coherent : CoherentSlabs input)
    (start count : Nat) (within : start + count ≤ input.slabs.val.length) :
    ((chainFrom input ring shape coherent start count within).elapsed : ℝ) =
      (timePrefix input (start + count) : ℝ) / 2 ^ 1074 - (timePrefix input start : ℝ) / 2 ^ 1074 := by
  induction count generalizing start with
  | zero => simp [chainFrom, Navier.Endpoint.PolygonChain.elapsed]
  | succ count ih =>
    simp only [chainFrom, reindex_elapsed, Navier.Endpoint.PolygonChain.elapsed]
    rw [NNReal.coe_add, ih]
    change (Word.magnitude (slabAt input start).duration.bits : ℝ) / 2 ^ 1074 +
      ((timePrefix input (start + 1 + count) : ℝ) / 2 ^ 1074 -
        (timePrefix input (start + 1) : ℝ) / 2 ^ 1074) = _
    rw [timePrefix_next, Nat.cast_add, add_div]
    rw [show start + (count + 1) = start + 1 + count by omega]
    ring

theorem chainFrom_charge (model : reference.transport.periodic.Periodic)
    (valid : PeriodicAdmission.ValidInput model) (slabs : Slice PolygonSlab)
    (inherited : reference.history.AmountRadius)
    (shape : PolygonConstructionAdmission.Admitted (originalInput model slabs inherited))
    (coherent : CoherentSlabs (originalInput model slabs inherited))
    (start count : Nat) (within : start + count ≤ slabs.val.length) :
    ((chainFrom (originalInput model slabs inherited) (inputRing model valid) shape coherent start count within).charge : ℝ) =
      (chargePrefix (originalInput model slabs inherited) (start + count) : ℝ) / 2 ^ 4297 -
        (chargePrefix (originalInput model slabs inherited) start : ℝ) / 2 ^ 4297 := by
  induction count generalizing start with
  | zero => simp [chainFrom, Navier.Endpoint.PolygonChain.charge]
  | succ count ih =>
    simp only [chainFrom, reindex_charge, Navier.Endpoint.PolygonChain.charge]
    rw [NNReal.coe_add, ih]
    change (inputRing model valid).polygonCharge _ _ _ + _ = _
    rw [← slabNumerator_denotes model valid slabs inherited shape coherent start (by omega),
      chargePrefix_next, Nat.cast_add, add_div]
    rw [show start + (count + 1) = start + 1 + count by omega]
    ring

theorem decodedChain_length (model : reference.transport.periodic.Periodic)
    (valid : PeriodicAdmission.ValidInput model) (slabs : Slice PolygonSlab)
    (inherited : reference.history.AmountRadius)
    (shape : PolygonConstructionAdmission.Admitted (originalInput model slabs inherited))
    (coherent : CoherentSlabs (originalInput model slabs inherited))
    (count : Nat) (within : count ≤ slabs.val.length) :
    (decodedChain model valid slabs inherited shape coherent count within).length = count := by
  simp only [decodedChain, reindexStart_length, reindex_length, chainFrom_length]

theorem decodedChain_elapsed (model : reference.transport.periodic.Periodic)
    (valid : PeriodicAdmission.ValidInput model) (slabs : Slice PolygonSlab)
    (inherited : reference.history.AmountRadius)
    (shape : PolygonConstructionAdmission.Admitted (originalInput model slabs inherited))
    (coherent : CoherentSlabs (originalInput model slabs inherited))
    (count : Nat) (within : count ≤ slabs.val.length) :
    ((decodedChain model valid slabs inherited shape coherent count within).elapsed : ℝ) =
      (timePrefix (originalInput model slabs inherited) count : ℝ) / 2 ^ 1074 := by
  simp only [decodedChain, reindexStart_elapsed, reindex_elapsed, chainFrom_elapsed, Nat.zero_add]
  have zero : timePrefix (originalInput model slabs inherited) 0 = 0 := rfl
  rw [zero, Nat.cast_zero, zero_div, sub_zero]

theorem decodedChain_charge (model : reference.transport.periodic.Periodic)
    (valid : PeriodicAdmission.ValidInput model) (slabs : Slice PolygonSlab)
    (inherited : reference.history.AmountRadius)
    (shape : PolygonConstructionAdmission.Admitted (originalInput model slabs inherited))
    (coherent : CoherentSlabs (originalInput model slabs inherited))
    (count : Nat) (within : count ≤ slabs.val.length) :
    ((decodedChain model valid slabs inherited shape coherent count within).charge : ℝ) =
      (chargePrefix (originalInput model slabs inherited) count : ℝ) / 2 ^ 4297 := by
  simp only [decodedChain, reindexStart_charge, reindex_charge, chainFrom_charge, Nat.zero_add]
  have zero : chargePrefix (originalInput model slabs inherited) 0 = 0 := rfl
  rw [zero, Nat.cast_zero, zero_div, sub_zero]

noncomputable def prefixRadius (input : PolygonInput) (count : Nat) : ℝ≥0 :=
  ⟨((denote input.inherited + chargePrefix input count : Nat) : ℝ) / 2 ^ 4297, by positivity⟩

theorem prefixRadius_zero (input : PolygonInput) : prefixRadius input 0 = amountRadius input.inherited := by
  apply NNReal.eq
  change ((denote input.inherited + chargePrefix input 0 : Nat) : ℝ) / 2 ^ 4297 = _
  have zero : chargePrefix input 0 = 0 := rfl
  rw [zero, Nat.add_zero]
  rfl

theorem prefixRadius_succ (model : reference.transport.periodic.Periodic)
    (valid : PeriodicAdmission.ValidInput model) (slabs : Slice PolygonSlab)
    (inherited : reference.history.AmountRadius)
    (shape : PolygonConstructionAdmission.Admitted (originalInput model slabs inherited))
    (coherent : CoherentSlabs (originalInput model slabs inherited))
    (index : Nat) (inside : index < slabs.val.length) :
    prefixRadius (originalInput model slabs inherited) (index + 1) =
      prefixRadius (originalInput model slabs inherited) index +
        Navier.Endpoint.PolygonChain.slabCharge (inputRing model valid)
          (node (originalInput model slabs inherited) (inputRing model valid) index)
          (node (originalInput model slabs inherited) (inputRing model valid) (index + 1))
          (exactDuration (slabAt (originalInput model slabs inherited) index).duration) := by
  apply NNReal.eq
  change ((denote inherited + chargePrefix (originalInput model slabs inherited) (index + 1) : Nat) : ℝ) / 2 ^ 4297 =
    ((denote inherited + chargePrefix (originalInput model slabs inherited) index : Nat) : ℝ) / 2 ^ 4297 + _
  rw [chargePrefix_next, Nat.cast_add, Nat.cast_add, Nat.cast_add, add_div, add_div,
    slabNumerator_denotes model valid slabs inherited shape coherent index inside]
  change _ = _ + (inputRing model valid).polygonCharge _ _ _
  ring

theorem chainFrom_cellGuarded (model : reference.transport.periodic.Periodic)
    (valid : PeriodicAdmission.ValidInput model) (slabs : Slice PolygonSlab)
    (inherited : reference.history.AmountRadius)
    (shape : PolygonConstructionAdmission.Admitted (originalInput model slabs inherited))
    (coherent : CoherentSlabs (originalInput model slabs inherited))
    (start count : Nat) (within : start + count ≤ slabs.val.length)
    (cell : Fin model.source.val.length) (threshold : ℝ)
    (strict : ∀ index, start ≤ index → index < start + count →
      max (node (originalInput model slabs inherited) (inputRing model valid) index cell)
        (node (originalInput model slabs inherited) (inputRing model valid) (index + 1) cell) +
        (prefixRadius (originalInput model slabs inherited) (index + 1) : ℝ) < threshold) :
    (chainFrom (originalInput model slabs inherited) (inputRing model valid) shape coherent start count within).CellGuarded
      cell (prefixRadius (originalInput model slabs inherited) start) threshold := by
  induction count generalizing start with
  | zero => simp [chainFrom, Navier.Endpoint.PolygonChain.CellGuarded, Navier.Endpoint.PolygonChain.Guarded]
  | succ count ih =>
    simp only [chainFrom, reindex_guarded]
    apply (Navier.Endpoint.PolygonChain.cellGuarded_cons _ _ _ _ _ _).mpr
    rw [← prefixRadius_succ model valid slabs inherited shape coherent start (by omega)]
    refine ⟨strict start (le_refl _) (by omega), ?_⟩
    apply ih
    intro index lower upper
    apply strict index (by omega) (by omega)

theorem decodedChain_cellGuarded (model : reference.transport.periodic.Periodic)
    (valid : PeriodicAdmission.ValidInput model) (slabs : Slice PolygonSlab)
    (inherited : reference.history.AmountRadius)
    (shape : PolygonConstructionAdmission.Admitted (originalInput model slabs inherited))
    (coherent : CoherentSlabs (originalInput model slabs inherited))
    (count : Nat) (within : count ≤ slabs.val.length)
    (cell : Fin model.source.val.length) (threshold : ℝ)
    (strict : ∀ index, index < count →
      max (node (originalInput model slabs inherited) (inputRing model valid) index cell)
        (node (originalInput model slabs inherited) (inputRing model valid) (index + 1) cell) +
        ((denote inherited + chargePrefix (originalInput model slabs inherited) (index + 1) : Nat) : ℝ) / 2 ^ 4297 < threshold) :
    (decodedChain model valid slabs inherited shape coherent count within).CellGuarded
      cell (amountRadius inherited) threshold := by
  simp only [decodedChain, reindexStart_guarded, reindex_guarded]
  have guarded := chainFrom_cellGuarded model valid slabs inherited shape coherent 0 count
    (by simpa only [Nat.zero_add] using within) cell threshold
    (by intro index _ inside; exact strict index (by simpa only [Nat.zero_add] using inside))
  rw [prefixRadius_zero] at guarded
  exact guarded

theorem constructed_radius_value (input : PolygonInput) (bound : PolygonBound)
    (constructed : Constructed input bound) (index : Nat) (inside : index < input.slabs.val.length) :
    AffineGuard.radiusValue (slot bound.radii index) =
      ((denote input.inherited + chargePrefix input (index + 1) : Nat) : ℝ) / 2 ^ 4297 := by
  obtain ⟨history, frames, same, chain, stored, counted⟩ := constructed
  rw [same]
  change (denote (slot history.radii index) : ℝ) / 2 ^ 4297 = _
  rw [stored.radii index inside]

theorem constructed_slot_charge (model : reference.transport.periodic.Periodic)
    (valid : PeriodicAdmission.ValidInput model) (slabs : Slice PolygonSlab)
    (inherited : reference.history.AmountRadius)
    (shape : PolygonConstructionAdmission.Admitted (originalInput model slabs inherited))
    (coherent : CoherentSlabs (originalInput model slabs inherited)) (bound : PolygonBound)
    (constructed : Constructed (originalInput model slabs inherited) bound)
    (index : Nat) (inside : index < slabs.val.length) :
    AffineGuard.radiusValue (slot bound.charges index) =
      (inputRing model valid).polygonCharge
        (node (originalInput model slabs inherited) (inputRing model valid) index)
        (node (originalInput model slabs inherited) (inputRing model valid) (index + 1))
        (exactDuration (slabAt (originalInput model slabs inherited) index).duration) := by
  obtain ⟨history, frames, same, chain, stored, counted⟩ := constructed
  rw [same]
  change (denote (slot history.charges index) : ℝ) / 2 ^ 4297 = _
  rw [stored.charges index inside]
  exact slabNumerator_denotes model valid slabs inherited shape coherent index inside

theorem constructed_slot_prefix (model : reference.transport.periodic.Periodic)
    (valid : PeriodicAdmission.ValidInput model) (slabs : Slice PolygonSlab)
    (inherited : reference.history.AmountRadius)
    (shape : PolygonConstructionAdmission.Admitted (originalInput model slabs inherited))
    (coherent : CoherentSlabs (originalInput model slabs inherited)) (bound : PolygonBound)
    (constructed : Constructed (originalInput model slabs inherited) bound)
    (index : Nat) (inside : index < slabs.val.length) :
    AffineGuard.radiusValue (slot bound.radii index) =
        ((amountRadius inherited +
          (decodedChain model valid slabs inherited shape coherent (index + 1) (by omega)).charge : ℝ≥0) : ℝ) ∧
      (denote (slot bound.cuts index) : ℝ) / 2 ^ 1074 =
        ((decodedChain model valid slabs inherited shape coherent (index + 1) (by omega)).elapsed : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [constructed_radius_value _ _ constructed index inside, NNReal.coe_add,
      decodedChain_charge, Nat.cast_add, add_div]
    rfl
  · obtain ⟨history, frames, same, chain, stored, counted⟩ := constructed
    rw [same]
    change (denote (slot history.cuts index) : ℝ) / 2 ^ 1074 = _
    rw [stored.cuts index inside, decodedChain_elapsed]

end Navier.SourceProofs.Arithmetic.PolygonMeaning

/-! Exact axiom reports for every exported declaration. -/

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.inputRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.inputRing

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.storedState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.storedState

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.node

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.exactDuration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.exactDuration

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.amountRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.amountRadius

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.rationalWord_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.rationalWord_real

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.storedState_decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.storedState_decoded

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.storedState_cellAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.storedState_cellAt

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.endpointParameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.endpointParameter

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.rationalResidual_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.rationalResidual_denotes

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.partialNorm_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.partialNorm_denotes

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.chargeNumerator_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.chargeNumerator_denotes

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.successful_slab_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.successful_slab_denotes

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.node_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.node_zero

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.node_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.node_succ

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.node_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.node_shape

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.slabNumerator_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.slabNumerator_denotes

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.slab_duration_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.slab_duration_positive

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.chainFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.chainFrom

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.decodedChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.decodedChain

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.chainFrom_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.chainFrom_length

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.chainFrom_elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.chainFrom_elapsed

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.chainFrom_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.chainFrom_charge

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.decodedChain_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.decodedChain_length

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.decodedChain_elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.decodedChain_elapsed

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.decodedChain_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.decodedChain_charge

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.prefixRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.prefixRadius

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.prefixRadius_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.prefixRadius_zero

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.prefixRadius_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.prefixRadius_succ

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.chainFrom_cellGuarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.chainFrom_cellGuarded

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.decodedChain_cellGuarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.decodedChain_cellGuarded

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.constructed_radius_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.constructed_radius_value

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.constructed_slot_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.constructed_slot_charge

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonMeaning.constructed_slot_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonMeaning.constructed_slot_prefix
