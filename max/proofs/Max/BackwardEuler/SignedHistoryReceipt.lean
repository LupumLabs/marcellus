import Max.Remeshing.RemeshingObservationMemory
import Mathlib.LinearAlgebra.Basis.Basic

/-! Exact streaming receipt updates on jointly reachable event differences. -/

namespace Max.SignedHistoryReceipt

set_option autoImplicit false

variable {F J X U Y S T : Type*} [Field F]
  [AddCommGroup J] [Module F J] [AddCommGroup X] [Module F X]
  [AddCommGroup U] [Module F U] [AddCommGroup Y] [Module F Y]
  [AddCommGroup S] [Module F S] [AddCommGroup T] [Module F T]

/-- The three maps share the same reachable event coordinates. A product of
independent old states and inputs is one possible instance. -/
structure JointEvent (F J X U Y : Type*) [Field F]
    [AddCommGroup J] [Module F J] [AddCommGroup X] [Module F X]
    [AddCommGroup U] [Module F U] [AddCommGroup Y] [Module F Y] where
  before : J →ₗ[F] X
  input : J →ₗ[F] U
  after : J →ₗ[F] Y

namespace JointEvent

/-- Values still available to the updater at this event. The old receipt
includes every retained public and signed linear coordinate. -/
def available (event : JointEvent F J X U Y) (receipt : X →ₗ[F] S) : J →ₗ[F] (S × U) :=
  (receipt.comp event.before).prod event.input

private theorem kernel_inclusion (event : JointEvent F J X U Y)
    (old : X →ₗ[F] S) (next : Y →ₗ[F] T)
    (kills : ∀ z, old (event.before z) = 0 → event.input z = 0 → next (event.after z) = 0) :
    (event.available old).ker ≤ (next.comp event.after).ker := by
  intro z hz
  have same := LinearMap.mem_ker.mp hz
  change (old (event.before z), event.input z) = (0, 0) at same
  exact LinearMap.mem_ker.mpr (kills z (congrArg Prod.fst same) (congrArg Prod.snd same))

/-- The required next receipt factors through old retained values and this
event's input exactly when their zero fiber kills the next receipt. -/
theorem update_iff (event : JointEvent F J X U Y) (old : X →ₗ[F] S) (next : Y →ₗ[F] T) :
    (∃ update : S × U → T, ∀ z, update (old (event.before z), event.input z) =
      next (event.after z)) ↔
    (∀ z, old (event.before z) = 0 → event.input z = 0 → next (event.after z) = 0) := by
  constructor
  · rintro ⟨update, exactUpdate⟩ z discarded noInput
    have zero : update (0, 0) = 0 := by simpa only [map_zero] using exactUpdate 0
    have result := exactUpdate z
    rw [discarded, noInput] at result
    exact result.symm.trans zero
  · intro kills
    obtain ⟨update, agreement⟩ :=
      ExclusionCompleteness.exists_factor_of_ker_le _ _ (event.kernel_inclusion old next kills)
    exact ⟨update, fun z => LinearMap.congr_fun agreement z⟩

/-- On reachable available values, the linear update is unique. -/
theorem unique_reachable_update (event : JointEvent F J X U Y)
    (old : X →ₗ[F] S) (next : Y →ₗ[F] T)
    (kills : ∀ z, old (event.before z) = 0 → event.input z = 0 → next (event.after z) = 0) :
    ∃! update : (event.available old).range →ₗ[F] (next.comp event.after).range,
      update.comp (event.available old).rangeRestrict = (next.comp event.after).rangeRestrict := by
  exact (RemeshingObservationMemory.existsUnique_range_factor_iff _ _).2
    (event.kernel_inclusion old next kills)

/-- Checking the registered joint basis suffices for a candidate matrix update. -/
theorem update_on_basis {I : Type*} (event : JointEvent F J X U Y)
    (basis : Module.Basis I F J) (old : X →ₗ[F] S) (next : Y →ₗ[F] T)
    (update : S × U →ₗ[F] T)
    (checked : ∀ i, update (old (event.before (basis i)), event.input (basis i)) =
      next (event.after (basis i))) :
    update.comp (event.available old) = next.comp event.after := by
  apply basis.ext
  exact checked

/-- Two equal available records force the same next record after admission. -/
theorem equal_available_preserves {event : JointEvent F J X U Y}
    {old : X →ₗ[F] S} {next : Y →ₗ[F] T}
    (update : S × U →ₗ[F] T) (agreement : update.comp (event.available old) = next.comp event.after)
    {z z' : J} (sameOld : old (event.before z) = old (event.before z'))
    (sameInput : event.input z = event.input z') :
    next (event.after z) = next (event.after z') := by
  have first := LinearMap.congr_fun agreement z
  have second := LinearMap.congr_fun agreement z'
  change update (old (event.before z), event.input z) = next (event.after z) at first
  change update (old (event.before z'), event.input z') = next (event.after z') at second
  rw [← first, ← second, sameOld, sameInput]

/-- Known affine offsets are removed from the available values and restored
at the next receipt. The factor equation belongs to the difference space. -/
theorem update_with_offsets {event : JointEvent F J X U Y}
    {old : X →ₗ[F] S} {next : Y →ₗ[F] T} (update : S × U →ₗ[F] T)
    (agreement : update.comp (event.available old) = next.comp event.after)
    (availableOffset : S × U) (nextOffset : T) (z : J) :
    update ((event.available old z + availableOffset) - availableOffset) + nextOffset =
      next (event.after z) + nextOffset := by
  rw [add_sub_cancel_right]
  exact congrArg (· + nextOffset) (LinearMap.congr_fun agreement z)

end JointEvent

section Controls

/-- Here the current input repeats the old state on the reachable graph. -/
def copiedInput : JointEvent ℚ ℚ ℚ ℚ ℚ :=
  ⟨LinearMap.id, LinearMap.id, LinearMap.id⟩

/-- This enlargement admits independent old histories and current inputs. -/
def independentInput : JointEvent ℚ (ℚ × ℚ) ℚ ℚ ℚ :=
  ⟨LinearMap.fst _ _ _, LinearMap.snd _ _ _, LinearMap.fst _ _ _⟩

theorem correlated_update : ∃ update : ℚ × ℚ → ℚ, ∀ q,
    update ((0 : ℚ →ₗ[ℚ] ℚ) (copiedInput.before q), copiedInput.input q) =
      copiedInput.after q :=
  ⟨Prod.snd, fun _ => rfl⟩

theorem independent_refusal : ¬ ∃ update : ℚ × ℚ → ℚ, ∀ q,
    update ((0 : ℚ →ₗ[ℚ] ℚ) (independentInput.before q), independentInput.input q) =
      independentInput.after q := by
  intro claim
  have kernel := (independentInput.update_iff (0 : ℚ →ₗ[ℚ] ℚ) LinearMap.id).1 claim
  exact one_ne_zero (kernel (1, 0) rfl rfl)

/-- A public coordinate already in the receipt can supply that same update. -/
theorem public_value_is_enough : ∃ update : ℚ × ℚ → ℚ, ∀ q,
    update (independentInput.before q, independentInput.input q) =
      independentInput.after q :=
  ⟨Prod.fst, fun _ => rfl⟩

/-- A redundant next coordinate can fail maintenance even if a later zero
read is answerable by a smaller receipt. -/
theorem independent_zero_read : ∃ update : ℚ × ℚ → ℚ, ∀ q,
    update ((0 : ℚ →ₗ[ℚ] ℚ) (independentInput.before q), independentInput.input q) =
      (0 : ℚ →ₗ[ℚ] ℚ) (independentInput.after q) :=
  ⟨fun _ => 0, fun _ => rfl⟩

end Controls

/--
info: 'Max.SignedHistoryReceipt.JointEvent.update_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JointEvent.update_iff

end Max.SignedHistoryReceipt
