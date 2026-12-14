import Navier.Semantics.CyclicDecay
import Mathlib.Data.ZMod.ValMinAbs

/-! Centered signed representatives, with the positive Nyquist mode retained. -/

namespace Navier.Semantics.CyclicSpectrum

open Finset Filter
open scoped Fin.IntCast

noncomputable section

variable {cells : ℕ} [NeZero cells]

def centered (k : Fin cells) : ℤ := (ZMod.finEquiv cells k).valMinAbs

private theorem finEquiv_intCast (k : ℤ) :
    ZMod.finEquiv cells (k : Fin cells) = (k : ZMod cells) := by
  cases cells with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

theorem centered_cast (k : Fin cells) : (centered k : Fin cells) = k := by
  apply (ZMod.finEquiv cells).injective
  rw [finEquiv_intCast, centered, ZMod.coe_valMinAbs]

theorem centered_injective : Function.Injective (centered : Fin cells → ℤ) :=
  fun _ _ h => by simpa only [centered_cast] using congrArg (fun k : ℤ => (k : Fin cells)) h

theorem centered_distance (k : Fin cells) : (centered k).natAbs = distance k := by
  rw [centered, ZMod.valMinAbs_natAbs_eq_min]
  have value : (ZMod.finEquiv cells k).val = k.val := by
    cases cells with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  rw [value, distance]

theorem centered_intCast {k : ℤ} (lower : -(cells : ℤ) < 2 * k)
    (upper : 2 * k ≤ cells) : centered (k : Fin cells) = k := by
  rw [centered, finEquiv_intCast]
  exact (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, by simpa [mul_comm] using lower,
    by simpa [mul_comm] using upper⟩

def centeredModes (cells : ℕ) [NeZero cells] : Finset ℤ := univ.image (centered : Fin cells → ℤ)

theorem mem_centeredModes (k : Fin cells) : centered k ∈ centeredModes cells :=
  mem_image.mpr ⟨k, mem_univ _, rfl⟩

theorem centeredModes_eventually (modes : Finset ℤ) :
    ∀ᶠ n : ℕ in atTop, modes ⊆ centeredModes (n + 1) := by
  induction modes using Finset.induction_on with
  | empty => exact Eventually.of_forall (fun _ => empty_subset _)
  | @insert k modes _ ih =>
    filter_upwards [eventually_ge_atTop (2 * k.natAbs), ih] with n hn hs
    apply insert_subset_iff.mpr
    refine ⟨?_, hs⟩
    have absolute := Int.natCast_natAbs k
    have low := neg_abs_le k
    have high := le_abs_self k
    have cast : centered (k : Fin (n + 1)) = k := centered_intCast (by omega) (by omega)
    rw [← cast]
    exact mem_centeredModes _

theorem sum_centeredModes {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ k ∈ centeredModes cells, f k = ∑ k : Fin cells, f (centered k) := by
  exact sum_image (fun _ _ _ _ h => centered_injective h)

end
end Navier.Semantics.CyclicSpectrum


/-- info: 'Navier.Semantics.CyclicSpectrum.centered_cast' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.centered_cast

/-- info: 'Navier.Semantics.CyclicSpectrum.centered_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.centered_injective

/-- info: 'Navier.Semantics.CyclicSpectrum.centered_distance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.centered_distance

/-- info: 'Navier.Semantics.CyclicSpectrum.centered_intCast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.centered_intCast

/-- info: 'Navier.Semantics.CyclicSpectrum.mem_centeredModes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.mem_centeredModes

/-- info: 'Navier.Semantics.CyclicSpectrum.centeredModes_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.centeredModes_eventually

/-- info: 'Navier.Semantics.CyclicSpectrum.sum_centeredModes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSpectrum.sum_centeredModes
