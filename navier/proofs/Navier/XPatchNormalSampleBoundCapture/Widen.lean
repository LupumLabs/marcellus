import Navier.XPatchNormalSampleBoundCapture.Funs
import Navier.Arithmetic.Square
import Navier.Tolerance

open Aeneas Aeneas.Std Result WP
open NavierXPatchNormalSampleBoundCapture
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.Square Navier.SourceProofs.Accumulation

namespace Navier.XPatchNormalSampleBoundCapture.Widen

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

open cartesian.stokes3.stress.patch.normal_sample_bound

private def CopiedPrefix {N W : Usize} (source : reference.Register N)
    (target : Array U64 W) (count : Nat) (width : N.val ≤ W.val) : Prop :=
  ∀ i : Fin N.val, i.val < count →
    arrayLimb target ⟨i.val, lt_of_lt_of_le i.isLt width⟩ = arrayLimb source.limbs i

/-- Widening keeps the exact unsigned value and the ordered low words, with
all high words zero. The source loop copies one word per step. -/
private theorem widen_loop_spec {N W : Usize} (source : reference.Register N)
    (width : N.val ≤ W.val) (initial : Array U64 W) (start : Usize)
    (within : start.val ≤ N.val)
    (value_exact : value initial.val W.val = value source.limbs.val start.val)
    (high_zero : ZeroSuffix initial start.val) (prefix_exact : CopiedPrefix source initial start.val width) :
    widen_loop source initial start ⦃ output =>
      value output.val W.val = denote source ∧ ZeroSuffix output N.val ∧
        CopiedPrefix source output N.val width ⦄ := by
  unfold widen_loop
  apply loop.spec_decr_nat
    (measure := fun (_, i) => N.val - i.val)
    (inv := fun (words, i) => i.val ≤ N.val ∧ value words.val W.val = value source.limbs.val i.val ∧
      ZeroSuffix words i.val ∧ CopiedPrefix source words i.val width)
    (post := fun words => value words.val W.val = denote source ∧ ZeroSuffix words N.val ∧
      CopiedPrefix source words N.val width)
    (body := fun (words, i) => widen_loop.body source words i)
    (x := (initial, start))
  · rintro ⟨words, i⟩ ⟨bound, exactValue, high, lowExact⟩
    dsimp only
    by_cases active : i.val < N.val
    · have active' : i < N := by scalar_tac
      have copied : i.val < W.val := lt_of_lt_of_le active width
      have read := array_limb_read source.limbs i active
      obtain ⟨updated, updateCall, updateExact⟩ := spec_imp_exists
        (Array.update_spec words i (arrayLimb source.limbs ⟨i.val, active⟩) (by scalar_tac))
      subst updated
      obtain ⟨next, nextCall, nextValue⟩ := spec_imp_exists
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have nextCount : next.val = i.val + 1 := by scalar_tac
      simp only [widen_loop.body, if_pos active', reference.Register.impl.limbs, NavierPeriodicPatchTractionSource.reference.Register.impl.limbs, bind_tc_ok,
        read, updateCall, nextCall, spec_ok]
      refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
      · have updateValue := array_set_value words i (arrayLimb source.limbs ⟨i.val, active⟩) copied
        rw [high ⟨i.val, copied⟩ (Nat.le_refl _)] at updateValue
        simp only [show (0#u64 : U64).val = 0 from rfl, Nat.zero_mul, Nat.add_zero] at updateValue
        rw [nextCount, array_value_succ source.limbs ⟨i.val, active⟩, ← exactValue]
        exact updateValue
      · simpa only [nextCount] using zero_suffix_set_next words i (arrayLimb source.limbs ⟨i.val, active⟩) high
      · intro position before
        by_cases same : i.val = position.val
        · have sameFin : position = ⟨i.val, active⟩ := Fin.ext same.symm
          subst position
          simp only [arrayLimb, Limbs.arrayLimb, Array.set_val_eq, List.getElem_set_self]
        · rw [array_limb_set_ne words i (arrayLimb source.limbs ⟨i.val, active⟩) _ same]
          exact lowExact position (by omega)
    · have inactive : ¬i < N := by scalar_tac
      have last : i.val = N.val := by omega
      simp only [widen_loop.body, if_neg inactive, spec_ok]
      simpa only [denote, last] using And.intro exactValue (And.intro high lowExact)
  · exact ⟨within, value_exact, high_zero, prefix_exact⟩

theorem exact {N : Usize} (W : Usize) (source : reference.Register N) (width : N.val ≤ W.val) :
    ∃ output, widen W source = ok (.Ok output) ∧ denote output = denote source ∧
      ZeroSuffix output.limbs N.val ∧
      ∀ i : Fin N.val,
        arrayLimb output.limbs ⟨i.val, lt_of_lt_of_le i.isLt width⟩ = arrayLimb source.limbs i := by
  have noRefusal : ¬N > W := by scalar_tac
  have value_zero' : value (Array.repeat W 0#u64).val W.val =
      value source.limbs.val (0#usize).val := by
    simpa only [show (0#usize : Usize).val = 0 from rfl, value_zero] using
      Navier.SourceProofs.Tolerance.value_repeat_zero (N := W) W.val (Nat.le_refl _)
  obtain ⟨words, call, measured, zero, copied⟩ := spec_imp_exists
    (widen_loop_spec source width (Array.repeat W 0#u64) 0#usize (by scalar_tac)
      value_zero' zero_suffix_repeat (by intro i before; exact False.elim (by scalar_tac)))
  refine ⟨⟨words⟩, ?_, measured, zero, fun i => copied i i.isLt⟩
  simp only [widen, if_neg noRefusal, call, reference.Register.from_limbs, NavierPeriodicPatchTractionSource.reference.Register.from_limbs, bind_tc_ok]

theorem exact_99_104 (source : reference.Register 99#usize) :
    ∃ output, widen 104#usize source = ok (.Ok output) ∧ denote output = denote source ∧
      ZeroSuffix output.limbs (99#usize).val ∧
      ∀ i : Fin (99#usize).val,
        arrayLimb output.limbs ⟨i.val, lt_of_lt_of_le i.isLt (by decide)⟩ = arrayLimb source.limbs i :=
  exact 104#usize source (by decide)

end Navier.XPatchNormalSampleBoundCapture.Widen

/-- info: 'Navier.XPatchNormalSampleBoundCapture.Widen.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchNormalSampleBoundCapture.Widen.exact
