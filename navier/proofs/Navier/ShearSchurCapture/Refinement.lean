import Navier.ShearSchurCapture.Funs
import Navier.Analysis.ShearSchurStep

/-! # Totality and exact rejection semantics of the signed Schur update -/

namespace Navier.ShearSchurCapture

open Aeneas Aeneas.Std Result WP NavierShearSchurCapture.hom_poly.schur
open Navier.Shear.Joint.Schur

set_option autoImplicit false

def decode : Option SchurUpdate → Option (ℤ × ℤ)
  | none => none
  | some u => some (u.entry.val, if u.inexact then 1 else 0)

private abbrev widen := core.convert.num.FromI128I64.from

private theorem word (x : I64) : Fits x.val := by
  constructor <;> scalar_tac

private theorem product (x y : I64) :
    ∃ z, widen x * widen y = ok z ∧ z.val = x.val * y.val := by
  have cap (a : I64) : a.val.natAbs ≤ 9223372036854775808 := by
    have := word a
    unfold Fits at this
    omega
  have h := Nat.mul_le_mul (cap x) (cap y)
  rw [← Int.natAbs_mul] at h
  have hx : (widen x).val = x.val := core.convert.num.FromI128I64.from_val_eq x
  have hy : (widen y).val = y.val := core.convert.num.FromI128I64.from_val_eq y
  obtain ⟨z, run, hz⟩ := spec_imp_exists (I128.mul_spec (x := widen x) (y := widen y)
    (by rw [I128.min_eq, hx, hy]; omega) (by rw [I128.max_eq, hx, hy]; omega))
  exact ⟨z, run, by rw [hz, hx, hy]⟩

private theorem subtract (old debit : I64) :
    match I64.checked_sub old debit with
    | none => ¬ Fits (old.val - debit.val)
    | some z => Fits (old.val - debit.val) ∧ z.val = old.val - debit.val := by
  have h := I64.checked_sub_bv_spec old debit
  simp only [I64.min_eq, I64.max_eq] at h
  unfold I64.checked_sub
  cases he : core.num.checked_sub_IScalar old debit <;> simp_all only [Fits] <;> tauto

/-- All failures are explicit. The emitted debit flag is exact even for
a negative product whose quotient truncates to zero. -/
theorem update (p x y old : I64) :
    ∃ out, checked_schur_update p x y old = ok out ∧
      decode out = integerStep p.val x.val y.val old.val := by
  simp only [checked_schur_update, integerStep, lift, bind_tc_ok]
  by_cases bad : p ≤ 0#i64
  · have hn : ¬ 0 < p.val := by scalar_tac
    exact ⟨none, by rw [if_pos bad], by simp [decode, hn]⟩
  have hp : 0 < p.val := by scalar_tac
  have hw : (widen p).val = p.val := core.convert.num.FromI128I64.from_val_eq p
  obtain ⟨z, mul, hz⟩ := product x y
  obtain ⟨q, div, hq⟩ := spec_imp_exists (I128.div_spec (x := z) (y := widen p)
    (by omega) (by omega))
  obtain ⟨r, rem, hr⟩ := spec_imp_exists (I128.rem_spec z (y := widen p) (by omega))
  rw [hz, hw] at hq hr
  have valid : Fits p.val ∧ Fits x.val ∧ Fits y.val ∧ Fits old.val ∧ 0 < p.val :=
    ⟨word p, word x, word y, word old, hp⟩
  rw [if_pos valid]
  simp only [if_neg bad, mul, div, bind_tc_ok, ← hq]
  by_cases fits : Fits q.val
  · have lo : ¬ q < widen core.num.I64.MIN := by
      change ¬ q.val < -9223372036854775808
      exact not_lt.mpr fits.1
    have hi : ¬ q > widen core.num.I64.MAX := by
      change ¬ 9223372036854775807 < q.val
      exact not_lt.mpr fits.2
    have cast : (IScalar.cast .I64 q).val = q.val :=
      IScalar.cast_inBounds_spec .I64 q (by
        unfold Fits at fits
        constructor <;> scalar_tac)
    have sub := subtract old (IScalar.cast .I64 q)
    simp only [if_neg lo, if_neg hi]
    cases he : I64.checked_sub old (IScalar.cast .I64 q) with
    | none =>
      rw [he] at sub
      simp only [cast] at sub
      exact ⟨none, rfl, by simp [decode, sub]⟩
    | some entry =>
      rw [he] at sub
      simp only [cast] at sub
      have zero : r = 0#i128 ↔ r.val = 0 :=
        ⟨fun h => by rw [h]; rfl, fun h => IScalar.eq_of_val_eq h⟩
      simp only [rem, bind_tc_ok, if_pos (And.intro fits sub.1), ← hr]
      refine ⟨_, rfl, ?_⟩
      simp [decode, sub.2, bne_iff_ne, zero]
  · refine ⟨none, ?_, by rw [if_neg (fun h => fits h.1)]; rfl⟩
    split
    · rfl
    · rename_i lo
      have h : q > widen core.num.I64.MAX := by
        change ¬ q.val < -9223372036854775808 at lo
        change 9223372036854775807 < q.val
        unfold Fits at fits
        omega
      rw [if_pos h]

private def encode (z : ℤ) (h : Fits z) : I64 :=
  IScalar.ofIntCore z (by unfold Fits at h; scalar_tac)

private theorem value (z : ℤ) (h : Fits z) : (encode z h).val = z := by
  simp [encode]

/-- Reject coordinates outside the Rust word domain before calling the capture. -/
def captured : Step := fun p x y old =>
  if h : Fits p ∧ Fits x ∧ Fits y ∧ Fits old then
    match checked_schur_update (encode p h.1) (encode x h.2.1)
        (encode y h.2.2.1) (encode old h.2.2.2) with
    | ok out => decode out
    | _ => none
  else none

theorem captured_eq : captured = integerStep := by
  funext p x y old
  unfold captured
  split
  · rename_i h
    obtain ⟨out, run, spec⟩ := update (encode p h.1) (encode x h.2.1)
      (encode y h.2.2.1) (encode old h.2.2.2)
    rw [run]
    simpa only [value] using spec
  · rename_i h
    unfold integerStep
    rw [if_neg (fun k => h ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1⟩)]

theorem captured_exact : Exact captured := by
  rw [captured_eq]
  exact integerStep_exact

end Navier.ShearSchurCapture

/-- info: 'Navier.ShearSchurCapture.captured_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ShearSchurCapture.captured_eq
