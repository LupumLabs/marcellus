import Mhd.Generated.HallResonance
import Mhd.Hall.Layer.ResonantWord

/-! Exact midpoint orientation for arbitrary machine indices, including ties. -/

namespace Mhd.LayerCertificate.Resonance

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.HallResonance Mhd.HallLayer.ResonantWord

def polarity : Orientation → ℝ
  | .Forward => 1
  | .Reflected => -1

theorem opposite_spec (o : Orientation) :
    ∃ r, opposite o = ok r ∧ polarity r = -polarity o ∧ opposite r = ok o := by
  cases o
  · exact ⟨.Reflected, rfl, rfl, rfl⟩
  · exact ⟨.Forward, rfl, by simp [polarity], rfl⟩

theorem orientation_spec (n m i : U32) :
    if m.val = 0 then orientation n m i = ok (.Err .ZeroMode)
    else if n.val ≤ 4 * m.val then orientation n m i = ok (.Err .Undersampled)
    else ∃ o, orientation n m i = ok (.Ok o) ∧ polarity o = sign n.val m.val i.val := by
  have hn : n.val < 2 ^ 32 := n.hmax
  have hm : m.val < 2 ^ 32 := m.hmax
  have hi : i.val < 2 ^ 32 := i.hmax
  have one : (1#u64).val = 1 := rfl
  have two : (2#u64).val = 2 := rfl
  have four : (4#u64).val = 4 := rfl
  obtain ⟨d, ed, vd⟩ := spec_imp_exists (U64.mul_spec
    (x := 4#u64) (y := UScalar.cast .U64 m)
    (by rw [four, U32.cast_U64_val_eq, U64.max_eq]; omega))
  rw [four, U32.cast_U64_val_eq] at vd
  simp only [orientation, UScalar.eq_equiv, show (0#u32).val = 0 by rfl, lift,
    bind_tc_ok, ed, ge_iff_le, UScalar.le_equiv, vd, U32.cast_U64_val_eq]
  split_ifs with hz hs <;> try rfl
  obtain ⟨t, et, vt⟩ := spec_imp_exists (U64.mul_spec
    (x := 2#u64) (y := UScalar.cast .U64 i)
    (by rw [two, U32.cast_U64_val_eq, U64.max_eq]; omega))
  rw [two, U32.cast_U64_val_eq] at vt
  obtain ⟨j, ej, vj⟩ := spec_imp_exists (U64.add_spec (x := t) (y := 1#u64)
    (by rw [one, U64.max_eq]; omega))
  rw [one, vt] at vj
  have bound := Nat.mul_lt_mul_of_lt_of_lt (show m.val < 2 ^ 30 by omega)
    (show j.val < 2 ^ 33 by omega)
  obtain ⟨p, ep, vp⟩ := spec_imp_exists (U64.mul_spec (x := UScalar.cast .U64 m) (y := j)
    (by rw [U32.cast_U64_val_eq, U64.max_eq]; omega))
  rw [U32.cast_U64_val_eq, vj] at vp
  obtain ⟨r, er, vr⟩ := spec_imp_exists
    (U64.rem_spec p (y := UScalar.cast .U64 n) (by rw [U32.cast_U64_val_eq]; omega))
  rw [U32.cast_U64_val_eq, vp] at vr
  have hr : r.val < n.val := by rw [vr]; exact Nat.mod_lt _ (by omega)
  obtain ⟨k, ek, vk⟩ := spec_imp_exists (U64.mul_spec (x := 2#u64) (y := r)
    (by rw [two, U64.max_eq]; omega))
  simp only [et, ej, ep, er, ek, bind_tc_ok,
    vk, two, vr, sign, plus, decide_eq_true_eq]
  split
  · exact ⟨.Forward, rfl, rfl⟩
  · exact ⟨.Reflected, rfl, rfl⟩

theorem reflected_pair {n m : U32} (hm : 0 < m.val) (h : 4 * m.val < n.val) (i : U32) :
    ∃ o r, orientation n m i = ok (.Ok o) ∧ opposite o = ok r ∧
      polarity o = sign n.val m.val i.val ∧ polarity r = -sign n.val m.val i.val := by
  have run := orientation_spec n m i
  rw [if_neg hm.ne', if_neg (not_le.mpr h)] at run
  obtain ⟨o, ho, eo⟩ := run
  obtain ⟨r, hr, er, _⟩ := opposite_spec o
  exact ⟨o, r, ho, hr, eo, by rw [er, eo]⟩

end Mhd.LayerCertificate.Resonance
