import Navier.CyclicTail.Capture.Funs
import Mathlib.Algebra.Order.Floor.Div

/-! The captured step returns the least integral energy cap on the input grid. -/

namespace Navier.CyclicTail

open Aeneas Aeneas.Std WP Result NavierCyclicTailCapture hom_poly.cyclic

set_option autoImplicit false

/-- Radius zero uses nesting alone. The reverse crossing draws from one face farther out. -/
def face : SlabEquation → ℕ → ℕ
  | _, 0 => 0
  | .Primal, n + 1 => n + 1
  | .Adjoint, n + 1 => n + 2

theorem slab_energy_exact (e : SlabEquation) (r : U16) (a : U64) :
    ∃ b, slab_energy_step e r a = ok b ∧ ∀ c : ℕ,
      b.val ≤ c ↔ 6250000 * a.val ≤ (6250000 + (817 * face e r.val) ^ 2) * c := by
  unfold slab_energy_step
  split
  next h =>
    subst r
    refine ⟨a, rfl, fun c => ?_⟩
    change a.val ≤ c ↔ 6250000 * a.val ≤ 6250000 * c
    omega
  next h =>
    have hr := U16.lt_succ_max r
    have ha := U64.lt_succ_max a
    have nonzero : r.val ≠ 0 := fun hz => h (UScalar.eq_of_val_eq hz)
    have wr : (UScalar.cast .U128 r).val = r.val := by
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
      change r.val < 2 ^ 128
      omega
    have wa : (UScalar.cast .U128 a).val = a.val := by
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
      change a.val < 2 ^ 128
      omega
    have hf : ∃ f : U128, (match e with
        | .Primal => ok (UScalar.cast .U128 r)
        | .Adjoint => do
          let i ← lift (UScalar.cast .U128 r)
          i + 1#u128) = ok f ∧ f.val = face e r.val ∧ f.val ≤ 65536 := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
      cases e
      · exact ⟨_, rfl, by rw [wr, hn]; rfl, by omega⟩
      · obtain ⟨f, add, hv⟩ := spec_imp_exists (U128.add_spec (x := UScalar.cast .U128 r)
          (y := 1#u128) (by rw [U128.max_eq]; scalar_tac))
        rw [wr, show (1#u128).val = 1 from rfl] at hv
        exact ⟨f, by simpa only [lift, bind_tc_ok] using add, by rw [hv, hn]; rfl, by omega⟩
    obtain ⟨f, run, fv, fb⟩ := hf
    obtain ⟨w, width, wv⟩ := spec_imp_exists (U128.mul_spec (x := 817#u128) (y := f)
      (by rw [U128.max_eq]; scalar_tac))
    rw [show (817#u128).val = 817 from rfl] at wv
    have wb : w.val ≤ 817 * 65536 := by omega
    have ub := Nat.mul_le_mul wb wb
    obtain ⟨s, square, sv⟩ := spec_imp_exists (U128.mul_spec (x := w) (y := w)
      (ub.trans (by rw [U128.max_eq]; decide)))
    obtain ⟨d, denom, dv⟩ := spec_imp_exists (U128.add_spec (x := 6250000#u128) (y := s)
      (by rw [U128.max_eq]; scalar_tac))
    rw [show (6250000#u128).val = 6250000 from rfl] at dv
    obtain ⟨t, product, tv⟩ := spec_imp_exists (U128.mul_spec (x := 6250000#u128)
      (y := UScalar.cast .U128 a) (by rw [U128.max_eq]; scalar_tac))
    rw [show (6250000#u128).val = 6250000 from rfl, wa] at tv
    obtain ⟨p, pred, pv, _⟩ := spec_imp_exists (U128.sub_spec (x := d) (y := 1#u128)
      (by scalar_tac))
    rw [show (1#u128).val = 1 from rfl] at pv
    obtain ⟨u, num, uv⟩ := spec_imp_exists (U128.add_spec (x := t) (y := p)
      (by rw [U128.max_eq]; omega))
    obtain ⟨q, div, qv⟩ := spec_imp_exists (U128.div_spec u (y := d) (by omega))
    have exactCap (c : ℕ) : q.val ≤ c ↔ 6250000 * a.val ≤ d.val * c := by
      rw [qv, uv, tv, pv, ← Nat.add_sub_assoc (by omega), ← Nat.ceilDiv_eq_add_pred_div,
        ceilDiv_le_iff_le_mul (by omega)]
    have fits : q.val ≤ a.val :=
      (exactCap _).mpr (Nat.mul_le_mul_right _ (by omega))
    refine ⟨UScalar.cast .U64 q, ?_, fun c => ?_⟩
    · cases e <;> simp only [lift, bind_tc_ok, Result.ok.injEq] at run
      · subst f
        simp only [lift, bind_tc_ok, width, square, denom, product, pred, num, div]
      · simp only [lift, bind_tc_ok, run, width, square, denom, product, pred, num, div]
    · rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by change q.val < 2 ^ 64; omega), exactCap,
        dv, sv, wv, fv, sq]

end Navier.CyclicTail
