import Mhd.Generated.HallReversal

/-! The captured binary search rounds each column norm up to the nearest millionth. -/

namespace Mhd.HallReversal.Check

open Aeneas Aeneas.Std Result ControlFlow WP
open Mhd.Generated.HallReversal

private theorem search_midpoint (lo hi : U64) (hlt : lo.val < hi.val) :
    ∃ d q mid : U64, hi - lo = ok d ∧ d / 2#u64 = ok q ∧ lo + q = ok mid ∧
      lo.val ≤ mid.val ∧ mid.val < hi.val := by
  obtain ⟨d, ed, vd, _⟩ := spec_imp_exists (U64.sub_spec (x := hi) (y := lo) hlt.le)
  obtain ⟨q, eq, vq⟩ := spec_imp_exists (U64.div_spec d (y := 2#u64) (by decide))
  change q.val = d.val / 2 at vq
  have hmax := U64.le_max hi
  obtain ⟨mid, em, vm⟩ := spec_imp_exists
    (U64.add_spec (x := lo) (y := q) (by rw [U64.max_eq]; omega))
  exact ⟨d, q, mid, ed, eq, em, by omega, by omega⟩

private theorem scaled_square (mid : U64) (s : U32) (hm : mid.val ≤ 65536000000) :
    ∃ a b : U128, UScalar.cast .U128 mid * UScalar.cast .U128 mid = ok a ∧
      a * UScalar.cast .U128 s = ok b ∧ b.val = mid.val ^ 2 * s.val := by
  obtain ⟨a, ea, va⟩ := spec_imp_exists (U128.mul_spec (x := UScalar.cast .U128 mid)
    (y := UScalar.cast .U128 mid) (by
      rw [U64.cast_U128_val_eq, U128.max_eq]
      exact (Nat.mul_le_mul hm hm).trans (by decide)))
  rw [U64.cast_U128_val_eq, ← pow_two] at va
  obtain ⟨b, eb, vb⟩ := spec_imp_exists (U128.mul_spec (x := a) (y := UScalar.cast .U128 s)
    (by
      rw [va, U32.cast_U128_val_eq, U128.max_eq]
      exact (Nat.mul_le_mul (Nat.pow_le_pow_left hm 2) (U32.le_max s)).trans (by decide)))
  exact ⟨a, b, ea, eb, by rw [vb, va, U32.cast_U128_val_eq]⟩

/-- The upper endpoint covers the target and stays small enough for the
scaled square to fit. Every covering natural number bounds the lower endpoint. -/
private theorem column_radius_loop_spec (s : U32) (target : U128)
    (hfit : target.val ≤ 65536000000 ^ 2 * s.val) :
    column_radius_loop s target 0#u64 65536000000#u64 ⦃ fun r =>
      target.val ≤ r.val ^ 2 * s.val ∧
      ∀ t : ℕ, target.val ≤ t ^ 2 * s.val → r.val ≤ t ⦄ := by
  let inv : U64 × U64 → Prop := fun (lo, hi) =>
    hi.val ≤ 65536000000 ∧ target.val ≤ hi.val ^ 2 * s.val ∧
      ∀ t : ℕ, target.val ≤ t ^ 2 * s.val → lo.val ≤ t
  unfold column_radius_loop
  apply loop.spec_decr_nat (fun st => st.2.val - st.1.val) inv
  · rintro ⟨lo, hi⟩ ⟨hcap, hhi, hlo⟩
    unfold column_radius_loop.body
    by_cases hlt : lo < hi
    · obtain ⟨d, q, mid, ed, eq, em, hl, hu⟩ := search_midpoint lo hi hlt
      obtain ⟨a, b, ea, eb, vb⟩ := scaled_square mid s (hu.le.trans hcap)
      simp only [if_pos hlt, ed, eq, em, lift, ea, eb, bind_tc_ok]
      by_cases hb : b < target
      · have hsq : mid.val ^ 2 * s.val < target.val := by rw [← vb]; exact hb
        obtain ⟨next, en, vn⟩ := spec_imp_exists (U64.add_spec (x := mid) (y := 1#u64)
          (by change mid.val + 1 ≤ U64.max; rw [U64.max_eq]; omega))
        change next.val = mid.val + 1 at vn
        simp only [if_pos hb, en, bind_tc_ok, spec_ok]
        refine ⟨⟨hcap, hhi, fun t ht ↦ ?_⟩, by omega⟩
        rw [vn]
        exact Nat.lt_of_not_ge fun hle ↦ hsq.not_ge
          (ht.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle 2)))
      · have hsq : target.val ≤ mid.val ^ 2 * s.val := by rw [← vb]; exact le_of_not_gt hb
        simp only [if_neg hb, spec_ok]
        exact ⟨⟨hu.le.trans hcap, hsq, hlo⟩, by omega⟩
    · have hle : hi.val ≤ lo.val := le_of_not_gt hlt
      simp only [if_neg hlt, spec_ok]
      exact ⟨hhi.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle 2)), hlo⟩
  · exact ⟨le_rfl, hfit, fun t _ ↦ Nat.zero_le t⟩

/-- For positive scale the search succeeds with the least covering radius,
including when the supplied square is zero. -/
theorem column_radius_spec (p s : U32) (hs : 0 < s.val) :
    ∃ r, column_radius p s = ok r ∧ r.val ≤ 65536000000 ∧
      p.val * 1000000000000 ≤ r.val ^ 2 * s.val ∧
      ∀ t : ℕ, p.val * 1000000000000 ≤ t ^ 2 * s.val → r.val ≤ t := by
  obtain ⟨target, et, vt⟩ := spec_imp_exists (U128.mul_spec (x := UScalar.cast .U128 p)
    (y := 1000000000000#u128) (by
      rw [U32.cast_U128_val_eq, U128.max_eq]
      exact (Nat.mul_le_mul_right _ (U32.le_max p)).trans (by decide)))
  rw [U32.cast_U128_val_eq] at vt
  change target.val = p.val * 1000000000000 at vt
  have hfit : target.val ≤ 65536000000 ^ 2 * s.val := by
    rw [vt]
    have hp := U32.le_max p
    omega
  obtain ⟨r, er, hr, least⟩ := spec_imp_exists (column_radius_loop_spec s target hfit)
  refine ⟨r, ?_, least _ hfit, ?_⟩
  · simp only [column_radius, lift, et, bind_tc_ok, er]
  · rw [← vt]
    exact ⟨hr, least⟩

end Mhd.HallReversal.Check
