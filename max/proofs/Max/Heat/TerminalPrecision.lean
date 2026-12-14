import Max.Generated.MaxArithClosureSource

/-!
# Total correctness of the terminal binary precision query

The extracted loop halves the denominator while it is even and greater
than one. The product of the residual word and the power of two already
removed is invariant. Its strict 64-bit bound also protects the counter.
-/

namespace Max.TerminalDenominator

open Aeneas Aeneas.Std Result WP ControlFlow MaxArithClosureSource

set_option autoImplicit false

private theorem precision_loop (d : U64) (bits : U32)
    (bound : d.val * 2 ^ bits.val < 2 ^ 64) :
    ∃ a k, terminal.binary_exponent_loop d bits = ok (a, k) ∧
      a.val * 2 ^ k.val = d.val * 2 ^ bits.val ∧ (a.val ≤ 1 ∨ a.val % 2 ≠ 0) := by
  by_cases hd : d > 1#u64
  · have hd' : 1 < d.val := (UScalar.lt_equiv _ _).mp hd
    have hm : core.num.U64.is_multiple_of d 2#u64 = ok (d.val % 2 == 0) := rfl
    by_cases he : d.val % 2 = 0
    · obtain ⟨q, hq, hqv⟩ := spec_imp_exists (U64.div_spec d (y := 2#u64) (by decide))
      change q.val = d.val / 2 at hqv
      have hlt : q.val < d.val := by omega
      have hbits : bits.val < 64 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        ((Nat.le_mul_of_pos_left _ (by omega : 0 < d.val)).trans_lt bound)
      obtain ⟨next, hn, hnv⟩ := spec_imp_exists (U32.add_spec (x := bits) (y := 1#u32)
        (by rw [U32.max_eq]; change bits.val + 1 ≤ _; omega))
      change next.val = bits.val + 1 at hnv
      have step : q.val * 2 ^ next.val = d.val * 2 ^ bits.val := by
        rw [hnv, Nat.pow_succ, Nat.mul_comm (2 ^ bits.val), ← Nat.mul_assoc,
          show q.val * 2 = d.val by omega]
      obtain ⟨a, k, run, inv, stop⟩ := precision_loop q next (step ▸ bound)
      refine ⟨a, k, ?_, inv.trans step, stop⟩
      change loop _ (d, bits) = _
      rw [loop.eq_1]
      simp only [terminal.binary_exponent_loop.body, hd, if_true, hm, bind_tc_ok, beq_iff_eq,
        he, hq, hn]
      exact run
    · refine ⟨d, bits, ?_, rfl, Or.inr he⟩
      change loop _ (d, bits) = _
      rw [loop.eq_1]
      simp [terminal.binary_exponent_loop.body, hd, hm, he]
  · refine ⟨d, bits, ?_, rfl, Or.inl (le_of_not_gt (mt (UScalar.lt_equiv 1#u64 d).mpr hd))⟩
    change loop _ (d, bits) = _
    rw [loop.eq_1]
    simp [terminal.binary_exponent_loop.body, hd]
termination_by d.val

private theorem stop_power {a n e : ℕ} (stop : a ≤ 1 ∨ a % 2 ≠ 0)
    (h : a * 2 ^ n = 2 ^ e) : a = 1 ∧ n = e := by
  have ha : 0 < a := Nat.pos_of_mul_pos_right (h.symm ▸ Nat.pow_pos (by decide : 0 < 2))
  have hle : n ≤ e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_left _ ha).trans_eq h)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.pow_add, Nat.mul_comm a] at h
  have hj := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 2)) h
  cases j with
  | zero => exact ⟨hj, rfl⟩
  | succ j =>
    rw [Nat.pow_succ] at hj
    omega

/-- Exact result on the entire input word range, including zero. -/
theorem binary_exponent_spec (d : U64) :
    ∃ p, terminal.binary_exponent d = ok p ∧
      ∀ e : ℕ, (∃ k : U32, p = some k ∧ k.val = e) ↔ d.val = 2 ^ e := by
  obtain ⟨a, k, run, inv, stop⟩ := precision_loop d 0#u32 (by simpa using d.hmax)
  simp only [show (0#u32).val = 0 from rfl, pow_zero, mul_one] at inv
  by_cases ha : a = 1#u64
  · refine ⟨some k, ?_, ?_⟩
    · simp [terminal.binary_exponent, run, ha]
    · intro e
      rw [← inv, ha]
      simp [Nat.pow_right_injective (by decide : 2 ≤ 2) |>.eq_iff]
  · refine ⟨none, ?_, ?_⟩
    · simp [terminal.binary_exponent, run, ha]
    · intro e
      simp
      exact fun h => ha (UScalar.eq_of_val_eq (stop_power stop (inv.trans h)).1)

/-- The returned minimum precision fits a budget exactly when the
denominator is a power of two with exponent at most that budget. -/
theorem dyadic_precision_spec {N : Usize} (v : terminal.VerifiedTerminalDenominator N) :
    ∃ p, terminal.VerifiedTerminalDenominator.dyadic_precision v = ok p ∧
      ∀ e : ℕ, (∃ k : U32, p = some k ∧ k.val ≤ e) ↔ ∃ k ≤ e, v.denominator.val = 2 ^ k := by
  obtain ⟨p, run, exact_exp⟩ := binary_exponent_spec v.denominator
  refine ⟨p, run, fun e => ⟨?_, ?_⟩⟩
  · rintro ⟨k, hk, hle⟩
    exact ⟨k.val, hle, (exact_exp _).mp ⟨k, hk, rfl⟩⟩
  · rintro ⟨j, hle, hj⟩
    obtain ⟨k, hk, rfl⟩ := (exact_exp j).mpr hj
    exact ⟨k, hk, hle⟩

end Max.TerminalDenominator
