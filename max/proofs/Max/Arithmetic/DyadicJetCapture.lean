import Max.Generated.DyadicJetSource
import Max.Arithmetic.DyadicJetLastBranch

/-! Charon/Aeneas refinement of the first stable depth at slope nine. -/

namespace Max.Arithmetic.DyadicJetCapture

open Aeneas Aeneas.Std Result WP MaxDyadicJetSource.dyadic
open DyadicJetEndpoint DyadicPencil.Evaluation DyadicBlock DyadicExchange

set_option autoImplicit false

/-- The accumulator plus the unprocessed word never increases. -/
private theorem scan (r a : U64) (fit : a.val + r.val ≤ U64.max) :
    ∃ w, dyadic_jet_onset_loop r a = ok w ∧ w.val = a.val + (Nat.digits 2 r.val).sum := by
  by_cases hr : r.val = 0
  · refine ⟨a, ?_, by simp [hr]⟩
    rw [dyadic_jet_onset_loop, loop.eq_1]
    simp [dyadic_jet_onset_loop.body, bne_iff_ne, UScalar.eq_equiv, hr]
  obtain ⟨bit, rem, bv⟩ := spec_imp_exists (U64.rem_spec r (y := 2#u64) (by decide))
  obtain ⟨q, div, qv⟩ := spec_imp_exists (U64.div_spec r (y := 2#u64) (by decide))
  change bit.val = r.val % 2 at bv
  change q.val = r.val / 2 at qv
  obtain ⟨b, add, av⟩ := spec_imp_exists (U64.add_spec (x := a) (y := bit) (by omega))
  obtain ⟨w, run, val⟩ := scan q b (by omega)
  refine ⟨w, ?_, ?_⟩
  · rw [dyadic_jet_onset_loop, loop.eq_1]
    have more : (r != 0#u64) = true := by simp [bne_iff_ne, hr]
    simp only [dyadic_jet_onset_loop.body, more, if_true, rem, add, div, bind_tc_ok]
    exact run
  · rw [val, av, bv, qv, Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero hr),
      List.sum_cons, Nat.add_assoc]
termination_by r.val
decreasing_by omega

/-- For every positive input the loop terminates, all widened operations
fit, and the result is exactly the natural-number breakpoint. -/
theorem onset_spec (order : U64) (hn : 1 ≤ order.val) :
    ∃ w, dyadic_jet_onset order = ok (some w) ∧ w.val = onset order.val := by
  have nz : order ≠ 0#u64 := by simp [UScalar.eq_equiv]; omega
  by_cases one : order = 1#u64
  · subst order
    exact ⟨3#u128, by simp [dyadic_jet_onset], by decide⟩
  have large : 2 ≤ order.val := by simp [UScalar.eq_equiv] at one; omega
  obtain ⟨r, pred, rv, -⟩ := spec_imp_exists (U64.sub_spec (x := order) (y := 1#u64)
    (by scalar_tac))
  change r.val = order.val - 1 at rv
  obtain ⟨bits, loopRun, count⟩ := scan r 0#u64 (by scalar_tac)
  simp only [rv, show (0#u64).val = 0 by rfl, zero_add] at count
  let n := core.convert.num.FromU128U64.from order
  let p := core.convert.num.FromU128U64.from bits
  have nv : n.val = order.val := core.convert.num.FromU128U64.from_val_eq _
  have pv : p.val = (Nat.digits 2 (order.val - 1)).sum :=
    (core.convert.num.FromU128U64.from_val_eq _).trans count
  have := Nat.digit_sum_le 2 (order.val - 1)
  obtain ⟨prod, mul, mv⟩ := spec_imp_exists (U128.mul_spec (x := 11#u128) (y := n)
    (by scalar_tac))
  change prod.val = 11 * n.val at mv
  obtain ⟨base, sub, bv, -⟩ := spec_imp_exists (U128.sub_spec (x := prod) (y := 5#u128)
    (by scalar_tac))
  change base.val = prod.val - 5 at bv
  obtain ⟨d, strip, dv, -⟩ := spec_imp_exists (U128.sub_spec (x := base) (y := p) (by omega))
  obtain ⟨parity, rem, ev⟩ := spec_imp_exists (U128.rem_spec n (y := 2#u128) (by decide))
  change parity.val = n.val % 2 at ev
  obtain ⟨delta, double, cv⟩ := spec_imp_exists (U128.mul_spec (x := 2#u128) (y := parity)
    (by scalar_tac))
  change delta.val = 2 * parity.val at cv
  obtain ⟨w, adjust, wv, -⟩ := spec_imp_exists (U128.sub_spec (x := d) (y := delta) (by omega))
  refine ⟨w, ?_, ?_⟩
  · simp only [dyadic_jet_onset, nz, one, if_false, pred, bind_tc_ok, loopRun, lift,
      mul, sub, strip, rem, double, adjust, n, p]
  · rw [onset, if_neg (by omega), wv, dv, bv, mv, cv, ev, nv, pv]

theorem zero_order : dyadic_jet_onset 0#u64 = ok none := by simp [dyadic_jet_onset]

/-- Every call returns normally. At positive orders the returned word
decides the full grid test for every admissible depth, including equality. -/
theorem onset_threshold (order : U64) (hn : 1 ≤ order.val) :
    ∃ w, dyadic_jet_onset order = ok (some w) ∧
      ∀ (V : ℕ) (U : ℤ), 3 ≤ V → depth (U - 1) = V →
        (Bound order.val (unit 9 U) (plateau order.val) ↔ w.val ≤ V) := by
  obtain ⟨w, run, val⟩ := onset_spec order hn
  refine ⟨w, run, fun _ _ hv hu => ?_⟩
  rw [val, bound_iff hn hv hu]

/-- The captured threshold decides vanishing of the signed loss.
In the transfer region it also decides vanishing of the last-branch
rank sum. Neither equivalence identifies the size of a positive loss. -/
theorem spectrum_threshold (order : U64) (hn : 2 ≤ order.val) :
    ∃ w, dyadic_jet_onset order = ok (some w) ∧ ∀ V : ℕ,
      (DyadicJetSpectrum.loss order.val V = 0 ↔ w.val ≤ V) ∧
      (9 * order.val - 3 ≤ V →
        (DyadicJetLastBranch.rankLoss order.val V = 0 ↔ w.val ≤ V)) := by
  obtain ⟨w, run, val⟩ := onset_spec order (by omega)
  refine ⟨w, run, fun V => ?_⟩
  rw [val]
  refine ⟨DyadicJetLastBranch.loss_zero hn V, fun hv => ?_⟩
  rw [DyadicJetLastBranch.agree hn (by omega), DyadicJetLastBranch.loss_zero hn]

end Max.Arithmetic.DyadicJetCapture
