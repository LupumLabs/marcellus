import Navier.CyclicTail.Capture.Funs
import Navier.CyclicTail.StrongTest

/-! The captured strong probe checks the shifted principal minors on an integer grid. -/

namespace Navier.CyclicTail

open Aeneas Aeneas.Std WP Result NavierCyclicTailCapture
open hom_poly.cyclic hom_poly.kernel

set_option autoImplicit false

private theorem mul_small (x y : U128) (hx : x.val ≤ 2 ^ 63) (hy : y.val ≤ 2 ^ 63) :
    ∃ z, x * y = ok z ∧ z.val = x.val * y.val :=
  spec_imp_exists (U128.mul_spec (x := x) (y := y)
    ((Nat.mul_le_mul hx hy).trans (by rw [U128.max_eq]; decide)))

private theorem mul_input (x : U128) (a : U16) (hx : x.val ≤ 2 ^ 63) :
    ∃ z, x * UScalar.cast .U128 a = ok z ∧ z.val = x.val * a.val := by
  simpa only [U16.cast_U128_val_eq] using mul_small x (UScalar.cast .U128 a) hx
    (by rw [U16.cast_U128_val_eq]; have := U16.lt_succ_max a; omega)

/-- Exact return status, including rejection and both invalid input cases. -/
theorem check_strong_probe_exact (k s : U16) :
    check_strong_probe k s = ok
      (if 20000 < k.val ∨ s.val = 0 then HomStatus.InvalidScale
       else if 350000000 + 35000 * s.val ≤ 27499 * k.val ∧
           64 * k.val + 525 * s.val ≤ 3000000 ∧
           264600 * k.val * k.val ≤
             (27499 * k.val - (350000000 + 35000 * s.val)) *
             (3000000 - (64 * k.val + 525 * s.val))
         then HomStatus.Ok else HomStatus.BracketFailed) := by
  unfold check_strong_probe
  simp only [gt_iff_lt, UScalar.lt_equiv, UScalar.eq_equiv, UScalar.ofNatCore_val_eq]
  by_cases hk : 20000 < k.val
  · simp [hk]
  by_cases hs : s.val = 0
  · simp [hs]
  have ss := U16.lt_succ_max s
  obtain ⟨a, ha, av⟩ := mul_input 27499#u128 k (by decide)
  obtain ⟨u, hu, uv⟩ := mul_input 35000#u128 s (by decide)
  obtain ⟨v, hv, vv⟩ := mul_input 64#u128 k (by decide)
  obtain ⟨w, hw, wv⟩ := mul_input 525#u128 s (by decide)
  simp only [UScalar.ofNatCore_val_eq] at av uv vv wv
  obtain ⟨b, hb, bv⟩ := spec_imp_exists (U128.add_spec (x := 350000000#u128) (y := u)
    (by rw [UScalar.ofNatCore_val_eq, U128.max_eq]; omega))
  rw [UScalar.ofNatCore_val_eq] at bv
  obtain ⟨c, hc, cv⟩ := spec_imp_exists (U128.add_spec (x := v) (y := w)
    (by rw [U128.max_eq]; omega))
  simp only [hk, hs, or_self, if_false, lift, bind_tc_ok, ha, hu, hb, hv, hw, hc,
    ← av, ← uv, ← bv, ← vv, ← wv, ← cv]
  by_cases hl : a.val < b.val
  · simp [hl, not_le.mpr hl]
  by_cases hr : 3000000 < c.val
  · simp [hr, not_le.mpr hr]
  obtain ⟨d, hd, dv⟩ := mul_input 264600#u128 k (by decide)
  rw [UScalar.ofNatCore_val_eq] at dv
  obtain ⟨e, he, ev⟩ := mul_input d k (by omega)
  obtain ⟨p, hp, pv, _⟩ := spec_imp_exists (U128.sub_spec (x := a) (y := b) (le_of_not_gt hl))
  obtain ⟨q, hq, qv, _⟩ := spec_imp_exists (U128.sub_spec (x := 3000000#u128) (y := c)
    (le_of_not_gt hr))
  rw [UScalar.ofNatCore_val_eq] at qv
  obtain ⟨f, hf, fv⟩ := mul_small p q (by omega) (by omega)
  simp only [hl, hr, if_false, le_of_not_gt hl, le_of_not_gt hr, true_and, hd, he, hp, hq,
    hf, bind_tc_ok, UScalar.le_equiv, ev, dv, fv, pv, qv]
  split <;> rfl

theorem check_strong_probe_iff (k s : U16) :
    check_strong_probe k s = ok HomStatus.Ok ↔
      k.val ≤ 20000 ∧ 0 < s.val ∧ 350000000 + 35000 * s.val ≤ 27499 * k.val ∧
      64 * k.val + 525 * s.val ≤ 3000000 ∧
      264600 * k.val * k.val ≤
        (27499 * k.val - (350000000 + 35000 * s.val)) *
        (3000000 - (64 * k.val + 525 * s.val)) := by
  rw [check_strong_probe_exact, Result.ok.injEq]
  split_ifs <;> simp <;> omega

open Lattice StrongTest

/-- The two diagonal denominators are 200000000 and 3000000. Their product
times the squared off-diagonal is 264600 times the squared amplitude index. -/
private theorem probe_comparison (k s : ℕ)
    (hl : 350000000 + 35000 * s ≤ 27499 * k) (hr : 64 * k + 525 * s ≤ 3000000)
    (hd : 264600 * k * k ≤ (27499 * k - (350000000 + 35000 * s)) *
      (3000000 - (64 * k + 525 * s))) :
    Comparison (k / 1000 / 20 * (9999 / 10000) - (1 - k / 1000 / 20) * (7 / 4))
      (1 - k / 1000 * (16 / 750)) (k / 1000 / 20 * (21 / 50)) (7 / 4 * (s / 10000)) := by
  have left : (350000000 : ℝ) + 35000 * s ≤ 27499 * k := by exact_mod_cast hl
  have right : (64 : ℝ) * k + 525 * s ≤ 3000000 := by exact_mod_cast hr
  have det := Nat.cast_le (α := ℝ) |>.mpr hd
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hl, Nat.cast_sub hr] at det
  push_cast at det
  constructor
  · linarith only [left]
  · linarith only [right]
  · linarith only [det]

/-- A successful probe gives the requested minimum modulus in the original
lattice norm, conditional on the finite record at amplitude twenty. -/
theorem check_strong_probe_lower (amplitude target : U16) {S : Lattice →L[ℝ] Lattice}
    (h : Record S) (run : check_strong_probe amplitude target = ok HomStatus.Ok) (x : Lattice) :
    (target.val : ℝ) / 10000 * ‖x‖ ≤ ‖atAmplitude ((amplitude.val : ℝ) / 1000) x‖ := by
  obtain ⟨ha, _, hl, hr, hd⟩ := (check_strong_probe_iff _ _).mp run
  have range : (amplitude.val : ℝ) / 1000 ∈ Set.Icc (0 : ℝ) 20 := by
    refine ⟨by positivity, ?_⟩
    have cap : (amplitude.val : ℝ) ≤ 20000 := by exact_mod_cast ha
    linarith only [cap]
  have bound := (h.bounds range).lower (probe_comparison _ _ hl hr hd) h.norm x
  rw [max_eq_left (by norm_num : (1 : ℝ) ≤ 7 / 4), mul_div_cancel_left₀ _ (by norm_num)] at bound
  exact bound

end Navier.CyclicTail

/-- info: 'Navier.CyclicTail.check_strong_probe_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.check_strong_probe_exact

/-- info: 'Navier.CyclicTail.check_strong_probe_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.check_strong_probe_iff

/-- info: 'Navier.CyclicTail.check_strong_probe_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.check_strong_probe_lower
