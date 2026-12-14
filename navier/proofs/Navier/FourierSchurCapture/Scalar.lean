import Navier.FourierSchurCapture.Funs
import Mathlib.Tactic.Ring

/-! Exact 192-bit comparisons at the Fourier replay boundary. -/

namespace Navier.FourierSchurCapture

open Aeneas Aeneas.Std WP Result NavierFourierSchurCapture
open hom_poly.kernel hom_poly.schur

set_option autoImplicit false

private theorem widen (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  have := U64.lt_succ_max x
  change x.val < 2 ^ 128
  omega

private theorem mul64 (x y : U128) (hx : x.val < 2 ^ 64) (hy : y.val < 2 ^ 64) :
    ∃ z, x * y = ok z ∧ z.val = x.val * y.val ∧ z.val ≤ (2 ^ 64 - 1) ^ 2 := by
  have bound : x.val * y.val ≤ (2 ^ 64 - 1) ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨z, hc, hz⟩ := spec_imp_exists (U128.mul_spec (x := x) (y := y)
    (bound.trans (by rw [U128.max_eq]; decide)))
  exact ⟨z, hc, hz, hz ▸ bound⟩

private theorem split64 (x : U128) :
    ∃ hi, x >>> 64#i32 = ok hi ∧ hi.val < 2 ^ 64 ∧
      hi.val * 2 ^ 64 + (UScalar.cast .U64 x).val = x.val := by
  obtain ⟨hi, hc, hv, _⟩ := spec_imp_exists
    (U128.ShiftRight_IScalar_spec x 64#i32 (by decide) (by decide))
  have hd : hi.val = x.val / 2 ^ 64 := by rw [hv, Nat.shiftRight_eq_div_pow]; rfl
  have := U128.lt_succ_max x
  refine ⟨hi, hc, by omega, ?_⟩
  rw [UScalar.cast_val_eq, hd]
  change x.val / 2 ^ 64 * 2 ^ 64 + x.val % 2 ^ 64 = x.val
  omega

/-- The carry from the low product fits even when both high factors are maximal. -/
theorem product_exact (a : U128) (b : U64) :
    ∃ (hi : U128) (lo : U64), product a b = ok (hi, lo) ∧
      hi.val * 2 ^ 64 + lo.val = a.val * b.val := by
  obtain ⟨upper, hc, hu, ha⟩ := split64 a
  have hb : (UScalar.cast .U128 b).val < 2 ^ 64 := by rw [widen]; exact b.hBounds
  obtain ⟨low, hl, hlv, _⟩ := mul64 (UScalar.cast .U128 (UScalar.cast .U64 a))
    (UScalar.cast .U128 b) (by rw [widen]; exact (UScalar.cast .U64 a).hBounds) hb
  obtain ⟨high, hh, hhv, hmax⟩ := mul64 upper _ hu hb
  obtain ⟨carry, hcc, hcb, hcv⟩ := split64 low
  obtain ⟨top, ht, htv⟩ := spec_imp_exists
    (U128.add_spec (x := high) (y := carry) (by rw [U128.max_eq]; omega))
  refine ⟨top, UScalar.cast .U64 low, ?_, ?_⟩
  · simp only [product, lift, bind_tc_ok, hl, hc, hh, hcc, ht]
  · rw [htv, add_mul, add_assoc, hcv, hhv, hlv, widen, widen, ← ha]
    ring

private theorem strict (lh rh : U128) (ll rl : U64) :
    (if lh < rh then ok HomStatus.Ok else
      if lh = rh then
        if ll < rl then ok HomStatus.Ok else ok HomStatus.BracketFailed
      else ok HomStatus.BracketFailed) = ok HomStatus.Ok ↔
      lh.val * 2 ^ 64 + ll.val < rh.val * 2 ^ 64 + rl.val := by
  have := U64.lt_succ_max ll
  have := U64.lt_succ_max rl
  have he : lh = rh ↔ lh.val = rh.val := ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
  simp only [UScalar.lt_equiv, he]
  split_ifs <;> simp <;> omega

private theorem inclusive (lh rh : U128) (ll rl : U64) :
    (if lh < rh then ok HomStatus.Ok else
      if lh = rh then
        if ll ≤ rl then ok HomStatus.Ok else ok HomStatus.BracketFailed
      else ok HomStatus.BracketFailed) = ok HomStatus.Ok ↔
      lh.val * 2 ^ 64 + ll.val ≤ rh.val * 2 ^ 64 + rl.val := by
  have := U64.lt_succ_max ll
  have := U64.lt_succ_max rl
  have he : lh = rh ↔ lh.val = rh.val := ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
  simp only [UScalar.lt_equiv, UScalar.le_equiv, he]
  split_ifs <;> simp <;> omega

theorem defect_iff (p : DiskCaps) (floor target : U64) :
    defect p floor target = ok HomStatus.Ok ↔
      p.row.val * (p.residual.val + p.port_residual.val) <
        floor.val * (target.val - p.finite.val) * 2 := by
  unfold defect
  split
  next h =>
    simp [Nat.sub_eq_zero_of_le ((UScalar.le_equiv _ _).mp h)]
  next h =>
    have ht := (UScalar.lt_equiv _ _).mp (lt_of_not_ge h)
    obtain ⟨margin, hm, hmv, _⟩ := spec_imp_exists
      (U64.sub_spec (x := target) (y := p.finite) ht.le)
    obtain ⟨total, hs, hsv⟩ := spec_imp_exists (U128.add_spec
      (x := UScalar.cast .U128 p.residual) (y := UScalar.cast .U128 p.port_residual)
      (by rw [widen, widen, U128.max_eq]; scalar_tac))
    obtain ⟨twice, hf, hfv⟩ := spec_imp_exists
      (U128.mul_spec (x := UScalar.cast .U128 floor) (y := 2#u128)
        (by rw [widen, U128.max_eq]; scalar_tac))
    obtain ⟨lh, ll, left, hl⟩ := product_exact total p.row
    obtain ⟨rh, rl, right, hr⟩ := product_exact twice margin
    simp only [lift, bind_tc_ok, hs, left, hf, hm, right]
    refine (strict lh rh ll rl).trans ?_
    rw [hl, hr, hsv, hfv, hmv, widen, widen, widen,
      show (2#u128).val = 2 from rfl, mul_comm _ p.row.val, mul_right_comm floor.val]

theorem radius_iff (p : MixedResidualSquares) (mass : U64) (gain : U32)
    (floorSq toleranceSq : U64) :
    radius p mass gain floorSq toleranceSq = ok HomStatus.Ok ↔
      gain.val ^ 2 * p.dual.val * p.primal.val ≤ mass.val * floorSq.val * toleranceSq.val := by
  have hg : (UScalar.cast .U128 gain).val = gain.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    have := U32.lt_succ_max gain
    change gain.val < 2 ^ 128
    omega
  have hg' : (UScalar.cast .U128 gain).val < 2 ^ 64 := by
    have := U32.lt_succ_max gain
    omega
  obtain ⟨gainSq, hc, hv, _⟩ := mul64 _ _ hg' hg'
  have hfit : gainSq.val < 2 ^ 64 := by
    rw [hv, hg]
    exact (Nat.mul_lt_mul_of_lt_of_lt gain.hBounds gain.hBounds).trans_le (by decide)
  obtain ⟨weight, hw, hwv, _⟩ := mul64 (UScalar.cast .U128 mass) (UScalar.cast .U128 floorSq)
    (by rw [widen]; exact mass.hBounds) (by rw [widen]; exact floorSq.hBounds)
  obtain ⟨factor, hf, hfv, _⟩ := mul64 gainSq (UScalar.cast .U128 p.dual)
    hfit (by rw [widen]; exact p.dual.hBounds)
  obtain ⟨lh, ll, left, hl⟩ := product_exact factor p.primal
  obtain ⟨rh, rl, right, hr⟩ := product_exact weight toleranceSq
  simp only [radius, lift, bind_tc_ok, hc, hw, hf, left, right]
  refine (inclusive lh rh ll rl).trans ?_
  rw [hl, hr, hfv, hwv, hv, hg, widen, widen, widen, sq]

end Navier.FourierSchurCapture
