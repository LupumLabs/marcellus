import Max.Whitney.ReciprocalGradientScans
import Mathlib.Algebra.Order.Ring.Abs

/-! Exact replay of the two cross products used to check a weighted residual.
The signed magnitudes include both signed minima. All intermediate products
fit in i128 even at the largest permitted weight numerator and scale. -/

namespace Max.ReciprocalGradientWeights

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxReciprocalGradientSource.reciprocal_gradient

set_option autoImplicit false

def weightAt (weights : Slice GradientDefectWeight) (i : Nat) : GradientDefectWeight :=
  weights.val[i]?.getD ⟨0#u64, 0#u64⟩

/-- The exact integer equation tested by one row. -/
def WeightEquation (weights : Slice GradientDefectWeight) (r : Slice I32) (z : Slice I64)
    (s : U32) (i : Nat) : Prop :=
  ((weightAt weights i).numerator.val : ℤ) * ReciprocalGradientScans.entry32 r i * (s.val : ℤ) =
    ((weightAt weights i).denominator.val : ℤ) * ReciprocalGradientScans.entry64 z i

private theorem signed_abs {n : Nat} {x : ℤ} (low : -(n : ℤ) ≤ x) (high : x < (n : ℤ)) :
    x.natAbs ≤ n := by
  have h : (x.natAbs : ℤ) ≤ (n : ℤ) := by
    rw [Int.natCast_natAbs, abs_le]
    exact ⟨low, high.le⟩
  exact_mod_cast h

private theorem widen {ty : UScalarTy} (x : UScalar ty) (bound : x.val ≤ 2^64 - 1) :
    (UScalar.hcast .I128 x).val = (x.val : ℤ) := by
  have fits : (x.val : ℤ) ≤ IScalar.max .I128 := by
    norm_num [IScalar.max, IScalarTy.numBits, I128.max_eq]
    omega
  simpa only [lift, WP.spec_ok] using UScalar.hcast_inBounds_spec .I128 x fits

private theorem mul_exact (a b : I128) {A B : Nat} (ha : a.val.natAbs ≤ A)
    (hb : b.val.natAbs ≤ B) (limit : A * B < 2^127) :
    ∃ p : I128, a * b = ok p ∧ p.val = a.val * b.val := by
  have h : (a.val * b.val).natAbs < (2 : Nat)^127 := by
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul ha hb).trans_lt limit
  have h' : ((a.val * b.val).natAbs : ℤ) < (2 : ℤ)^127 := by exact_mod_cast h
  rw [Int.natCast_natAbs, abs_lt] at h'
  exact spec_imp_exists (I128.mul_spec (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega))

private theorem u64_bound (a : U64) : a.val ≤ 2^64 - 1 := by
  have h : a.val < 2^64 := a.bv.isLt
  omega

private theorem u32_bound (s : U32) : s.val ≤ 2^32 - 1 := by
  have h : s.val < 2^32 := s.bv.isLt
  omega

private theorem expected_product (a : U64) (r : I32) (s : U32) :
    ∃ p v : I128, UScalar.hcast .I128 a * IScalar.cast .I128 r = ok p ∧
      p * UScalar.hcast .I128 s = ok v ∧ v.val = (a.val : ℤ) * r.val * (s.val : ℤ) := by
  have ha := widen a (u64_bound a)
  have hr := IScalar.val_mod_pow_greater_numBits .I128 r (by decide)
  have hs := widen s ((u32_bound s).trans (by decide))
  have ra : r.val.natAbs ≤ 2^31 := signed_abs r.hmin r.hmax
  have wA : (UScalar.hcast .I128 a).val.natAbs ≤ 2^64 - 1 := by
    simpa only [ha, Int.natAbs_natCast] using u64_bound a
  have wR : (IScalar.cast .I128 r).val.natAbs ≤ 2^31 := by rwa [hr]
  have wS : (UScalar.hcast .I128 s).val.natAbs ≤ 2^32 - 1 := by
    simpa only [hs, Int.natAbs_natCast] using u32_bound s
  obtain ⟨p, mulP, valP⟩ := mul_exact _ _ wA wR (by decide)
  have wP : p.val.natAbs ≤ (2^64 - 1) * 2^31 := by
    rw [valP, Int.natAbs_mul]
    exact Nat.mul_le_mul wA wR
  obtain ⟨v, mulV, valV⟩ := mul_exact _ _ wP wS (by decide)
  exact ⟨p, v, mulP, mulV, by rw [valV, valP, ha, hr, hs]⟩

private theorem claimed_product (b : U64) (z : I64) :
    ∃ v : I128, UScalar.hcast .I128 b * IScalar.cast .I128 z = ok v ∧
      v.val = (b.val : ℤ) * z.val := by
  have hb := widen b (u64_bound b)
  have hz := IScalar.val_mod_pow_greater_numBits .I128 z (by decide)
  have za : z.val.natAbs ≤ 2^63 := signed_abs z.hmin z.hmax
  have wB : (UScalar.hcast .I128 b).val.natAbs ≤ 2^64 - 1 := by
    simpa only [hb, Int.natAbs_natCast] using u64_bound b
  have wZ : (IScalar.cast .I128 z).val.natAbs ≤ 2^63 := by rwa [hz]
  obtain ⟨v, ran, val⟩ := mul_exact _ _ wB wZ (by decide)
  exact ⟨v, ran, by rw [val, hb, hz]⟩

private theorem index_word {α : Type} (s : Slice α) (i : Usize) (fallback : α)
    (within : i.val < s.length) : s.index_usize i = ok (s.val[i.val]?.getD fallback) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem within]

private theorem weight_step (weights : Slice GradientDefectWeight) (r : Slice I32) (z : Slice I64)
    (s : U32) (hr : r.length = weights.length) (hz : z.length = weights.length)
    (i : Usize) (hi : i.val < weights.length) [Decidable (WeightEquation weights r z s i.val)] :
    ∃ next : Usize, next.val = i.val + 1 ∧ kernel.first_weight_mismatch_loop.body weights r z s i =
      ok (if WeightEquation weights r z s i.val then cont next else done (some i)) := by
  have rRead := index_word r i 0#i32 (hr ▸ hi)
  have zRead := index_word z i 0#i64 (hz ▸ hi)
  have wRead : weights.index_usize i = ok (weightAt weights i.val) :=
    index_word weights i _ hi
  obtain ⟨p, expected, firstMul, secondMul, expectedVal⟩ := expected_product
    (weightAt weights i.val).numerator (r.val[i.val]?.getD 0#i32) s
  obtain ⟨claimed, lastMul, claimedVal⟩ := claimed_product
    (weightAt weights i.val).denominator (z.val[i.val]?.getD 0#i64)
  have fits : i.val + (1#usize : Usize).val ≤ Usize.max :=
    Nat.succ_le_of_lt (hi.trans_le weights.length_ineq)
  obtain ⟨next, added, inc⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) fits)
  have cmp : expected = claimed ↔ WeightEquation weights r z s i.val := by
    rw [IScalar.eq_equiv, expectedVal, claimedVal]
    rfl
  refine ⟨next, inc, ?_⟩
  simp only [kernel.first_weight_mismatch_loop.body, UScalar.lt_equiv, Slice.len_val, hi, if_true,
    rRead, zRead, wRead, lift, bind_tc_ok, firstMul, secondMul, lastMul, bne_iff_ne, ne_eq,
    cmp, added, ite_not]
  split <;> rfl

/-- Every dimensionally valid weight scan terminates. Its empty mismatch
result is equivalent to the integer cross-product equality at every row. -/
theorem weight_scan_checked (weights : Slice GradientDefectWeight) (r : Slice I32) (z : Slice I64)
    (s : U32) (hr : r.length = weights.length) (hz : z.length = weights.length) :
    ∃ b, kernel.first_weight_mismatch weights r z s = ok b ∧
      (b = none ↔ ∀ i < weights.length, WeightEquation weights r z s i) := by
  classical
  let body := kernel.first_weight_mismatch_loop.body weights r z s
  have stop (i : Usize) (hi : weights.length ≤ i.val) : body i = ok (done none) := by
    simp [body, kernel.first_weight_mismatch_loop.body, UScalar.lt_equiv, Nat.not_lt.mpr hi]
  obtain ⟨b, ran, eqv⟩ := ReciprocalGradientScans.scan body weights.length
    (WeightEquation weights r z s) (fun i hi => weight_step weights r z s hr hz i hi) stop 0#usize
  refine ⟨b, ran, ?_⟩
  simpa only [show (0#usize : Usize).val = 0 by rfl, Nat.zero_le, true_implies] using eqv

theorem weight_scan_iff (weights : Slice GradientDefectWeight) (r : Slice I32) (z : Slice I64)
    (s : U32) (hr : r.length = weights.length) (hz : z.length = weights.length) :
    kernel.first_weight_mismatch weights r z s = ok none ↔
      ∀ i < weights.length, WeightEquation weights r z s i := by
  obtain ⟨_, ran, eqv⟩ := weight_scan_checked weights r z s hr hz
  simpa only [ran, Result.ok.injEq] using eqv

end Max.ReciprocalGradientWeights
