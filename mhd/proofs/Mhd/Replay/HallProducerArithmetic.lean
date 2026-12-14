import Mhd.Generated.HallProducerReplay
import Mathlib.Tactic.Ring

/-! Accepted executions of the Hall producer round both signed slab endpoints
outward and bound the rational squared tail in integer helicity words. -/

namespace Mhd.HallProducerArithmetic

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.HallProducer.hall_producer.kernel

set_option autoImplicit false

private theorem bind_ok_iff {α β : Type} {e : Result α} {k : α → Result β} {y : β} :
    (e >>= k) = ok y ↔ ∃ x, e = ok x ∧ k x = ok y := by
  cases e <;> simp

private theorem guard_ok_iff {α : Type} {p : Prop} [Decidable p] {e : Result (Option α)} {y : α} :
    (if p then ok none else e) = ok (some y) ↔ ¬p ∧ e = ok (some y) := by
  by_cases h : p <;> simp [h]

private theorem imul_value {x y z : I128} (h : x * y = ok z) : z.val = x.val * y.val := by
  change IScalar.mul x y = ok z at h
  have spec := IScalar.mul_equiv x y
  rw [h] at spec
  exact spec.2.2.1

private theorem iadd_value {x y z : I128} (h : x + y = ok z) : z.val = x.val + y.val := by
  have spec := IScalar.add_equiv x y
  rw [h] at spec
  exact spec.2.1

private theorem isub_value {x y z : I128} (h : x - y = ok z) : z.val = x.val - y.val := by
  have spec := IScalar.sub_equiv x y
  rw [h] at spec
  exact spec.2.1

private theorem checked_sub_value {x y z : I128} (h : I128.checked_sub x y = some z) :
    z.val = x.val - y.val := by
  have spec := I128.checked_sub_bv_spec x y
  change (match I128.checked_sub x y with | some _ => _ | none => _) at spec
  rw [h] at spec
  exact spec.2.2.1

private theorem trunc_div_rem (n d : I128) (hd : 0 < d.val) :
    ∃ q r : I128, n / d = ok q ∧ n % d = ok r ∧
      q.val = n.val.tdiv d.val ∧ r.val = n.val.tmod d.val := by
  obtain ⟨q, hq, vq⟩ := IScalar.div_spec (x := n) (y := d) hd.ne' (by omega)
  obtain ⟨r, hr, vr⟩ := spec_imp_exists (IScalar.rem_spec n hd.ne')
  exact ⟨q, r, hq, hr, vq, vr⟩

private theorem floor_div_bound {n d out : I128} (hd : 0 < d.val) (run : floor_div n d = ok out) :
    out.val * d.val ≤ n.val := by
  obtain ⟨q, r, hq, hr, vq, vr⟩ := trunc_div_rem n d hd
  have sum := Int.tmod_add_tdiv_mul n.val d.val
  have low := Int.lt_tmod_of_pos n.val hd
  rw [← vr, ← vq] at sum
  rw [← vr] at low
  simp only [floor_div, hq, hr, bind_tc_ok, IScalar.lt_equiv,
    show (0#i128 : I128).val = 0 from rfl] at run
  split at run
  · rw [isub_value run, show (1#i128 : I128).val = 1 from rfl, sub_mul, one_mul]
    omega
  · cases run
    omega

private theorem ceil_div_bound {n d out : I128} (hd : 0 < d.val) (run : ceil_div n d = ok out) :
    n.val ≤ out.val * d.val := by
  obtain ⟨q, r, hq, hr, vq, vr⟩ := trunc_div_rem n d hd
  have sum := Int.tmod_add_tdiv_mul n.val d.val
  have high := Int.tmod_lt_of_pos n.val hd
  rw [← vr, ← vq] at sum
  rw [← vr] at high
  simp only [ceil_div, hq, hr, bind_tc_ok, gt_iff_lt, IScalar.lt_equiv,
    show (0#i128 : I128).val = 0 from rfl] at run
  split at run
  · rw [iadd_value run, show (1#i128 : I128).val = 1 from rfl, add_mul, one_mul]
    omega
  · cases run
    omega

private theorem widenTicks {ty : UScalarTy} (x : UScalar ty) (h : ty.numBits ≤ 64) :
    (UScalar.hcast .I128 x).val = (x.val : ℤ) := by
  have bound : x.val < 2 ^ ty.numBits := x.bv.isLt
  have power : 2 ^ ty.numBits ≤ (2 : ℕ) ^ 64 := Nat.pow_le_pow_right (by decide) h
  simpa only [lift, spec_ok] using UScalar.hcast_inBounds_spec .I128 x
    (by rw [IScalar.max_IScalarTy_I128_eq, I128.max_eq]; omega)

/-- Multiplying the signed endpoints by the positive clock rate recovers bounds
on the two extreme rate integrals, including slabs with negative rates. -/
theorem slab_words_spec (lower upper : I64) (ticks : U64) (ticksPerUnit : U32) (out : SlabWords)
    (run : slab_words lower upper ticks ticksPerUnit = ok (some out)) :
    (out.center.val - (out.quadrature.val : ℤ)) * ticksPerUnit.val ≤ lower.val * ticks.val ∧
    upper.val * ticks.val ≤ (out.center.val + out.quadrature.val) * ticksPerUnit.val := by
  simp only [slab_words, lift, bind_tc_ok, guard_ok_iff, bind_ok_iff, gt_iff_lt,
    IScalar.lt_equiv, UScalar.eq_equiv, show (0#u32 : U32).val = 0 from rfl] at run
  obtain ⟨ordered, _, clock, ln, lnRun, lo, loRun, un, unRun, hi, hiRun, run⟩ := run
  split at run <;> try (solve | simp at run)
  rename_i width widthRun
  simp only [bind_ok_iff, guard_ok_iff, Result.ok.injEq, Option.some.injEq] at run
  obtain ⟨half, halfRun, quad, quadRun, limit, center, centerRun, rfl⟩ := run
  have hd : 0 < (ticksPerUnit.val : ℤ) := by omega
  have hd' : 0 < (UScalar.hcast .I128 ticksPerUnit).val := by
    rwa [widenTicks _ (by decide)]
  have loBound := floor_div_bound hd' loRun
  have hiBound := ceil_div_bound hd' hiRun
  have widen (x : I64) := IScalar.val_mod_pow_greater_numBits .I128 x (by decide)
  simp only [imul_value lnRun, imul_value unRun, widen, widenTicks ticks (by decide),
    widenTicks ticksPerUnit (by decide)] at loBound hiBound
  have orderedRates := mul_le_mul_of_nonneg_right (le_of_not_gt ordered) (Int.natCast_nonneg ticks.val)
  have orderedWords := (mul_le_mul_iff_left₀ hd).mp (loBound.trans (orderedRates.trans hiBound))
  have widthVal := checked_sub_value widthRun
  obtain ⟨q, _, hq, _, vq, _⟩ := trunc_div_rem width 2#i128 (by decide)
  have halfVal : half.val = width.val.tdiv 2 :=
    (congrArg IScalar.val (Result.ok.inj (halfRun.symm.trans hq))).trans vq
  have quadVal := isub_value quadRun
  have centerVal := iadd_value centerRun
  have rem := Int.tmod_add_tdiv_mul width.val 2
  have remNonneg := Int.tmod_nonneg 2 (show 0 ≤ width.val by omega)
  have castRadius : ((IScalar.hcast .U64 quad).val : ℤ) = quad.val := by
    have fits : quad.val ≤ UScalar.max .U64 := by
      rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq]
      exact le_of_not_gt limit
    simpa only [lift, spec_ok] using IScalar.hcast_inBounds_spec .U64 quad ⟨by omega, fits⟩
  change (center.val - ((IScalar.hcast .U64 quad).val : ℤ)) * ticksPerUnit.val ≤ _ ∧
    _ ≤ (center.val + (IScalar.hcast .U64 quad).val) * ticksPerUnit.val
  rw [castRadius]
  refine ⟨(mul_le_mul_of_nonneg_right ?_ hd.le).trans loBound, ?_⟩
  · omega
  · rwa [show center.val + quad.val = hi.val by omega]

private theorem umul_value {x y z : U128} (h : x * y = ok z) : z.val = x.val * y.val := by
  change UScalar.mul x y = ok z at h
  have spec := UScalar.mul_equiv x y
  rw [h] at spec
  exact spec.2.1

private theorem uadd_value {x y z : U128} (h : x + y = ok z) : z.val = x.val + y.val := by
  have spec := UScalar.add_equiv x y
  rw [h] at spec
  exact spec.2.1

private theorem checked_mul_value {x y z : U128} (h : U128.checked_mul x y = some z) :
    z.val = x.val * y.val := by
  have spec := U128.checked_mul_bv_spec x y
  rw [h] at spec
  exact spec.2.1

private theorem square_times_value {x y z : U128} (h : square_times x y = ok (some z)) :
    z.val = x.val ^ 2 * y.val := by
  simp only [square_times, lift, bind_tc_ok] at h
  split at h <;> try (solve | simp at h)
  rename_i sq hs
  rw [checked_mul_value (Result.ok.inj h), checked_mul_value hs, pow_two]

private theorem ceil_ratio_bound {n d out : U128} (run : ceil_ratio n d = ok out) :
    n.val ≤ out.val * d.val := by
  simp only [ceil_ratio, bind_ok_iff, UScalar.eq_equiv, show (0#u128 : U128).val = 0 from rfl] at run
  obtain ⟨q, hq, r, hr, run⟩ := run
  have hchecked : U128.checked_div n d = some q := by
    change Option.ofResult (n / d) = some q
    rw [hq]
    rfl
  have quot := U128.checked_div_bv_spec n d
  rw [hchecked] at quot
  obtain ⟨r', hr', vr'⟩ := spec_imp_exists (UScalar.rem_spec n quot.1)
  have vr : r.val = n.val % d.val :=
    (congrArg UScalar.val (Result.ok.inj (hr.symm.trans hr'))).trans vr'
  have sum := Nat.mod_add_div n.val d.val
  have limit := Nat.mod_lt n.val (Nat.pos_of_ne_zero quot.1)
  rw [Nat.mul_comm d.val, ← quot.2.1, ← vr] at sum
  rw [← vr] at limit
  split at run
  · cases run
    omega
  · rw [uadd_value run, show (1#u128 : U128).val = 1 from rfl, add_mul, one_mul]
    omega

/-- A successful ceiling bounds the time-integrated squared budget after
clearing the coefficient, wavenumber, clock and helicity denominators. -/
theorem tail_square_threshold_spec (l f b scale kNum kDen : U32) (ticks : U64)
    (ticksPerUnit : U32) (helicityDen : U64) (threshold : U128)
    (run : tail_square_threshold l f b scale kNum kDen ticks ticksPerUnit helicityDen =
      ok (some threshold)) :
    4 * helicityDen.val ^ 2 * l.val ^ 2 * f.val ^ 2 * b.val * ticks.val * kDen.val ^ 2 ≤
      threshold.val * (scale.val ^ 5 * ticksPerUnit.val * kNum.val ^ 2) := by
  rcases eq_or_ne l (0#u32) with rfl | hl
  · simp [show (0#u32 : U32).val = 0 from rfl]
  rcases eq_or_ne f (0#u32) with rfl | hf
  · simp [show (0#u32 : U32).val = 0 from rfl]
  rcases eq_or_ne b (0#u32) with rfl | hb
  · simp [show (0#u32 : U32).val = 0 from rfl]
  simp only [tail_square_threshold, lift, bind_tc_ok, guard_ok_iff, bind_ok_iff,
    if_neg hl, if_neg hf, if_neg hb] at run
  obtain ⟨_, _, _, _, _, _, lf, hlf, coeff, hc, twice, ht, run⟩ := run
  split at run <;> try (solve | simp at run)
  rename_i gain hg
  simp only [bind_ok_iff] at run
  obtain ⟨tb, htb, nOpt, nRun, run⟩ := run
  rcases nOpt with _ | num
  · simp at run
  simp only [bind_ok_iff] at run
  obtain ⟨ss, hss, sk, hsk, ts, hts, dOpt, dRun, run⟩ := run
  rcases dOpt with _ | den
  · simp at run
  simp only [bind_ok_iff, Result.ok.injEq, Option.some.injEq] at run
  obtain ⟨_, finalRun, rfl⟩ := run
  have covered := ceil_ratio_bound finalRun
  simp only [square_times_value nRun, square_times_value dRun, checked_mul_value hg,
    umul_value hlf, umul_value hc, umul_value ht, umul_value htb, umul_value hss,
    umul_value hsk, umul_value hts, U32.cast_U128_val_eq, U64.cast_U128_val_eq,
    show (2#u128 : U128).val = 2 from rfl] at covered
  convert covered using 1 <;> ring

/-- The acceptance comparison certifies the square of the proposed u64 radius. -/
theorem covers_radius_spec (threshold : U128) (radius : U64)
    (run : covers_radius threshold radius = ok true) : threshold.val ≤ radius.val ^ 2 := by
  simp only [covers_radius, lift, bind_tc_ok, bind_ok_iff, Result.ok.injEq,
    decide_eq_true_eq, ge_iff_le, UScalar.le_equiv] at run
  obtain ⟨square, hs, accepted⟩ := run
  simpa only [umul_value hs, U64.cast_U128_val_eq, pow_two] using accepted

end Mhd.HallProducerArithmetic
