import Mhd.Bridges.CoupledRounding

/-! Exact integer alignment of finite binary64 operands for NativeCt. -/

namespace Mhd.CoupledRounding

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.CoupledPairing

set_option autoImplicit false

def count (m : I64) (s : U32) : ℤ := m.val * 2^s.val

structure Split (m : I64) (s : U32) : Prop where
  upper : |m.val| < 2^53
  exponent : s.val ≤ 2045
  hidden : 0 < s.val → 2^52 ≤ |m.val|

def Correct (x u : ℤ) (out : Option (I16 × U64 × U32)) : Prop :=
  match out with
  | none => ¬InRange x u
  | some (q, r, s) => InRange x u ∧ r.val < 2^53 ∧ s.val ≤ 2045 ∧
      Cell x u q.val ((r.val : ℤ) * 2^s.val)

variable {m u : I64} {s t : U32}

private theorem wider {i j : ℕ} (h : i ≤ j) : (2 : ℤ)^i ≤ 2^j :=
  pow_le_pow_right₀ (by decide) h

/-- A gap of seventeen or more leaves no signed count in range. -/
theorem too_large (a : Split m s) (b : Split u t) (pos : 0 < u.val)
    (gap : t.val + 16 < s.val) : ¬InRange (count m s) (count u t) := by
  have upper : count u t < 2^53 * 2^t.val :=
    mul_lt_mul_of_pos_right (abs_lt.mp b.upper).2 (by positivity)
  have low : (2 : ℤ)^52 * 2^(t.val+17) ≤ |count m s| := by
    rw [count, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2^s.val)]
    exact mul_le_mul (a.hidden (by omega)) (wider gap) (by positivity) (abs_nonneg _)
  have distance : 65536 * count u t < |count m s| := by
    apply lt_of_lt_of_le _ low
    rw [pow_add, mul_comm ((2 : ℤ)^t.val), ← mul_assoc]
    exact (mul_lt_mul_of_pos_left upper (by decide : (0 : ℤ) < 65536)).trans_eq
      (by rw [← mul_assoc]; rfl)
  have : 0 < count u t := mul_pos pos (by positivity)
  rintro ⟨lo, hi⟩
  exact distance.not_ge (abs_le.mpr (by omega))

/-- At the other extreme the source is strictly below half a unit. -/
theorem too_small (a : Split m s) (b : Split u t) (pos : 0 < u.val)
    (gap : s.val + 1 < t.val) : 2 * |count m s| < count u t := by
  have base := b.hidden (by omega)
  rw [abs_of_pos pos] at base
  rw [count, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2^s.val), ← mul_assoc]
  calc
    _ < (2 : ℤ)^54 * 2^s.val :=
      mul_lt_mul_of_pos_right (show 2 * |m.val| < 2^54 by have := a.upper; omega)
        (by positivity : (0 : ℤ) < 2^s.val)
    _ = (2 : ℤ)^52 * 2^(s.val+2) := by rw [pow_add, mul_comm ((2 : ℤ)^s.val), ← mul_assoc]; rfl
    _ ≤ _ := mul_le_mul base (wider gap) (by positivity) pos.le

private theorem widen (m : I64) : (IScalar.cast .I128 m).val = m.val :=
  IScalar.cast_inBounds_spec .I128 m (by scalar_tac)

private theorem narrow {ty : IScalarTy} (r : IScalar ty) (lo : 0 ≤ r.val) (hi : r.val < 2^53) :
    ((IScalar.hcast .U64 r).val : ℤ) = r.val := by
  rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt lo, Int.toNat_of_nonneg lo]
  change r.val < 2^64
  omega

private def align (m : I64) (s : U32) (u : I64) (t : U32) :
    Result (I128 × I128 × U32) :=
  if s ≥ t then do
    let k ← s - t
    let p ← 1#i128 <<< k
    let x ← IScalar.cast .I128 m * p
    ok (x, IScalar.cast .I128 u, t)
  else do
    let d ← 2#i128 * IScalar.cast .I128 u
    ok (IScalar.cast .I128 m, d, s)

private theorem power (k : U32) (small : k.val ≤ 16) :
    ∃ p : I128, 1#i128 <<< k = ok p ∧ p.val = 2^k.val := by
  obtain ⟨p, ep, vp, _⟩ := spec_imp_exists (I128.ShiftLeft_spec 1#i128 k (by omega))
  simp only [Int.shiftLeft_eq, show (1#i128).val = 1 from rfl, one_mul, I128.size, I128.numBits] at vp
  refine ⟨p, ep, ?_⟩
  rw [vp]
  apply Arith.Int.bmod_pow2_eq_of_inBounds
  · exact le_trans (neg_nonpos.mpr (pow_nonneg (by decide) _)) (pow_nonneg (by decide) _)
  · exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : k.val < 127)

private theorem aligned (a : Split m s) (b : Split u t) (pos : 0 < u.val)
    (hi : s.val ≤ t.val + 16) (lo : t.val ≤ s.val + 1) :
    ∃ (x d : I128) (p : U32), align m s u t = ok (x,d,p) ∧
      |x.val| < 2^69 ∧ 0 < d.val ∧ d.val < 2^54 ∧ p.val ≤ 2045 ∧
      count m s = x.val * 2^p.val ∧ count u t = d.val * 2^p.val := by
  have small := (abs_lt.mp b.upper).2
  by_cases ge : t.val ≤ s.val
  · obtain ⟨k, ek, vk, _⟩ := spec_imp_exists (U32.sub_spec (x := s) (y := t) ge)
    obtain ⟨p, ep, vp⟩ := power k (by omega)
    have limit : |(IScalar.cast .I128 m).val * p.val| < 2^69 := by
      rw [widen, vp, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2^k.val)]
      exact (mul_lt_mul_of_pos_right a.upper (by positivity : (0 : ℤ) < 2^k.val)).trans_le
        (by rw [← pow_add]; exact wider (by omega))
    have range := abs_lt.mp limit
    obtain ⟨x, ex, vx⟩ := spec_imp_exists (I128.mul_spec (x := IScalar.cast .I128 m) (y := p)
      (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega))
    refine ⟨x, IScalar.cast .I128 u, t, ?_, vx.symm ▸ limit, by rw [widen]; exact pos,
      by rw [widen]; omega, b.exponent, ?_, by rw [widen]; rfl⟩
    · simp only [align, if_pos (show s ≥ t from ge), ek, ep, ex, bind_tc_ok]
    · rw [count, vx, widen, vp, mul_assoc, ← pow_add, show k.val + t.val = s.val by omega]
  have twice : (2#i128).val = 2 := rfl
  obtain ⟨d, ed, vd⟩ := spec_imp_exists (I128.mul_spec (x := 2#i128) (y := IScalar.cast .I128 u)
    (by rw [I128.min_eq, twice, widen]; omega) (by rw [I128.max_eq, twice, widen]; omega))
  rw [twice, widen] at vd
  refine ⟨IScalar.cast .I128 m, d, s, ?_, by rw [widen]; have := a.upper; omega,
    by omega, by omega, a.exponent, by rw [widen]; rfl, ?_⟩
  · simp only [align, if_neg (show ¬s ≥ t from ge), ed, bind_tc_ok]
  · rw [count, show t.val = s.val + 1 by omega, pow_succ, vd]
    ring

private theorem unsigned (m : I64) (small : |m.val| < 2^53) :
    ∃ a : I64, (if m < 0#i64 then -. m else ok m) = ok a ∧
      ((IScalar.hcast .U64 a).val : ℤ) = |m.val| := by
  have range := abs_lt.mp small
  by_cases neg : m.val < 0
  · obtain ⟨a, ea, va⟩ := spec_imp_exists (HNeg.hNeg.step m (by
      intro h
      rw [h, IScalar.min_IScalarTy_I64_eq, I64.min_eq] at range
      omega))
    refine ⟨a, (if_pos (show m < 0#i64 from neg)).trans ea, ?_⟩
    rw [narrow a (by omega) (by omega), va, abs_of_neg neg]
  refine ⟨m, if_neg (show ¬m < 0#i64 from neg), ?_⟩
  rw [narrow m (by omega) (by omega), abs_of_nonneg (by omega)]

/-- Exact nearest-even quantization, including out-of-range refusal. -/
theorem quantize_spec (a : Split m s) (b : Split u t) (pos : 0 < u.val) :
    ∃ out, quantize m s u t = ok out ∧ Correct (count m s) (count u t) out := by
  have unit : 0 < count u t := mul_pos pos (by positivity)
  have sb := a.exponent
  have tb := b.exponent
  obtain ⟨i, ei, vi⟩ := spec_imp_exists (U32.add_spec (x := t) (y := 16#u32)
    (by rw [U32.max_eq]; change t.val + 16 ≤ 4294967295; omega))
  obtain ⟨j, ej, vj⟩ := spec_imp_exists (U32.add_spec (x := s) (y := 1#u32)
    (by rw [U32.max_eq]; change s.val + 1 ≤ 4294967295; omega))
  change i.val = t.val + 16 at vi
  change j.val = s.val + 1 at vj
  simp only [quantize, ei, ej, bind_tc_ok]
  by_cases high : i < s
  · have h : i.val < s.val := high
    exact ⟨none, if_pos high, too_large a b pos (by omega)⟩
  rw [if_neg high]
  by_cases low : j < t
  · have h : j.val < t.val := low
    have tiny := too_small a b pos (by omega)
    obtain ⟨v, ev, vv⟩ := unsigned m a.upper
    let r := IScalar.hcast .U64 v
    have cell : Cell (count m s) (count u t) 0 ((r.val : ℤ) * 2^s.val) := by
      have z : (r.val : ℤ) * 2^s.val = |count m s| := by
        rw [count, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2^s.val), vv]
      rw [z]
      exact ⟨by rw [zero_mul, sub_zero], tiny.le, fun _ => rfl⟩
    refine ⟨some (0#i16,r,s), ?_, (cell.fits unit).mp (by decide), ?_, sb, cell⟩
    · simp only [if_pos low, ev, lift, bind_tc_ok]; rfl
    · have := a.upper
      change (IScalar.hcast .U64 v).val < _
      omega
  rw [if_neg low]
  have upper : s.val ≤ i.val := not_lt.mp high
  have lower : t.val ≤ j.val := not_lt.mp low
  obtain ⟨x, d, p, run, hx, hd, small, hp, ex, ed⟩ :=
    aligned a b pos (by omega) (by omega)
  obtain ⟨q, r, eqn, cell⟩ := nearest_spec x d hx hd small
  have full := cell.scale (by positivity : (0 : ℤ) < 2^p.val)
  rw [← ex, ← ed] at full
  have valid := full.fits unit
  unfold align at run
  simp only [lift, bind_tc_ok, run]
  change ∃ out, (do
    let (q,r) ← nearest x d
    if q < (-32768)#i128 then ok none
    else if q > 32767#i128 then ok none
    else ok (some (IScalar.cast .I16 q, IScalar.hcast .U64 r, p))) = ok out ∧ _
  rw [eqn, bind_tc_ok]
  change ∃ out, (if q < (-32768)#i128 then ok none
    else if q > 32767#i128 then ok none
    else ok (some (IScalar.cast .I16 q, IScalar.hcast .U64 r, p))) = ok out ∧ _
  by_cases lo : q.val < -32768
  · exact ⟨none, if_pos (show q < (-32768)#i128 from lo), fun h => lo.not_ge (valid.mpr h).1⟩
  rw [if_neg (show ¬q < (-32768)#i128 from lo)]
  by_cases hi : 32767 < q.val
  · exact ⟨none, if_pos (show q > 32767#i128 from hi), fun h => hi.not_ge (valid.mpr h).2⟩
  rw [if_neg (show ¬q > 32767#i128 from hi)]
  have fit : (IScalar.cast .I16 q).val = q.val :=
    IScalar.cast_inBounds_spec .I16 q (by
      rw [IScalar.min_IScalarTy_I16_eq, IScalar.max_IScalarTy_I16_eq, I16.min_eq, I16.max_eq]
      omega)
  have hr : 0 ≤ r.val := cell.error.symm ▸ abs_nonneg _
  have bound := cell.bound
  have vr := narrow r hr (by omega)
  refine ⟨_, rfl, valid.mp ⟨not_lt.mp lo, not_lt.mp hi⟩, by omega, hp, ?_⟩
  rw [fit, vr]
  exact full

end Mhd.CoupledRounding
