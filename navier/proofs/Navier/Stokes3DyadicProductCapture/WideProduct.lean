import Navier.Stokes3DyadicProductCapture.Funs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Aeneas Aeneas.Std Result WP

namespace NavierStokes3DyadicProductCapture

open cartesian.stokes3.certificate.dyadic

private abbrev β : Nat := 2 ^ 64
private abbrev ω : Nat := 2 ^ 128

private def limbMask : U128 := core.convert.num.FromU128U64.from core.num.U64.MAX

private theorem limbMask_val : limbMask.val = β - 1 := by
  rw [limbMask, core.convert.num.FromU128U64.from_val_eq]
  rfl

private theorem and_limbMask (x : U128) : (x &&& limbMask).val = x.val % β := by
  change (x.bv &&& limbMask.bv).toNat = x.val % β
  rw [BitVec.toNat_and]
  change x.val &&& limbMask.val = _
  rw [limbMask_val, Nat.and_two_pow_sub_one_eq_mod]

private theorem word_lt (x : U128) : x.val < ω := x.hBounds

private theorem upper_limb_lt (x : U128) : x.val / β < β := by
  have h := word_lt x
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < β)).2 h

private theorem mul_limb_le (x y : Nat) (hx : x < β) (hy : y < β) :
    x * y ≤ (β - 1) * (β - 1) := Nat.mul_le_mul (by omega) (by omega)

private theorem mul_limb_fits (x y : Nat) (hx : x < β) (hy : y < β) :
    x * y ≤ U128.max := (mul_limb_le x y hx hy).trans (by rw [U128.max_eq]; decide)

private theorem shr64 (x : U128) :
    ∃ y, (x >>> (64#i32)) = ok y ∧ y.val = x.val / β := by
  obtain ⟨y, call, val, _⟩ := spec_imp_exists
    (U128.ShiftRight_IScalar_spec x (64#i32) (by decide) (by decide))
  have amount : (64#i32).toNat = 64 := by decide
  exact ⟨y, call, by simpa only [amount, Nat.shiftRight_eq_div_pow] using val⟩

private theorem shl64 (x : U128) :
    ∃ y, (x <<< (64#i32)) = ok y ∧ y.val = x.val % β * β := by
  obtain ⟨y, call, val, _⟩ := spec_imp_exists
    (U128.ShiftLeft_IScalar_spec x (64#i32) (by decide) (by decide))
  have amount : (64#i32).toNat = 64 := by decide
  refine ⟨y, call, ?_⟩
  rw [val, amount, Nat.shiftLeft_eq, U128.size_eq]
  change (x.val * β) % (β * β) = _
  exact Nat.mul_mod_mul_right _ _ _

private theorem val_or (x y : U128) : (x ||| y).val = x.val ||| y.val :=
  BitVec.toNat_or _ _

private theorem overflow_equation (x y : U128) :
    let (r, c) := core.num.U128.overflowing_add x y
    r.val + c.toNat * ω = x.val + y.val := by
  have h := core.num.U128.overflowing_add_eq x y
  rcases call : core.num.U128.overflowing_add x y with ⟨r, c⟩
  rw [call] at h
  have sizeEq : UScalar.size .U128 = ω := by
    rw [UScalar.size_UScalarTyU128, U128.size_eq]
    rfl
  rw [sizeEq] at h
  change r.val + c.toNat * ω = x.val + y.val
  split at h
  · have hc : c = true := h.2
    rw [hc]
    simpa only [show true.toNat = 1 by rfl, Nat.one_mul] using h.1
  · have hc : c = false := h.2
    rw [hc]
    simpa only [show false.toNat = 0 by rfl, Nat.zero_mul, Nat.add_zero] using h.1

private theorem carry_as_word (c : Bool) :
    (core.convert.num.FromU128Bool.from c).val = c.toNat := by
  cases c <;> decide

private theorem carry_toNat_le (c : Bool) : c.toNat ≤ 1 := by
  cases c <;> decide

private theorem high_word_fits (r t u v q cut : Nat) (c : Bool)
    (rb : r ≤ (β - 1) * (β - 1)) (ub : u ≤ (β - 1) * (β - 1))
    (vb : v ≤ (β - 1) * (β - 1)) (qlt : q < β)
    (tval : t = cut / β) (tlt : t < β)
    (cv : cut + c.toNat * ω = u + q + v) :
    r + t + c.toNat * β ≤ U128.max := by
  cases c
  · change r + t + 0 * β ≤ U128.max
    rw [U128.max_eq]
    norm_num [β, U128.numBits] at rb tlt ⊢
    omega
  · change cut + 1 * ω = u + q + v at cv
    have cutlt : cut < (β - 1) * β := by
      norm_num [β, ω] at ub vb qlt cv ⊢
      omega
    have tlt' : t < β - 1 := tval ▸ (Nat.div_lt_iff_lt_mul (by decide : 0 < β)).2 cutlt
    change r + t + 1 * β ≤ U128.max
    rw [U128.max_eq]
    norm_num [β, U128.numBits] at rb tlt' ⊢
    omega

/-- The emitted two-limb product is exact for every pair of U128 words. -/
theorem wide_product_returns (a b : U128) :
    ∃ high low, wide_product a b = ok (high, low) ∧
      high.val * 2 ^ 128 + low.val = a.val * b.val := by
  let a₀ := a &&& limbMask
  let b₀ := b &&& limbMask
  have a₀val : a₀.val = a.val % β := and_limbMask a
  have b₀val : b₀.val = b.val % β := and_limbMask b
  obtain ⟨a₁, a₁call, a₁val⟩ := shr64 a
  obtain ⟨b₁, b₁call, b₁val⟩ := shr64 b
  have a₀lt : a₀.val < β := a₀val ▸ Nat.mod_lt _ (by decide)
  have b₀lt : b₀.val < β := b₀val ▸ Nat.mod_lt _ (by decide)
  have a₁lt : a₁.val < β := a₁val ▸ upper_limb_lt a
  have b₁lt : b₁.val < β := b₁val ▸ upper_limb_lt b
  have av : a₀.val + a₁.val * β = a.val := by
    rw [a₀val, a₁val, Nat.mul_comm]
    exact Nat.mod_add_div _ _
  have bv : b₀.val + b₁.val * β = b.val := by
    rw [b₀val, b₁val, Nat.mul_comm]
    exact Nat.mod_add_div _ _
  obtain ⟨l, lcall, lval⟩ := spec_imp_exists (U128.mul_spec (mul_limb_fits _ _ a₀lt b₀lt))
  obtain ⟨u, ucall, uval⟩ := spec_imp_exists (U128.mul_spec (mul_limb_fits _ _ a₀lt b₁lt))
  obtain ⟨q, qcall, qval⟩ := shr64 l
  have qlt : q.val < β := qval ▸ upper_limb_lt l
  have ub := mul_limb_le _ _ a₀lt b₁lt
  have crossFit : u.val + q.val ≤ U128.max := by
    rw [uval, U128.max_eq]
    norm_num [β, U128.numBits] at ub qlt ⊢
    omega
  obtain ⟨cross, ccall, cval⟩ := spec_imp_exists (U128.add_spec crossFit)
  obtain ⟨v, vcall, vval⟩ := spec_imp_exists (U128.mul_spec (mul_limb_fits _ _ a₁lt b₀lt))
  rcases cutCall : core.num.U128.overflowing_add cross v with ⟨cut, carry⟩
  have cv := overflow_equation cross v
  rw [cutCall] at cv
  change cut.val + carry.toNat * ω = cross.val + v.val at cv
  obtain ⟨r, rcall, rval⟩ := spec_imp_exists (U128.mul_spec (mul_limb_fits _ _ a₁lt b₁lt))
  obtain ⟨t, tcall, tval⟩ := shr64 cut
  have rb := mul_limb_le _ _ a₁lt b₁lt
  have vb := mul_limb_le _ _ a₁lt b₀lt
  have tlt : t.val < β := tval ▸ upper_limb_lt cut
  have tdecomp : cut.val % β + t.val * β = cut.val := by
    rw [tval, Nat.mul_comm]
    exact Nat.mod_add_div _ _
  have highFit : r.val + t.val ≤ U128.max := by
    rw [rval, U128.max_eq]
    norm_num [β, U128.numBits] at rb tlt ⊢
    omega
  obtain ⟨h, hcall, hval⟩ := spec_imp_exists (U128.add_spec highFit)
  let carryWord := core.convert.num.FromU128Bool.from carry
  obtain ⟨cw, cwcall, cwval⟩ := shl64 carryWord
  have cwvalue : cw.val = carry.toNat * β := by
    rw [cwval, carry_as_word, Nat.mod_eq_of_lt ((carry_toNat_le _).trans_lt (by decide))]
  have finalFit : h.val + cw.val ≤ U128.max := by
    rw [hval, cwvalue]
    have ru : r.val ≤ (β - 1) * (β - 1) := rval ▸ rb
    have uu : u.val ≤ (β - 1) * (β - 1) := uval ▸ ub
    have vu : v.val ≤ (β - 1) * (β - 1) := vval ▸ vb
    exact high_word_fits _ _ _ _ _ _ _ ru uu vu qlt tval tlt (cval ▸ cv)
  obtain ⟨hi, hicall, hival⟩ := spec_imp_exists (U128.add_spec finalFit)
  obtain ⟨s, scall, sval⟩ := shl64 cut
  let lo : U128 := s ||| (l &&& limbMask)
  have loval : lo.val = cut.val % β * β + l.val % β := by
    dsimp only [lo]
    rw [val_or, and_limbMask, sval]
    rw [Nat.mul_comm (cut.val % β) β]
    exact (Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt l.val (by decide : 0 < β)) _).symm
  refine ⟨hi, lo, ?_, ?_⟩
  · have maskEq : core.convert.num.FromU128U64.from core.num.U64.MAX = limbMask := rfl
    have a₀eq : a &&& limbMask = a₀ := rfl
    have b₀eq : b &&& limbMask = b₀ := rfl
    have carryEq : core.convert.num.FromU128Bool.from carry = carryWord := rfl
    simp only [wide_product, lift, bind_tc_ok, maskEq, a₀eq, b₀eq, a₁call, b₁call,
      lcall, ucall, qcall, ccall, vcall, cutCall, rcall]
    show (do
      let t' ← cut >>> (64#i32)
      let h' ← r + t'
      let cw' ← carryWord <<< (64#i32)
      let hi' ← h' + cw'
      let s' ← cut <<< (64#i32)
      ok (hi', s' ||| (l &&& limbMask))) = _
    simp only [bind_tc_ok, tcall, hcall, cwcall, hicall, scall, lo]
  · have ldecomp : l.val % β + q.val * β = l.val := by
      rw [qval, Nat.mul_comm]
      exact Nat.mod_add_div _ _
    calc
      hi.val * ω + lo.val
          = r.val * ω + (cut.val + carry.toNat * ω) * β + l.val % β := by
              rw [hival, hval, cwvalue, loval]
              conv_rhs => rw [← tdecomp]
              change (_ + _ + _) * (β * β) + (_ * β + _) = _
              ring
      _ = r.val * ω + (u.val + v.val) * β + l.val := by
            rw [cv, cval]
            conv_rhs => rw [← ldecomp]
            ring
      _ = a.val * b.val := by
            rw [lval, uval, vval, rval, ← av, ← bv]
            change _ * (β * β) + _ + _ = _
            ring

/-- info: 'NavierStokes3DyadicProductCapture.wide_product_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wide_product_returns

end NavierStokes3DyadicProductCapture
