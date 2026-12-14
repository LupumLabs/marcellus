import Navier.ProbeImpedance.Words
import Navier.ProbeImpedanceSource.Funs

/-! Successful executions of the captured signed arithmetic. -/

namespace Navier.ProbeImpedance

open LocalVelocity Aeneas Aeneas.Std Result WP
open NavierProbeImpedanceSource.local_velocity.impedance_words
open NavierProbeImpedanceSource.local_velocity_interval

private theorem bind_success {α β : Type} {step : Result α} {next : α → Result β} {out : β}
    (called : (do let a ← step; next a) = ok out) :
    ∃ a, step = ok a ∧ next a = ok out := by
  cases step <;> simp_all

private theorem checked_add_value {x y z : I128} (called : I128.checked_add x y = some z) :
    z.val = x.val + y.val := by
  change core.num.checked_add_IScalar x y = some z at called
  have spec := I128.checked_add_bv_spec x y
  rw [called] at spec
  exact spec.2.2.1

private theorem checked_sub_value {x y z : I128} (called : I128.checked_sub x y = some z) :
    z.val = x.val - y.val := by
  change core.num.checked_sub_IScalar x y = some z at called
  have spec := I128.checked_sub_bv_spec x y
  rw [called] at spec
  exact spec.2.2.1

private theorem checked_mul_value {x y z : I128} (called : I128.checked_mul x y = some z) :
    z.val = x.val * y.val := by
  change core.num.checked_mul_IScalar x y = some z at called
  have spec := I128.checked_mul_bv_spec x y
  rw [called] at spec
  exact spec.2.2.1

private theorem signed_mul_value {x y z : I128} (called : x * y = ok z) :
    z.val = x.val * y.val := by
  change IScalar.mul x y = ok z at called
  have spec := IScalar.mul_equiv x y
  rw [called] at spec
  exact spec.2.2.1

private theorem signed_sub_value {x y z : I128} (called : x - y = ok z) :
    z.val = x.val - y.val := by
  have spec := IScalar.sub_equiv x y
  rw [called] at spec
  exact spec.2.1

private theorem unsigned_mul_value {x y z : U128} (called : x * y = ok z) :
    z.val = x.val * y.val := by
  change UScalar.mul x y = ok z at called
  have spec := UScalar.mul_equiv x y
  rw [called] at spec
  exact spec.2.1

private theorem unsigned_sub_value {x y z : U128} (called : x - y = ok z) :
    z.val = x.val - y.val := by
  have spec := UScalar.sub_equiv x y
  rw [called] at spec
  have sum := spec.2.1
  omega

private theorem unsigned_add_value {x y z : U128} (called : x + y = ok z) :
    z.val = x.val + y.val := by
  have spec := UScalar.add_equiv x y
  rw [called] at spec
  exact spec.2.1

theorem accumulate_current_balance_accepted (balance : I128) (current : I64) (head : Bool)
    (out : I128) (called : accumulate_current_balance balance current head = ok (some out)) :
    out.val = balance.val + if head then current.val else -current.val := by
  cases head
  · simp only [accumulate_current_balance, Bool.false_eq_true, if_false, lift, bind_tc_ok,
      Result.ok.injEq] at called
    simp only [checked_sub_value called, core.convert.num.FromI128I64.from_val_eq,
      Bool.false_eq_true, if_false, sub_eq_add_neg]
  · simp only [accumulate_current_balance, if_true, lift, bind_tc_ok, Result.ok.injEq] at called
    simp only [checked_add_value called, core.convert.num.FromI128I64.from_val_eq, if_true]

/-- Each successful update includes the signed cross term with the same resistance as
both diagonal terms. -/
theorem accumulate_current_gram_accepted (gram out : ImpedanceGramWords) (left right : I64) (ground : Bool)
    (called : accumulate_current_gram gram left right ground = ok (some out)) :
    let resistance : ℤ := if ground then 1 else 2
    out.lower.val = gram.lower.val + resistance * (left.val * left.val) ∧
    out.cross.val = gram.cross.val + resistance * (left.val * right.val) ∧
    out.upper.val = gram.upper.val + resistance * (right.val * right.val) := by
  let resistance := if ground then 1#i128 else 2#i128
  have pureResistance : (if ground then ok 1#i128 else ok 2#i128) = ok resistance := by cases ground <;> rfl
  have valResistance : resistance.val = if ground then 1 else 2 := by cases ground <;> rfl
  simp only [accumulate_current_gram, lift, bind_tc_ok, pureResistance] at called
  obtain ⟨ll, leftSquare, called⟩ := bind_success called
  obtain ⟨lr, product, called⟩ := bind_success called
  obtain ⟨rr, rightSquare, called⟩ := bind_success called
  rcases leftTerm : I128.checked_mul ll resistance with _ | lt
  · simp [leftTerm] at called
  simp only [leftTerm] at called
  rcases crossTerm : I128.checked_mul lr resistance with _ | ct
  · simp [crossTerm] at called
  simp only [crossTerm] at called
  rcases rightTerm : I128.checked_mul rr resistance with _ | rt
  · simp [rightTerm] at called
  simp only [rightTerm] at called
  rcases leftSum : I128.checked_add gram.lower lt with _ | l
  · simp [leftSum] at called
  simp only [leftSum] at called
  rcases crossSum : I128.checked_add gram.cross ct with _ | c
  · simp [crossSum] at called
  simp only [crossSum] at called
  rcases rightSum : I128.checked_add gram.upper rt with _ | r
  · simp [rightSum] at called
  simp only [rightSum] at called
  have result : out = ⟨l, c, r⟩ := (Option.some.inj (Result.ok.inj called)).symm
  subst out
  dsimp only
  simp only [checked_add_value leftSum, checked_add_value crossSum, checked_add_value rightSum,
    checked_mul_value leftTerm, checked_mul_value crossTerm, checked_mul_value rightTerm,
    signed_mul_value leftSquare, signed_mul_value product, signed_mul_value rightSquare,
    core.convert.num.FromI128I64.from_val_eq, valResistance, mul_comm, and_self]

private theorem source_scale : LOCAL_VELOCITY_SCALE.val = scale := by
  unfold LOCAL_VELOCITY_SCALE scale
  rfl

private theorem u32_cast_value (x : U32) : (UScalar.hcast .I128 x).val = (x.val : ℤ) := by
  have fits : (x.val : ℤ) ≤ IScalar.max .I128 := by
    have bound := x.hmax
    change x.val < 2 ^ 32 at bound
    rw [IScalar.max_IScalarTy_I128_eq, I128.max_eq]
    omega
  simpa only [lift, spec_ok] using UScalar.hcast_inBounds_spec .I128 x fits

private theorem i128_cast_value (x : I128) (nonneg : 0 ≤ x.val) :
    ((IScalar.hcast .U128 x).val : ℤ) = x.val := by
  have fits : x.val ≤ UScalar.max .U128 := by
    have bound := x.hmax
    change x.val < (2 : ℤ) ^ 127 at bound
    rw [UScalar.max_UScalarTy_U128_eq, U128.max_eq]
    omega
  simpa only [lift, spec_ok] using IScalar.hcast_inBounds_spec .U128 x ⟨nonneg, fits⟩

private theorem nat_ceil_upper (n d : ℕ) (denom : 0 < d) :
    n ≤ (1 + (n - 1) / d) * d := by
  have rem := Nat.mod_lt (n - 1) denom
  have eq := Nat.mod_add_div (n - 1) d
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((n - 1) / d)]
  omega

/-- Acceptance computes the full signed numerator and rounds its scale division
outward, including the exactly zero case. -/
theorem interpolate_goal_energy_accepted (gram : ImpedanceGramWords) (fraction : U32) (out : U128)
    (called : interpolate_goal_energy gram fraction = ok (some out)) :
    fraction.val ≤ scale ∧
      0 ≤ interpolationNumerator fraction.val gram.lower.val gram.cross.val gram.upper.val ∧
      interpolationNumerator fraction.val gram.lower.val gram.cross.val gram.upper.val ≤
        (out.val : ℤ) * (scale : ℤ) ^ 2 := by
  simp only [interpolate_goal_energy, lift, bind_tc_ok] at called
  set upper := UScalar.hcast .I128 fraction
  set limit := UScalar.hcast .I128 LOCAL_VELOCITY_SCALE
  have upperVal : upper.val = (fraction.val : ℤ) := u32_cast_value _
  have limitVal : limit.val = (scale : ℤ) := by rw [u32_cast_value, source_scale]
  by_cases exceeds : upper > limit
  · simp [exceeds] at called
  rw [if_neg exceeds] at called
  have fractionFits : fraction.val ≤ scale := by
    have lt := not_lt.mp exceeds
    rw [IScalar.le_equiv, upperVal, limitVal] at lt
    exact_mod_cast lt
  obtain ⟨_, lowerCall, called⟩ := bind_success called
  obtain ⟨ll, lowerSquare, called⟩ := bind_success called
  obtain ⟨_, doubleLower, called⟩ := bind_success called
  obtain ⟨lr, crossProduct, called⟩ := bind_success called
  obtain ⟨rr, upperSquare, called⟩ := bind_success called
  rcases leftTerm : I128.checked_mul gram.lower ll with _ | lt
  · simp [leftTerm] at called
  simp only [leftTerm] at called
  rcases crossTerm : I128.checked_mul gram.cross lr with _ | ct
  · simp [crossTerm] at called
  simp only [crossTerm] at called
  rcases rightTerm : I128.checked_mul gram.upper rr with _ | rt
  · simp [rightTerm] at called
  simp only [rightTerm] at called
  rcases partialSum : I128.checked_add lt ct with _ | partialWord
  · simp [partialSum] at called
  simp only [partialSum] at called
  rcases finalSum : I128.checked_add partialWord rt with _ | numerator
  · simp [finalSum] at called
  simp only [finalSum] at called
  have numeratorVal : numerator.val =
      interpolationNumerator fraction.val gram.lower.val gram.cross.val gram.upper.val := by
    rw [checked_add_value finalSum, checked_add_value partialSum, checked_mul_value leftTerm,
      checked_mul_value crossTerm, checked_mul_value rightTerm, signed_mul_value lowerSquare,
      signed_mul_value crossProduct, signed_mul_value doubleLower, signed_mul_value upperSquare,
      signed_sub_value lowerCall, upperVal, limitVal, interpolationNumerator]
    change _ + gram.cross.val * (2 * _ * _) + _ = _
    ring
  rw [← numeratorVal]
  by_cases nonneg : numerator ≥ 0#i128
  · rw [if_pos nonneg] at called
    have nnonneg : 0 ≤ numerator.val := (IScalar.le_equiv _ _).mp nonneg
    refine ⟨fractionFits, nnonneg, ?_⟩
    set n := IScalar.hcast .U128 numerator
    have nVal : (n.val : ℤ) = numerator.val := i128_cast_value numerator nnonneg
    obtain ⟨denom, denomCall, called⟩ := bind_success called
    have denomVal : denom.val = scale ^ 2 := by
      rw [unsigned_mul_value denomCall, U32.cast_U128_val_eq, source_scale, pow_two]
    by_cases zero : n = 0#u128
    · rw [if_pos zero] at called
      rw [← nVal, zero, ← Option.some.inj (Result.ok.inj called)]
      norm_num [scale]
    · rw [if_neg zero] at called
      obtain ⟨lessOne, subOne, called⟩ := bind_success called
      have denomPos : 0 < denom.val := by rw [denomVal]; norm_num [scale]
      obtain ⟨quotient, division, quotientVal⟩ := UScalar.div_spec lessOne denomPos.ne'
      rw [division, bind_tc_ok] at called
      obtain ⟨rounded, addOne, called⟩ := bind_success called
      have roundedEq : out = rounded := (Option.some.inj (Result.ok.inj called)).symm
      have h : n.val ≤ out.val * scale ^ 2 := by
        rw [roundedEq, unsigned_add_value addOne, quotientVal, unsigned_sub_value subOne, denomVal]
        exact nat_ceil_upper n.val (scale ^ 2) (by norm_num [scale])
      rw [← nVal]
      exact_mod_cast h
  · simp [nonneg] at called

end Navier.ProbeImpedance
