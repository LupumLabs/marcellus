import Navier.Stokes3NormalHeatDecayCapture.Funs

open Aeneas Aeneas.Std Result WP
open NavierStokes3NormalHeatDecayCapture.cartesian.stokes3.certificate.observation.row

namespace NavierStokes3NormalHeatDecayCapture

private abbrev one : I128 := 281474976710656#i128

private theorem mul_right_zero (x : I128) : (x * 0#i128) = ok 0#i128 := by
  obtain ⟨value, call, eval⟩ := spec_imp_exists
    (IScalar.mul_spec (x := x) (y := 0#i128) (by scalar_tac) (by scalar_tac))
  have exact_zero : value = 0#i128 := IScalar.eq_of_val_eq (by simpa using eval)
  simpa only [exact_zero] using call

private theorem bin_word_bound (x : Usize) : x.val < 18446744073709551616 := by
  have bound := x.hmax
  cases h : System.Platform.numBits_eq with
  | inl h32 =>
    simp only [UScalarTy.Usize_numBits_eq, h32] at bound
    omega
  | inr h64 =>
    simp only [UScalarTy.Usize_numBits_eq, h64] at bound
    omega

private theorem loop_zero :
    kernel.decay_fixed_loop 0#i128 one one 1#i128 = ok one := by
  unfold kernel.decay_fixed_loop
  have spec : loop (fun (t, s, k) => kernel.decay_fixed_loop.body 0#i128 t s k)
      (one, one, 1#i128) ⦃ out => out = one ⦄ := by
    apply loop.spec_decr_nat
      (measure := fun state : I128 × I128 × I128 => (25 - state.2.2.val).toNat)
      (inv := fun state => state.2.1 = one ∧ 1 ≤ state.2.2.val ∧ state.2.2.val ≤ 25)
    · rintro ⟨term, sum, k⟩ ⟨rfl, kLower, kUpper⟩
      change 1 ≤ k.val at kLower
      change k.val ≤ 25 at kUpper
      by_cases next : k ≤ 24#i128
      · have kMax : k.val ≤ 24 := next
        have cast_bounds : 0 ≤ k.val ∧ k.val ≤ UScalar.max .U64 := by
          rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq]
          omega
        obtain ⟨divisor, cast_call, cast_value⟩ :=
          spec_imp_exists (IScalar.hcast_inBounds_spec .U64 k cast_bounds)
        have positive : divisor.val ≠ 0 := by omega
        obtain ⟨quotient, div_call, div_value⟩ :=
          spec_imp_exists (U64.div_spec 0#u64 positive)
        have quotient_zero : quotient = 0#u64 := UScalar.eq_of_val_eq (by simpa using div_value)
        have divisor_eq : IScalar.hcast .U64 k = divisor := by
          exact Result.ok.inj cast_call
        have division : (0#u64 / IScalar.hcast .U64 k) = ok 0#u64 := by
          rw [divisor_eq, div_call, quotient_zero]
        have addMin : I128.min ≤ k.val + (1#i128).val := by
          rw [I128.min_eq]
          change -170141183460469231731687303715884105728 ≤ k.val + 1
          omega
        have addMax : k.val + (1#i128).val ≤ I128.max := by
          rw [I128.max_eq]
          change k.val + 1 ≤ 170141183460469231731687303715884105727
          omega
        obtain ⟨kNext, add_call, add_value⟩ := spec_imp_exists
          (I128.add_spec (x := k) (y := 1#i128) addMin addMax)
        have shift : (0#i128 >>> kernel.FRACTION) = ok 0#i128 := by
          unfold kernel.FRACTION
          rfl
        have cast_zero : IScalar.hcast .U64 0#i128 = 0#u64 := rfl
        have from_zero : UScalar.hcast .I128 0#u64 = 0#i128 := rfl
        have sum_zero : (one + 0#i128) = ok one := rfl
        simp only [kernel.decay_fixed_loop.body, kernel.WEIGHT_ORDER, if_pos next,
          mul_right_zero, bind_tc_ok, shift, cast_zero, lift, division, from_zero,
          sum_zero, add_call, spec_ok]
        change kNext.val = k.val + 1 at add_value
        exact ⟨⟨True.intro, by omega, by omega⟩, by omega⟩
      · simp only [kernel.decay_fixed_loop.body, kernel.WEIGHT_ORDER, if_neg next, spec_ok]
    · decide
  obtain ⟨out, call, eq⟩ := spec_imp_exists spec
  simpa only [eq] using call

private theorem decay_fixed_zero : kernel.decay_fixed 0#i128 = ok one := by
  have hOne : kernel.ONE = ok one := by
    unfold kernel.ONE kernel.FRACTION
    rfl
  have reach : kernel.WEIGHT_REACH = ok 2251799813685248#i128 := by
    unfold kernel.WEIGHT_REACH
    rw [hOne]
    rfl
  have least : kernel.least 0#i128 2251799813685248#i128 = ok 0#i128 := rfl
  have product : (one * one) = ok 79228162514264337593543950336#i128 := rfl
  have division : kernel.ceil_div 79228162514264337593543950336#i128 one = ok one := by
    let square := 79228162514264337593543950336#i128
    obtain ⟨quotient, divCall, divValue⟩ :=
      IScalar.div_spec (x := square) (y := one) (by scalar_tac) (by scalar_tac)
    obtain ⟨rest, remCall, remValue⟩ := spec_imp_exists
      (IScalar.rem_spec square (y := one) (by scalar_tac))
    have quotientEq : quotient = one := by
      apply IScalar.eq_of_val_eq
      rw [divValue]
      change (79228162514264337593543950336 : Int).tdiv 281474976710656 = 281474976710656
      decide
    have restEq : rest = 0#i128 := by
      apply IScalar.eq_of_val_eq
      rw [remValue]
      change (79228162514264337593543950336 : Int).tmod 281474976710656 = 0
      decide
    unfold kernel.ceil_div
    rw [divCall, bind_tc_ok, remCall, bind_tc_ok, quotientEq, restEq]
    rfl
  simp only [kernel.decay_fixed, reach, bind_tc_ok, least, hOne, loop_zero, product, division]

private theorem ceil_square_one : kernel.ceil_shift 79228162514264337593543950336#i128 = ok one := by
  unfold kernel.ceil_shift kernel.FRACTION
  rfl

/-- The emitted kernel returns Q48 one at zero lag for every machine bin. -/
theorem bin_decay_zero_lag (bin : Usize) :
    kernel.bin_decay 0#i128 bin = ok one := by
  have bBound := bin_word_bound bin
  have castBound : (bin.val : Int) ≤ IScalar.max .I128 := by
    rw [IScalar.max_IScalarTy_I128_eq, I128.max_eq]
    omega
  obtain ⟨i, cast_call, cast_value⟩ :=
    spec_imp_exists (UScalar.hcast_inBounds_spec .I128 bin castBound)
  have mulBound : i.val * (4#i128).val ≤ I128.max := by
    rw [I128.max_eq]
    have hFour : (4#i128).val = 4 := rfl
    rw [hFour, cast_value]
    omega
  obtain ⟨q, mul_call, _⟩ := spec_imp_exists
    (I128.mul_spec (x := i) (y := 4#i128) (by scalar_tac) mulBound)
  have product : (0#i128 * q) = ok 0#i128 := by
    obtain ⟨value, call, eval⟩ := spec_imp_exists
      (IScalar.mul_spec (x := 0#i128) (y := q) (by scalar_tac) (by scalar_tac))
    have exact_zero : value = 0#i128 := IScalar.eq_of_val_eq (by simpa using eval)
    simpa only [exact_zero] using call
  have div_zero : (0#i128 / 4#i128) = ok 0#i128 := by
    obtain ⟨value, call, eval⟩ := IScalar.div_spec (x := 0#i128) (y := 4#i128)
      (by scalar_tac) (by scalar_tac)
    have exact_zero : value = 0#i128 := IScalar.eq_of_val_eq (by simpa using eval)
    simpa only [exact_zero] using call
  have square : (one * one) = ok 79228162514264337593543950336#i128 := rfl
  simp only [kernel.bin_decay, kernel.HeatRows.WIDTH, cast_call, bind_tc_ok, mul_call,
    product, div_zero, decay_fixed_zero, square, ceil_square_one]

/-- The zero bin returns Q48 one for every machine lag word. -/
theorem bin_decay_zero_bin (lag : I128) :
    kernel.bin_decay lag 0#usize = ok one := by
  have cast_zero : UScalar.hcast .I128 0#usize = 0#i128 := by
    apply IScalar.eq_of_val_eq
    simp
  have product_zero : (0#i128 * 4#i128) = ok 0#i128 := rfl
  rw [kernel.bin_decay, cast_zero, lift, bind_tc_ok, kernel.HeatRows.WIDTH, product_zero,
    bind_tc_ok, mul_right_zero]
  have zero_case := bin_decay_zero_lag 0#usize
  simpa only [kernel.bin_decay, cast_zero, lift, bind_tc_ok, kernel.HeatRows.WIDTH,
    product_zero, mul_right_zero] using zero_case

end NavierStokes3NormalHeatDecayCapture

/-- info: 'NavierStokes3NormalHeatDecayCapture.cartesian.stokes3.certificate.observation.row.kernel.bin_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3NormalHeatDecayCapture.cartesian.stokes3.certificate.observation.row.kernel.bin_decay

/-- info: 'NavierStokes3NormalHeatDecayCapture.bin_decay_zero_lag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3NormalHeatDecayCapture.bin_decay_zero_lag

/-- info: 'NavierStokes3NormalHeatDecayCapture.bin_decay_zero_bin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3NormalHeatDecayCapture.bin_decay_zero_bin
