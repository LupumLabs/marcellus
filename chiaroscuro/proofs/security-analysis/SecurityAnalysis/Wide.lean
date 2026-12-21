import SecurityAnalysis.Generated.Funs

namespace SecurityAnalysis

open Aeneas Aeneas.Std Result ControlFlow
open Generated Generated.wide

private theorem radix64_val : (RADIX_64 : Std.U128).val = 2 ^ 64 := by
  unfold RADIX_64
  norm_num

private theorem i128_max_u128_val : (I128_MAX_U128 : Std.U128).val = 2 ^ 127 - 1 := by
  unfold I128_MAX_U128
  norm_num

private theorem i128_min_abs_u128_val : (I128_MIN_ABS_U128 : Std.U128).val = 2 ^ 127 := by
  unfold I128_MIN_ABS_U128
  norm_num

private theorem i128_min_val : (core.num.I128.MIN : Std.I128).val = -(2 ^ 127 : Int) := by
  simp [core.num.I128.MIN, I128.rMin]

private theorem u128_max_val : U128.max = 2 ^ 128 - 1 := by
  scalar_tac

private theorem hcast_u128_i128_val (x : Std.U128) (hx : x.val < 2 ^ 127) :
    (UScalar.hcast .I128 x).val = (x.val : Int) := by
  rw [UScalar.hcast_val_eq]
  simp only [IScalarTy.numBits]
  rw [Int.bmod]
  have h1 : ((x.val : Int) % ((2 ^ 128 : Nat) : Int)) = (x.val : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1]
  split_ifs <;> omega

private theorem hcast_i128_u128_val (x : Std.I128) (hx : 0 ≤ x.val) :
    ((IScalar.hcast .U128 x).val : Int) = x.val := by
  rw [IScalar.hcast_val_eq]
  simp only [UScalarTy.numBits]
  have hlt : x.val < (2 ^ 128 : Int) := by scalar_tac
  rw [Int.emod_eq_of_lt hx hlt]
  omega

/-- Pure algebraic limb identity for 256-bit multiplication, decoupled from
    concrete `2^64` literals so `ring` closes it instantaneously. -/
private theorem mul_limbs_algebra (R a_hi a_lo b_hi b_lo
    ll_c ll_r lh_c lh_r hl_c hl_r hh mid_c mid_r : Nat)
    (hll : a_lo * b_lo = ll_c * R + ll_r)
    (hlh : a_lo * b_hi = lh_c * R + lh_r)
    (hhl : a_hi * b_lo = hl_c * R + hl_r)
    (hmid : ll_c + lh_r + hl_r = mid_c * R + mid_r)
    (hhh : a_hi * b_hi = hh) :
    (hh + lh_c + hl_c + mid_c) * (R * R) + (mid_r * R + ll_r) =
      (a_hi * R + a_lo) * (b_hi * R + b_lo) := by
  have h1 : (a_hi * R + a_lo) * (b_hi * R + b_lo) =
      (a_hi * b_hi) * (R * R) + (a_lo * b_hi + a_hi * b_lo) * R + a_lo * b_lo := by ring
  rw [h1, hhh, hlh, hhl, hll]
  have h2 :
      hh * (R * R) + (lh_c * R + lh_r + (hl_c * R + hl_r)) * R + (ll_c * R + ll_r) =
      (hh + lh_c + hl_c) * (R * R) + (ll_c + lh_r + hl_r) * R + ll_r := by ring
  rw [h2, hmid]
  ring

/-- `mul_u128_wide` is total and computes the exact 256-bit product `a * b`. -/
@[step]
theorem mul_u128_wide_spec (a b : Std.U128) :
    mul_u128_wide a b ⦃ res => res.hi.val * 2 ^ 128 + res.lo.val = a.val * b.val ⦄ := by
  unfold mul_u128_wide
  have hrad : (RADIX_64 : Std.U128).val = 2 ^ 64 := radix64_val
  have ha_bound : a.val < 2 ^ 128 := by scalar_tac
  have hb_bound : b.val < 2 ^ 128 := by scalar_tac
  step as ⟨a_lo, ha_lo⟩
  step as ⟨a_hi, ha_hi⟩
  step as ⟨b_lo, hb_lo⟩
  step as ⟨b_hi, hb_hi⟩
  rw [hrad] at ha_lo ha_hi hb_lo hb_hi
  have ha_lo_lt : a_lo.val < 2 ^ 64 := by omega
  have ha_hi_lt : a_hi.val < 2 ^ 64 := by omega
  have hb_lo_lt : b_lo.val < 2 ^ 64 := by omega
  have hb_hi_lt : b_hi.val < 2 ^ 64 := by omega
  have hmul_bound : ∀ x y : Nat, x < 2 ^ 64 → y < 2 ^ 64 → x * y ≤ U128.max := by
    intro x y hx hy
    rw [u128_max_val]
    have hxy : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hconst : (2 ^ 64 - 1) * (2 ^ 64 - 1) ≤ 2 ^ 128 - 1 := by norm_num
    omega
  step as ⟨low_low, hll⟩
  step as ⟨low_high, hlh⟩
  step as ⟨high_low, hhl⟩
  step as ⟨high_high, hhh⟩
  step as ⟨low_low_rem, hllr⟩
  step as ⟨low_low_carry, hllc⟩
  step as ⟨low_high_rem, hlhr⟩
  step as ⟨low_high_carry, hlhc⟩
  step as ⟨high_low_rem, hhlr⟩
  step as ⟨high_low_carry, hhlc⟩
  rw [hrad] at hllr hllc hlhr hlhc hhlr hhlc
  have hll_bound : low_low.val < 2 ^ 128 := by scalar_tac
  have hlh_bound : low_high.val < 2 ^ 128 := by scalar_tac
  have hhl_bound : high_low.val < 2 ^ 128 := by scalar_tac
  have hllc_lt : low_low_carry.val < 2 ^ 64 := by omega
  have hlhr_lt : low_high_rem.val < 2 ^ 64 := by omega
  have hhlr_lt : high_low_rem.val < 2 ^ 64 := by omega
  have hlhc_lt : low_high_carry.val < 2 ^ 64 := by omega
  have hhlc_lt : high_low_carry.val < 2 ^ 64 := by omega
  have hllr_lt : low_low_rem.val < 2 ^ 64 := by omega
  step as ⟨i, hi_eq⟩
  step as ⟨mid_sum, hmid⟩
  step as ⟨mid_lo, hmid_lo⟩
  step as ⟨mid_carry, hmid_carry⟩
  rw [hrad] at hmid_lo hmid_carry
  have hmid_lo_lt : mid_lo.val < 2 ^ 64 := by omega
  have hmid_carry_le : mid_carry.val ≤ 2 := by omega
  have hhh_le : high_high.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := by
    rw [hhh]; exact Nat.mul_le_mul (by omega) (by omega)
  have hi1_bound : mid_lo.val * RADIX_64.val ≤ U128.max := by
    rw [hrad, u128_max_val]
    have h1 : mid_lo.val * 2 ^ 64 ≤ (2 ^ 64 - 1) * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
    have h2 : (2 ^ 64 - 1) * 2 ^ 64 ≤ 2 ^ 128 - 1 := by norm_num
    exact le_trans h1 h2
  step as ⟨i1, hi1⟩
  rw [hrad] at hi1
  have hlo_bound : i1.val + low_low_rem.val ≤ U128.max := by
    rw [hi1, u128_max_val]
    have h1 : mid_lo.val * 2 ^ 64 ≤ (2 ^ 64 - 1) * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
    have h2 : (2 ^ 64 - 1) * 2 ^ 64 + (2 ^ 64 - 1) ≤ 2 ^ 128 - 1 := by norm_num
    exact le_trans (Nat.add_le_add h1 (by omega)) h2
  step as ⟨lo, hlo⟩
  have hhi_bound : high_high.val + low_high_carry.val + high_low_carry.val + mid_carry.val ≤
      U128.max := by
    rw [u128_max_val]
    have hlh_le : low_high.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := by
      rw [hlh]; exact Nat.mul_le_mul (by omega) (by omega)
    have hhl_le : high_low.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := by
      rw [hhl]; exact Nat.mul_le_mul (by omega) (by omega)
    have hcarry_bound : (2 ^ 64 - 1) * (2 ^ 64 - 1) < (2 ^ 64 - 1) * 2 ^ 64 := by norm_num
    have hlhc_le : low_high_carry.val ≤ 2 ^ 64 - 2 := by
      rw [hlhc]; omega
    have hhlc_le : high_low_carry.val ≤ 2 ^ 64 - 2 := by
      rw [hhlc]; omega
    have hconst : (2 ^ 64 - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 2) + (2 ^ 64 - 2) + 2 ≤ 2 ^ 128 - 1 := by
      norm_num
    have hsum : high_high.val + low_high_carry.val + high_low_carry.val + mid_carry.val ≤
        (2 ^ 64 - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 2) + (2 ^ 64 - 2) + 2 := by
      omega
    exact le_trans hsum hconst
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨hi, hhi⟩
  have ha_split : a.val = a_hi.val * 2 ^ 64 + a_lo.val := by omega
  have hb_split : b.val = b_hi.val * 2 ^ 64 + b_lo.val := by omega
  have hll_split : a_lo.val * b_lo.val = low_low_carry.val * 2 ^ 64 + low_low_rem.val := by omega
  have hlh_split : a_lo.val * b_hi.val = low_high_carry.val * 2 ^ 64 + low_high_rem.val := by omega
  have hhl_split : a_hi.val * b_lo.val = high_low_carry.val * 2 ^ 64 + high_low_rem.val := by omega
  have hmid_split : low_low_carry.val + low_high_rem.val + high_low_rem.val =
      mid_carry.val * 2 ^ 64 + mid_lo.val := by omega
  have hpow : (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 := by norm_num
  rw [hhi, hi3, hi2, hlo, hi1, hpow, ha_split, hb_split]
  exact mul_limbs_algebra (2 ^ 64) a_hi.val a_lo.val b_hi.val b_lo.val
    low_low_carry.val low_low_rem.val low_high_carry.val low_high_rem.val
    high_low_carry.val high_low_rem.val high_high.val mid_carry.val mid_lo.val
    hll_split hlh_split hhl_split hmid_split hhh.symm

/-- `cmp_u256` is total and agrees with the exact 256-bit integer order. -/
@[step]
theorem cmp_u256_spec (lhs rhs : U256) :
    cmp_u256 lhs rhs ⦃ ord =>
      (ord = .Less ↔ lhs.hi.val * 2 ^ 128 + lhs.lo.val < rhs.hi.val * 2 ^ 128 + rhs.lo.val) ∧
      (ord = .Equal ↔ lhs.hi.val * 2 ^ 128 + lhs.lo.val = rhs.hi.val * 2 ^ 128 + rhs.lo.val) ∧
      (ord = .Greater ↔ lhs.hi.val * 2 ^ 128 + lhs.lo.val > rhs.hi.val * 2 ^ 128 + rhs.lo.val) ⦄ := by
  unfold cmp_u256
  have h1 : lhs.lo.val < 2 ^ 128 := by scalar_tac
  have h2 : rhs.lo.val < 2 ^ 128 := by scalar_tac
  split_ifs with hlt_hi hgt_hi hlt_lo hgt_lo
  · simp only [WP.spec_ok, reduceCtorEq, true_iff, false_iff]
    have : lhs.hi.val < rhs.hi.val := by scalar_tac
    refine ⟨by omega, by omega, by omega⟩
  · simp only [WP.spec_ok, reduceCtorEq, true_iff, false_iff]
    have : lhs.hi.val > rhs.hi.val := by scalar_tac
    refine ⟨by omega, by omega, by omega⟩
  · simp only [WP.spec_ok, reduceCtorEq, true_iff, false_iff]
    have hhi : lhs.hi.val = rhs.hi.val := by scalar_tac
    have hlo : lhs.lo.val < rhs.lo.val := by scalar_tac
    refine ⟨by omega, by omega, by omega⟩
  · simp only [WP.spec_ok, reduceCtorEq, true_iff, false_iff]
    have hhi : lhs.hi.val = rhs.hi.val := by scalar_tac
    have hlo : lhs.lo.val > rhs.lo.val := by scalar_tac
    refine ⟨by omega, by omega, by omega⟩
  · simp only [WP.spec_ok, reduceCtorEq, true_iff, false_iff]
    have hhi : lhs.hi.val = rhs.hi.val := by scalar_tac
    have hlo : lhs.lo.val = rhs.lo.val := by scalar_tac
    refine ⟨by omega, by omega, by omega⟩

/-- `cmp_u128_ratio` is total and compares exact cross-products without overflow. -/
@[step]
theorem cmp_u128_ratio_spec (lhs_num lhs_den rhs_num rhs_den : Std.U128) :
    cmp_u128_ratio lhs_num lhs_den rhs_num rhs_den ⦃ ord =>
      (ord = .Less ↔ lhs_num.val * rhs_den.val < rhs_num.val * lhs_den.val) ∧
      (ord = .Equal ↔ lhs_num.val * rhs_den.val = rhs_num.val * lhs_den.val) ∧
      (ord = .Greater ↔ lhs_num.val * rhs_den.val > rhs_num.val * lhs_den.val) ⦄ := by
  unfold cmp_u128_ratio
  step as ⟨lhs, hlhs⟩
  step as ⟨rhs, hrhs⟩
  step as ⟨ord, hlt, heq, hgt⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hlt, hlhs, hrhs]
  · rw [heq, hlhs, hrhs]
  · rw [hgt, hlhs, hrhs]

private theorem gcd_u128_loop_aux : ∀ (fuel : Nat) (a b : Std.U128), b.val ≤ fuel →
    gcd_u128_loop a b ⦃ g => g.val = Nat.gcd a.val b.val ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b hb
    unfold gcd_u128_loop
    rw [loop]
    dsimp only
    have hb0 : b = 0#u128 := by scalar_tac
    have hbody : gcd_u128_loop.body a b = ok (done a) := by
      unfold gcd_u128_loop.body; simp [hb0]
    rw [hbody]
    simp [hb0]
  | succ n ih =>
    intro a b hb
    unfold gcd_u128_loop
    rw [loop]
    dsimp only
    by_cases hb0 : b = 0#u128
    · have hbody : gcd_u128_loop.body a b = ok (done a) := by
        unfold gcd_u128_loop.body; simp [hb0]
      rw [hbody]
      simp [hb0]
    · have hb_pos : 0 < b.val := by
        by_contra h
        have : b = 0#u128 := by scalar_tac
        exact hb0 this
      have hb_ne : (b != 0#u128) = true := by
        simp [bne_iff_ne, hb0]
      have hrem_spec := UScalar.rem_spec (x := a) (y := b) (by scalar_tac)
      obtain ⟨rem, hrem_eq, hrem_val⟩ := WP.spec_imp_exists hrem_spec
      have hbody : gcd_u128_loop.body a b = ok (cont (b, rem)) := by
        unfold gcd_u128_loop.body
        simp only [hb_ne, ↓reduceIte, hrem_eq, bind_tc_ok]
      rw [hbody]
      dsimp only
      have hrem_lt : rem.val < b.val := by
        rw [hrem_val]
        exact Nat.mod_lt _ hb_pos
      have hrec := ih b rem (by omega)
      unfold gcd_u128_loop at hrec
      obtain ⟨g, hg_eq, hg_val⟩ := WP.spec_imp_exists hrec
      rw [hg_eq]
      simp only [WP.spec_ok]
      rw [hg_val, hrem_val, Nat.gcd_comm, ← Nat.gcd_rec]
      exact Nat.gcd_comm _ _

/-- `gcd_u128` is total and computes the exact Euclidean greatest common divisor. -/
@[step]
theorem gcd_u128_spec (a b : Std.U128) :
    gcd_u128 a b ⦃ g => g.val = Nat.gcd a.val b.val ⦄ := by
  exact gcd_u128_loop_aux b.val a b (le_refl _)

/-- `u128_to_non_negative_i128` succeeds iff `value ≤ 2^127 - 1`. -/
@[step]
theorem u128_to_non_negative_i128_spec (value : Std.U128) :
    u128_to_non_negative_i128 value ⦃ opt =>
      match opt with
      | some res => (res.val : Int) = (value.val : Int) ∧ 0 ≤ res.val
      | none => (2 ^ 127 : Nat) ≤ value.val ⦄ := by
  unfold u128_to_non_negative_i128
  have hmax : (I128_MAX_U128 : Std.U128).val = 2 ^ 127 - 1 := i128_max_u128_val
  split_ifs with h
  · step as ⟨res, hres⟩
    have hlt : value.val < 2 ^ 127 := by scalar_tac
    have hval := hcast_u128_i128_val value hlt
    rw [hres, hval]
    omega
  · simp only [WP.spec_ok]
    scalar_tac

/-- `non_negative_i128_to_u128` succeeds iff `value ≥ 0`. -/
@[step]
theorem non_negative_i128_to_u128_spec (value : Std.I128) :
    non_negative_i128_to_u128 value ⦃ opt =>
      match opt with
      | some res => (res.val : Int) = value.val ∧ 0 ≤ value.val
      | none => value.val < 0 ⦄ := by
  unfold non_negative_i128_to_u128
  split_ifs with h
  · step as ⟨res, hres⟩
    have hge : 0 ≤ value.val := by scalar_tac
    have hval := hcast_i128_u128_val value hge
    rw [hres]
    exact ⟨hval, hge⟩
  · simp only [WP.spec_ok]
    scalar_tac

/-- `negative_i128_magnitude` succeeds iff `value < 0`, including `i128::MIN`. -/
@[step]
theorem negative_i128_magnitude_spec (value : Std.I128) :
    negative_i128_magnitude value ⦃ opt =>
      match opt with
      | some mag => value.val < 0 ∧ (mag.val : Int) = -value.val
      | none => 0 ≤ value.val ⦄ := by
  unfold negative_i128_magnitude
  split_ifs with h
  · step as ⟨vp1, hvp1⟩
    step as ⟨neg_vp1, hneg⟩
    step as ⟨u_m1, hu_m1⟩
    have hneg_ge : 0 ≤ neg_vp1.val := by scalar_tac
    have hu_val := hcast_i128_u128_val neg_vp1 hneg_ge
    rw [← hu_m1] at hu_val
    have hu_le : u_m1.val + 1 ≤ U128.max := by
      rw [u128_max_val]
      have : value.val ≥ -(2 ^ 127 : Int) := by scalar_tac
      omega
    step as ⟨mag, hmag⟩
    constructor <;> omega
  · simp only [WP.spec_ok]
    scalar_tac

/-- `negate_u128_to_i128` succeeds iff `mag ≤ 2^127`, mapping `2^127` to `i128::MIN`. -/
@[step]
theorem negate_u128_to_i128_spec (mag : Std.U128) :
    negate_u128_to_i128 mag ⦃ opt =>
      match opt with
      | some res => res.val = -(mag.val : Int)
      | none => (2 ^ 127 : Nat) < mag.val ⦄ := by
  unfold negate_u128_to_i128
  have hmax : (I128_MAX_U128 : Std.U128).val = 2 ^ 127 - 1 := i128_max_u128_val
  have hmin : (I128_MIN_ABS_U128 : Std.U128).val = 2 ^ 127 := i128_min_abs_u128_val
  split_ifs with h1 h2
  · step as ⟨i, hi⟩
    have hlt : mag.val < 2 ^ 127 := by scalar_tac
    have hival := hcast_u128_i128_val mag hlt
    rw [← hi] at hival
    step as ⟨i1, hi1⟩
    omega
  · simp only [WP.spec_ok]
    have hmin_val := i128_min_val
    have hmag_eq : mag.val = 2 ^ 127 := by
      have : mag.val = I128_MIN_ABS_U128.val := congrArg UScalar.val h2
      omega
    omega
  · simp only [WP.spec_ok]
    have hne : mag.val ≠ 2 ^ 127 := by
      intro heq
      apply h2
      scalar_tac
    scalar_tac

/-- `checked_sub_u128_to_i128` succeeds iff `(lhs : Int) - (rhs : Int)` lies in `i128`. -/
@[step]
theorem checked_sub_u128_to_i128_spec (lhs rhs : Std.U128) :
    checked_sub_u128_to_i128 lhs rhs ⦃ opt =>
      match opt with
      | some res => res.val = (lhs.val : Int) - (rhs.val : Int)
      | none => (lhs.val : Int) - (rhs.val : Int) < -(2 ^ 127 : Int) ∨
                (2 ^ 127 : Int) ≤ (lhs.val : Int) - (rhs.val : Int) ⦄ := by
  unfold checked_sub_u128_to_i128
  have hmax : (I128_MAX_U128 : Std.U128).val = 2 ^ 127 - 1 := i128_max_u128_val
  split_ifs with hge
  · step as ⟨diff, hdiff⟩
    split_ifs with hle
    · step as ⟨res, hres⟩
      have hlt : diff.val < 2 ^ 127 := by scalar_tac
      have hval := hcast_u128_i128_val diff hlt
      rw [hres, hval]
      omega
    · simp only [WP.spec_ok]
      right
      scalar_tac
  · step as ⟨mag, hmag⟩
    step as ⟨opt, hopt⟩
    cases opt with
    | some res => scalar_tac
    | none =>
      left
      scalar_tac

/-- `checked_sub_i128_u128` succeeds iff `(lhs : Int) - (rhs : Int)` lies in `i128`. -/
@[step]
theorem checked_sub_i128_u128_spec (lhs : Std.I128) (rhs : Std.U128) :
    checked_sub_i128_u128 lhs rhs ⦃ opt =>
      match opt with
      | some res => res.val = lhs.val - (rhs.val : Int)
      | none => lhs.val - (rhs.val : Int) < -(2 ^ 127 : Int) ∨
                (2 ^ 127 : Int) ≤ lhs.val - (rhs.val : Int) ⦄ := by
  unfold checked_sub_i128_u128
  step as ⟨opt_nn, hnn⟩
  cases opt_nn with
  | some non_neg =>
    rcases hnn with ⟨hval, _⟩
    step as ⟨opt_res, hres⟩
    cases opt_res with
    | some res => omega
    | none => omega
  | none =>
    step as ⟨opt_mag, hmag⟩
    cases opt_mag with
    | none => omega
    | some lhs_mag =>
      rcases hmag with ⟨_, hmag_eq⟩
      step as ⟨opt_tot, htot⟩
      cases opt_tot with
      | none =>
        left
        have htot_ovf : U128.max < lhs_mag.val + rhs.val := by scalar_tac
        have hu128_max := u128_max_val
        omega
      | some total_mag =>
        step as ⟨opt_neg, hneg⟩
        cases opt_neg with
        | some res => omega
        | none =>
          left
          omega

/-- Exact natural-number value of a `U256` limb pair. -/
def u256Val (u : U256) : Nat :=
  u.hi.val * 2 ^ 128 + u.lo.val

/-- Exact signed integer value of a `SignedAcc256` accumulator. -/
def accVal (a : SignedAcc256) : Int :=
  (u256Val a.pos : Int) - (u256Val a.neg : Int)

theorem accVal_zero : accVal SignedAcc256.ZERO = 0 := by
  unfold SignedAcc256.ZERO accVal u256Val
  norm_num

/-- `abs_i128_to_u128` is total and computes `Int.natAbs value.val`, including `i128::MIN`. -/
@[step]
theorem abs_i128_to_u128_spec (value : Std.I128) :
    abs_i128_to_u128 value ⦃ res => res.val = Int.natAbs value.val ⦄ := by
  unfold abs_i128_to_u128
  split_ifs with h
  · simp only [WP.spec_ok]
    have hge : 0 ≤ value.val := by scalar_tac
    have hval := hcast_i128_u128_val value hge
    omega
  · step as ⟨vp1, hvp1⟩
    step as ⟨neg_vp1, hneg⟩
    step as ⟨u_m1, hu_m1⟩
    have hneg_ge : 0 ≤ neg_vp1.val := by scalar_tac
    have hu_val := hcast_i128_u128_val neg_vp1 hneg_ge
    rw [← hu_m1] at hu_val
    have hu_le : u_m1.val + 1 ≤ U128.max := by
      rw [u128_max_val]
      have : value.val ≥ -(2 ^ 127 : Int) := by scalar_tac
      omega
    step as ⟨mag, hmag⟩
    omega

private theorem u128_rmax_val : U128.rMax = 2 ^ 128 - 1 := by
  simp [U128.rMax]

/-- `add_u256_u128` adds `rhs` to a 256-bit unsigned accumulator without loss. -/
@[step]
theorem add_u256_u128_spec (acc : U256) (rhs : Std.U128) :
    add_u256_u128 acc rhs ⦃ opt =>
      match opt with
      | some out => u256Val out = u256Val acc + rhs.val
      | none => 2 ^ 256 ≤ u256Val acc + rhs.val ⦄ := by
  unfold add_u256_u128
  have hu_max := u128_rmax_val
  have hlo_lt : acc.lo.val < 2 ^ 128 := by scalar_tac
  have hhi_lt : acc.hi.val < 2 ^ 128 := by scalar_tac
  have hrhs_lt : rhs.val < 2 ^ 128 := by scalar_tac
  step as ⟨headroom, hhead⟩
  rw [hu_max] at hhead
  by_cases hle : rhs ≤ headroom
  · simp only [hle, ↓reduceIte]
    have hadd_le : acc.lo.val + rhs.val ≤ U128.max := by
      rw [u128_max_val]; scalar_tac
    step as ⟨lo, hlo⟩
    unfold u256Val
    dsimp only
    omega
  · simp only [hle, ↓reduceIte]
    step as ⟨opt_hi, hopt_hi⟩
    cases opt_hi with
    | none =>
      simp only [WP.spec_ok]
      unfold u256Val
      have hhi_ovf : U128.max < acc.hi.val + 1 := by scalar_tac
      rw [u128_max_val] at hhi_ovf
      have hgt : headroom.val < rhs.val := by scalar_tac
      have hpow : (2 ^ 128 - 1 : Nat) * 2 ^ 128 + 2 ^ 128 = 2 ^ 256 := by norm_num
      have hhi_eq : acc.hi.val = 2 ^ 128 - 1 := by omega
      rw [hhi_eq]
      omega
    | some next_hi =>
      have hnh : next_hi.val = acc.hi.val + 1 := by scalar_tac
      have hgt : headroom.val < rhs.val := by scalar_tac
      step as ⟨diff1, hdiff1⟩
      step as ⟨lo, hlo⟩
      unfold u256Val
      dsimp only
      have hmul : (acc.hi.val + 1) * 2 ^ 128 = acc.hi.val * 2 ^ 128 + 2 ^ 128 := by ring
      rw [hnh, hmul]
      omega

/-- `sub_u256_to_u128` computes `lhs - rhs` whenever it fits in `u128`. -/
@[step]
theorem sub_u256_to_u128_spec (lhs rhs : U256) :
    sub_u256_to_u128 lhs rhs ⦃ opt =>
      match opt with
      | some diff => diff.val + u256Val rhs = u256Val lhs
      | none => u256Val lhs < u256Val rhs ∨ 2 ^ 128 ≤ u256Val lhs - u256Val rhs ⦄ := by
  unfold sub_u256_to_u128
  have hu_max := u128_rmax_val
  have hllo : lhs.lo.val < 2 ^ 128 := by scalar_tac
  have hrlo : rhs.lo.val < 2 ^ 128 := by scalar_tac
  by_cases heq_hi : lhs.hi = rhs.hi
  · simp only [heq_hi, ↓reduceIte]
    have hhi_eq : lhs.hi.val = rhs.hi.val := congrArg UScalar.val heq_hi
    by_cases hge_lo : lhs.lo ≥ rhs.lo
    · simp only [hge_lo, ↓reduceIte]
      step as ⟨diff, hdiff⟩
      unfold u256Val
      rw [hhi_eq]; omega
    · simp only [hge_lo, ↓reduceIte, WP.spec_ok]
      left
      unfold u256Val
      have hlt_lo : lhs.lo.val < rhs.lo.val := by scalar_tac
      rw [hhi_eq]; omega
  · simp only [heq_hi, ↓reduceIte]
    by_cases hgt_hi : lhs.hi > rhs.hi
    · simp only [hgt_hi, ↓reduceIte]
      step as ⟨hi_diff, hhd⟩
      by_cases h1 : hi_diff = 1#u128
      · simp only [h1, ↓reduceIte]
        have hhd_val : hi_diff.val = 1 := congrArg UScalar.val h1
        have hhi_eq : lhs.hi.val = rhs.hi.val + 1 := by omega
        by_cases hlt_lo : lhs.lo < rhs.lo
        · simp only [hlt_lo, ↓reduceIte]
          step as ⟨tail, htail⟩
          rw [hu_max] at htail
          have hlt_v : lhs.lo.val < rhs.lo.val := by scalar_tac
          have hsum_le : tail.val + lhs.lo.val ≤ U128.max := by
            rw [u128_max_val]; omega
          step as ⟨opt_a, ha⟩
          cases opt_a with
          | none =>
            have : U128.max < tail.val + lhs.lo.val := by scalar_tac
            omega
          | some a =>
            simp only [WP.spec_ok]
            have ha_val : a.val = tail.val + lhs.lo.val := by scalar_tac
            have hadd_le : a.val + 1 ≤ U128.max := by rw [u128_max_val]; omega
            have hchk : ∃ out, U128.checked_add a 1#u128 = some out ∧ out.val = a.val + 1 := by
              have hspec : lift (U128.checked_add a 1#u128) ⦃ o =>
                  match o with | some out => out.val = a.val + 1 | none => U128.max < a.val + 1 ⦄ := by
                step as ⟨o, ho⟩
                cases o with
                | none => scalar_tac
                | some out => scalar_tac
              obtain ⟨o, ho_eq, ho_prop⟩ := WP.spec_imp_exists hspec
              have ho_val : U128.checked_add a 1#u128 = o := by
                simpa [lift] using ho_eq
              rw [ho_val]
              cases o with
              | none => omega
              | some out => exact ⟨out, rfl, ho_prop⟩
            obtain ⟨out, hout_eq, hout_val⟩ := hchk
            rw [hout_eq]
            unfold u256Val
            have hmul : (rhs.hi.val + 1) * 2 ^ 128 = rhs.hi.val * 2 ^ 128 + 2 ^ 128 := by ring
            rw [hhi_eq, hmul]
            omega
        · simp only [hlt_lo, ↓reduceIte, WP.spec_ok]
          right
          unfold u256Val
          have hge_v : rhs.lo.val ≤ lhs.lo.val := by scalar_tac
          have hmul : (rhs.hi.val + 1) * 2 ^ 128 = rhs.hi.val * 2 ^ 128 + 2 ^ 128 := by ring
          rw [hhi_eq, hmul]
          omega
      · simp only [h1, ↓reduceIte, WP.spec_ok]
        right
        unfold u256Val
        have hne1 : hi_diff.val ≠ 1 := by intro h; apply h1; scalar_tac
        have hgt_v : rhs.hi.val < lhs.hi.val := by scalar_tac
        have hge2 : rhs.hi.val + 2 ≤ lhs.hi.val := by omega
        have hmul : (rhs.hi.val + 2) * 2 ^ 128 ≤ lhs.hi.val * 2 ^ 128 :=
          Nat.mul_le_mul_right _ hge2
        have hexp : (rhs.hi.val + 2) * 2 ^ 128 = rhs.hi.val * 2 ^ 128 + 2 * 2 ^ 128 := by ring
        omega
    · simp only [hgt_hi, ↓reduceIte, WP.spec_ok]
      left
      unfold u256Val
      have hne : lhs.hi.val ≠ rhs.hi.val := by intro h; apply heq_hi; scalar_tac
      have hlt : lhs.hi.val < rhs.hi.val := by
        have : ¬(rhs.hi.val < lhs.hi.val) := by scalar_tac
        omega
      have hmul : (lhs.hi.val + 1) * 2 ^ 128 ≤ rhs.hi.val * 2 ^ 128 :=
        Nat.mul_le_mul_right _ (by omega)
      have hexp : (lhs.hi.val + 1) * 2 ^ 128 = lhs.hi.val * 2 ^ 128 + 2 ^ 128 := by ring
      omega

/-- `acc_add_i128` updates the signed 256-bit accumulator with exact integer
    addition (`accVal next = accVal acc + value.val`) whenever it returns `some`. -/
@[step]
theorem acc_add_i128_spec (acc : SignedAcc256) (value : Std.I128) :
    acc_add_i128 acc value ⦃ opt =>
      match opt with
      | some next => accVal next = accVal acc + value.val
      | none => True ⦄ := by
  unfold acc_add_i128
  step as ⟨opt_pos, hpos⟩
  cases opt_pos with
  | some pos_val =>
    step as ⟨opt_next, hnext⟩
    cases opt_next with
    | none => simp only [WP.spec_ok]
    | some next_pos =>
      simp only [WP.spec_ok, accVal]
      omega
  | none =>
    step as ⟨opt_neg, hneg⟩
    cases opt_neg with
    | none => simp only [WP.spec_ok]
    | some neg_val =>
      step as ⟨opt_next, hnext⟩
      cases opt_next with
      | none => simp only [WP.spec_ok]
      | some next_neg =>
        simp only [WP.spec_ok, accVal]
        omega

/-- `acc_abs_u128` computes `Int.natAbs (accVal acc)` whenever it returns `some`. -/
@[step]
theorem acc_abs_u128_spec (acc : SignedAcc256) :
    acc_abs_u128 acc ⦃ opt =>
      match opt with
      | some mag => mag.val = Int.natAbs (accVal acc)
      | none => True ⦄ := by
  unfold acc_abs_u128
  step as ⟨ord, hlt, heq, hgt⟩
  cases ord with
  | Less =>
    have hlt_v : u256Val acc.pos < u256Val acc.neg := hlt.mp rfl
    step as ⟨opt_diff, hdiff⟩
    cases opt_diff with
    | none => trivial
    | some mag =>
      simp only [accVal]
      omega
  | Equal =>
    have heq_v : u256Val acc.pos = u256Val acc.neg := heq.mp rfl
    simp only [WP.spec_ok, accVal]
    have h0 : (0#u128 : Std.U128).val = 0 := by scalar_tac
    omega
  | Greater =>
    have hgt_v : u256Val acc.pos > u256Val acc.neg := hgt.mp rfl
    step as ⟨opt_diff, hdiff⟩
    cases opt_diff with
    | none => trivial
    | some mag =>
      simp only [accVal]
      omega

/-- `acc_to_i128` narrows `SignedAcc256` to `i128` with exact value equality
    whenever it returns `some`. -/
@[step]
theorem acc_to_i128_spec (acc : SignedAcc256) :
    acc_to_i128 acc ⦃ opt =>
      match opt with
      | some out => out.val = accVal acc
      | none => True ⦄ := by
  unfold acc_to_i128
  step as ⟨ord, hlt, heq, hgt⟩
  cases ord with
  | Less =>
    have hlt_v : u256Val acc.pos < u256Val acc.neg := hlt.mp rfl
    step as ⟨opt_diff, hdiff⟩
    cases opt_diff with
    | none => simp only [WP.spec_ok]
    | some mag =>
      step as ⟨opt_res, hres⟩
      cases opt_res with
      | none => trivial
      | some out =>
        simp only [accVal]
        omega
  | Equal =>
    have heq_v : u256Val acc.pos = u256Val acc.neg := heq.mp rfl
    simp only [WP.spec_ok, accVal]
    have h0 : (0#i128 : Std.I128).val = 0 := by scalar_tac
    omega
  | Greater =>
    have hgt_v : u256Val acc.pos > u256Val acc.neg := hgt.mp rfl
    step as ⟨opt_diff, hdiff⟩
    cases opt_diff with
    | none => simp only [WP.spec_ok]
    | some mag =>
      step as ⟨opt_res, hres⟩
      cases opt_res with
      | none => trivial
      | some out =>
        simp only [accVal]
        omega

/-- `add_u256` computes exact 256-bit unsigned addition whenever it returns `some`. -/
@[step]
theorem add_u256_spec (a b : U256) :
    add_u256 a b ⦃ opt =>
      match opt with
      | some out => u256Val out = u256Val a + u256Val b
      | none => True ⦄ := by
  unfold add_u256
  step as ⟨opt_s, hs⟩
  cases opt_s with
  | none => simp only [WP.spec_ok]
  | some s =>
    step as ⟨opt_hi, hhi⟩
    cases opt_hi with
    | none => simp only [WP.spec_ok]
    | some hi =>
      simp only [WP.spec_ok]
      have hhi_val : hi.val = s.hi.val + b.hi.val := by scalar_tac
      unfold u256Val at hs ⊢
      dsimp only
      rw [hhi_val]
      generalize (2 ^ 128 : Nat) = R at hs ⊢
      have hmul : (s.hi.val + b.hi.val) * R = s.hi.val * R + b.hi.val * R := by ring
      rw [hmul]
      omega

/-- `sub_u256` computes exact 256-bit unsigned subtraction whenever `rhs ≤ lhs`,
    and returns `none` iff `lhs < rhs`. -/
@[step]
theorem sub_u256_spec (lhs rhs : U256) :
    sub_u256 lhs rhs ⦃ opt =>
      match opt with
      | some out => u256Val out + u256Val rhs = u256Val lhs
      | none => u256Val lhs < u256Val rhs ⦄ := by
  unfold sub_u256
  have hu_max := u128_rmax_val
  have hllo : lhs.lo.val < 2 ^ 128 := by scalar_tac
  have hrlo : rhs.lo.val < 2 ^ 128 := by scalar_tac
  by_cases hlt_hi : lhs.hi < rhs.hi
  · simp only [hlt_hi, ↓reduceIte, WP.spec_ok]
    unfold u256Val
    have hhi : lhs.hi.val < rhs.hi.val := by scalar_tac
    have hmul : (lhs.hi.val + 1) * 2 ^ 128 ≤ rhs.hi.val * 2 ^ 128 :=
      Nat.mul_le_mul_right _ (by omega)
    have hexp : (lhs.hi.val + 1) * 2 ^ 128 = lhs.hi.val * 2 ^ 128 + 2 ^ 128 := by ring
    omega
  · simp only [hlt_hi, ↓reduceIte]
    have hge_hi : rhs.hi.val ≤ lhs.hi.val := by scalar_tac
    by_cases hge_lo : lhs.lo ≥ rhs.lo
    · simp only [hge_lo, ↓reduceIte]
      have hge_lo_v : rhs.lo.val ≤ lhs.lo.val := by scalar_tac
      step as ⟨hi_d, hhi_d⟩
      step as ⟨lo_d, hlo_d⟩
      unfold u256Val
      dsimp only
      generalize (2 ^ 128 : Nat) = R
      have hmul : (lhs.hi.val - rhs.hi.val) * R + rhs.hi.val * R = lhs.hi.val * R := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hge_hi]
      rw [hhi_d, hlo_d]
      omega
    · simp only [hge_lo, ↓reduceIte]
      have hlt_lo_v : lhs.lo.val < rhs.lo.val := by scalar_tac
      by_cases hgt_hi : lhs.hi > rhs.hi
      · simp only [hgt_hi, ↓reduceIte]
        have hgt_hi_v : rhs.hi.val < lhs.hi.val := by scalar_tac
        step as ⟨i, hi⟩
        rw [hu_max] at hi
        have hi1_le : i.val + lhs.lo.val ≤ U128.max := by
          rw [u128_max_val]; omega
        step as ⟨i1, hi1⟩
        have hlo_le : i1.val + 1 ≤ U128.max := by
          rw [u128_max_val]; omega
        step as ⟨lo, hlo⟩
        step as ⟨i2, hi2⟩
        step as ⟨i3, hi3⟩
        unfold u256Val
        dsimp only
        have hhi_eq : i3.val + rhs.hi.val + 1 = lhs.hi.val := by omega
        have hlo_eq : lo.val + rhs.lo.val = 2 ^ 128 + lhs.lo.val := by omega
        have hmul : (i3.val + rhs.hi.val + 1) * 2 ^ 128 =
            i3.val * 2 ^ 128 + rhs.hi.val * 2 ^ 128 + 2 ^ 128 := by ring
        rw [← hhi_eq, hmul]
        omega
      · simp only [hgt_hi, ↓reduceIte, WP.spec_ok]
        have heq_hi : lhs.hi.val = rhs.hi.val := by scalar_tac
        unfold u256Val
        rw [heq_hi]
        omega

private theorem div_rem_bit_shift_ge (cur step k : Nat)
    (hsum : step + (k + 1) = 128) (hge : 2 ^ 127 ≤ cur) :
    2 ^ k + ((cur - 2 ^ 127) * 2) / 2 ^ (step + 1) = cur / 2 ^ step := by
  have h127 : 127 = k + step := by omega
  have hpow1 : 2 ^ (step + 1) = 2 ^ step * 2 := by rw [Nat.pow_succ]
  rw [hpow1, Nat.mul_div_mul_right _ _ (by decide : 0 < 2)]
  have hpow2 : (2 ^ 127 : Nat) = 2 ^ k * 2 ^ step := by rw [h127, Nat.pow_add]
  have hsplit : cur = (cur - 2 ^ 127) + 2 ^ k * 2 ^ step := by rw [← hpow2]; omega
  conv_rhs => rw [hsplit]
  rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
  omega

private theorem div_rem_bit_shift_lt (cur step : Nat) :
    (cur * 2) / 2 ^ (step + 1) = cur / 2 ^ step := by
  rw [Nat.pow_succ, Nat.mul_div_mul_right _ _ (by decide : 0 < 2)]

private theorem div_rem_u256_by_u128_loop_aux :
    ∀ (k : Nat) (d rem q_lo cur_lo : Std.U128) (step : Std.Usize),
      step.val + k = 128 →
      0 < d.val →
      rem.val < d.val →
      q_lo.val < 2 ^ step.val →
      div_rem_u256_by_u128_loop d rem q_lo cur_lo step ⦃ res =>
        res.1.val < d.val ∧
        res.2.val * d.val + res.1.val =
          (q_lo.val * d.val + rem.val) * 2 ^ k + cur_lo.val / 2 ^ step.val ⦄ := by
  intro k
  induction k with
  | zero =>
    intro d rem q_lo cur_lo step hsum hd hrem hq
    unfold div_rem_u256_by_u128_loop
    rw [loop]
    dsimp only
    have hstep128 : step.val = 128 := by omega
    have hnotlt : ¬(step < 128#usize) := by scalar_tac
    have hbody : div_rem_u256_by_u128_loop.body d rem q_lo cur_lo step = ok (done (rem, q_lo)) := by
      unfold div_rem_u256_by_u128_loop.body
      simp only [hnotlt, ↓reduceIte]
    rw [hbody]
    simp only [WP.spec_ok]
    refine ⟨hrem, ?_⟩
    have hcur_lt : cur_lo.val < 2 ^ 128 := by scalar_tac
    rw [hstep128, Nat.div_eq_of_lt hcur_lt]
    simp
  | succ k ih =>
    intro d rem q_lo cur_lo step hsum hd hrem hq
    unfold div_rem_u256_by_u128_loop
    rw [loop]
    dsimp only
    have hstep_lt : step < 128#usize := by scalar_tac
    have hmin_abs : (I128_MIN_ABS_U128 : Std.U128).val = 2 ^ 127 := i128_min_abs_u128_val
    have hcur_lt : cur_lo.val < 2 ^ 128 := by scalar_tac
    have hpow_le : 2 ^ (step.val + 1) ≤ 2 ^ 128 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hq_next_lt : q_lo.val * 2 + 1 < 2 ^ (step.val + 1) := by
      rw [Nat.pow_succ]; omega
    have hq2_le_max : q_lo.val * 2 ≤ U128.max := by rw [u128_max_val]; omega
    have hq2p1_le_max : q_lo.val * 2 + 1 ≤ U128.max := by rw [u128_max_val]; omega
    have hstep1_le : step.val + 1 ≤ Usize.max := by
      have : 128 ≤ Usize.max := by scalar_tac
      omega
    have hbody_spec : div_rem_u256_by_u128_loop.body d rem q_lo cur_lo step ⦃ cf =>
        ∃ rem1 q_lo1 next_cur_lo step1,
          cf = cont (rem1, q_lo1, next_cur_lo, step1) ∧
          step1.val = step.val + 1 ∧
          rem1.val < d.val ∧
          q_lo1.val < 2 ^ step1.val ∧
          (q_lo1.val * d.val + rem1.val) * 2 ^ k + next_cur_lo.val / 2 ^ step1.val =
            (q_lo.val * d.val + rem.val) * 2 ^ (k + 1) + cur_lo.val / 2 ^ step.val ⦄ := by
      unfold div_rem_u256_by_u128_loop.body
      simp only [hstep_lt, ↓reduceIte]
      have hbit_spec :
          (if cur_lo ≥ I128_MIN_ABS_U128 then do
              let i ← cur_lo - I128_MIN_ABS_U128
              let i1 ← i * 2#u128
              ok (1#u128, i1)
            else do
              let i ← cur_lo * 2#u128
              ok (0#u128, i)) ⦃ p =>
            p.1.val ≤ 1 ∧
            p.1.val * 2 ^ k + p.2.val / 2 ^ (step.val + 1) = cur_lo.val / 2 ^ step.val ⦄ := by
        by_cases hge : cur_lo ≥ I128_MIN_ABS_U128
        · simp only [hge, ↓reduceIte]
          have hcur_ge : 2 ^ 127 ≤ cur_lo.val := by scalar_tac
          step as ⟨i, hi⟩
          have hi_val : i.val = cur_lo.val - 2 ^ 127 := by omega
          have hi_mul_le : i.val * 2 ≤ U128.max := by rw [u128_max_val]; omega
          step as ⟨i1, hi1⟩
          refine ⟨by decide, ?_⟩
          have h1v : (1#u128 : Std.U128).val = 1 := by decide
          rw [h1v, one_mul, hi1, hi_val]
          exact div_rem_bit_shift_ge cur_lo.val step.val k hsum hcur_ge
        · simp only [hge, ↓reduceIte]
          have hcur_lt127 : cur_lo.val < 2 ^ 127 := by scalar_tac
          have hcur_mul_le : cur_lo.val * 2 ≤ U128.max := by rw [u128_max_val]; omega
          step as ⟨i, hi⟩
          refine ⟨by decide, ?_⟩
          have h0v : (0#u128 : Std.U128).val = 0 := by decide
          rw [h0v, zero_mul, zero_add, hi]
          exact div_rem_bit_shift_lt cur_lo.val step.val
      obtain ⟨⟨bit, next_cur_lo⟩, hbit_eq, hbit_le, hbit_shift⟩ := WP.spec_imp_exists hbit_spec
      dsimp only at hbit_le hbit_shift
      rw [hbit_eq, bind_tc_ok]
      have hd_le_max : d.val ≤ U128.max := by scalar_tac
      have hrb_le : rem.val + bit.val ≤ U128.max := by omega
      step as ⟨rem_plus_bit, hrb⟩
      step as ⟨headroom, hhead⟩
      have hstep_comb :
          (if rem_plus_bit ≥ headroom then do
              let rem2 ← rem_plus_bit - headroom
              let i ← q_lo * 2#u128
              let q_lo2 ← i + 1#u128
              ok (rem2, q_lo2)
            else do
              let rem2 ← rem + rem_plus_bit
              let q_lo2 ← q_lo * 2#u128
              ok (rem2, q_lo2)) ⦃ p =>
            p.1.val < d.val ∧
            p.2.val < 2 ^ (step.val + 1) ∧
            p.2.val * d.val + p.1.val = 2 * (q_lo.val * d.val + rem.val) + bit.val ⦄ := by
        by_cases hge_h : rem_plus_bit ≥ headroom
        · simp only [hge_h, ↓reduceIte]
          have hge_hv : headroom.val ≤ rem_plus_bit.val := by scalar_tac
          step as ⟨rem2, hrem2⟩
          step as ⟨q2, hq2⟩
          step as ⟨q_lo2, hq_lo2⟩
          refine ⟨by omega, by omega, ?_⟩
          have hq_eq : q_lo2.val = 2 * q_lo.val + 1 := by omega
          have hr_eq : rem2.val + d.val = 2 * rem.val + bit.val := by omega
          have halg : (2 * q_lo.val + 1) * d.val + rem2.val =
              2 * (q_lo.val * d.val) + (rem2.val + d.val) := by ring
          rw [hq_eq, halg, hr_eq]
          ring
        · simp only [hge_h, ↓reduceIte]
          have hlt_hv : rem_plus_bit.val < headroom.val := by scalar_tac
          have hrem2_le : rem.val + rem_plus_bit.val ≤ U128.max := by omega
          step as ⟨rem2, hrem2⟩
          step as ⟨q_lo2, hq_lo2⟩
          refine ⟨by omega, by omega, ?_⟩
          have hq_eq : q_lo2.val = 2 * q_lo.val := by omega
          have hr_eq : rem2.val = 2 * rem.val + bit.val := by omega
          rw [hq_eq, hr_eq]
          ring
      obtain ⟨⟨rem1, q_lo1⟩, hcomb_eq, hrem1_lt, hq1_lt, hcomb_id⟩ := WP.spec_imp_exists hstep_comb
      dsimp only at hrem1_lt hq1_lt hcomb_id
      rw [hcomb_eq, bind_tc_ok]
      step as ⟨step1, hstep1⟩
      refine ⟨rem1, q_lo1, next_cur_lo, step1, rfl, hstep1, hrem1_lt, ?_, ?_⟩
      · rw [hstep1]; exact hq1_lt
      · rw [hstep1, hcomb_id]
        have hmul : (2 * (q_lo.val * d.val + rem.val) + bit.val) * 2 ^ k =
            (q_lo.val * d.val + rem.val) * 2 ^ (k + 1) + bit.val * 2 ^ k := by
          rw [Nat.pow_succ]; ring
        rw [hmul, Nat.add_assoc, hbit_shift]
    obtain ⟨cf, hbody_eq, rem1, q_lo1, next_cur_lo, step1, hcf, hstep1, hrem1, hq1, hid⟩ :=
      WP.spec_imp_exists hbody_spec
    rw [hbody_eq, hcf]
    dsimp only
    have hrec := ih d rem1 q_lo1 next_cur_lo step1 (by omega) hd hrem1 hq1
    unfold div_rem_u256_by_u128_loop at hrec
    obtain ⟨res, hres_eq, hres_rem, hres_id⟩ := WP.spec_imp_exists hrec
    rw [hres_eq]
    simp only [WP.spec_ok]
    exact ⟨hres_rem, by rw [hres_id, hid]⟩

/-- `div_rem_u256_by_u128` returns `none` iff `d = 0`, and otherwise returns the exact
    Euclidean quotient and remainder `u256Val x = u256Val q * d + r` with `r < d`. -/
@[step]
theorem div_rem_u256_by_u128_spec (x : U256) (d : Std.U128) :
    div_rem_u256_by_u128 x d ⦃ opt =>
      match opt with
      | none => d.val = 0
      | some (q, r) => 0 < d.val ∧ r.val < d.val ∧ u256Val q * d.val + r.val = u256Val x ⦄ := by
  unfold div_rem_u256_by_u128
  by_cases hd0 : d = 0#u128
  · simp only [hd0, ↓reduceIte, WP.spec_ok]
    scalar_tac
  · simp only [hd0, ↓reduceIte]
    have hd_pos : 0 < d.val := by
      by_contra h
      apply hd0; scalar_tac
    step as ⟨q_hi, hq_hi⟩
    step as ⟨rem, hrem⟩
    have hrem_lt : rem.val < d.val := by rw [hrem]; exact Nat.mod_lt _ hd_pos
    have hloop := div_rem_u256_by_u128_loop_aux 128 d rem 0#u128 x.lo 0#usize
      (by scalar_tac) hd_pos hrem_lt (by scalar_tac)
    obtain ⟨⟨rem1, q_lo⟩, hloop_eq, hrem1_lt, hloop_id⟩ := WP.spec_imp_exists hloop
    dsimp only at hrem1_lt hloop_id
    rw [hloop_eq, bind_tc_ok]
    change ok (some (({ hi := q_hi, lo := q_lo } : U256), rem1)) ⦃ _ ⦄
    simp only [WP.spec_ok]
    refine ⟨hd_pos, hrem1_lt, ?_⟩
    have h0u : (0#u128 : Std.U128).val = 0 := by decide
    have h0z : (0#usize : Std.Usize).val = 0 := by decide
    rw [h0u, h0z] at hloop_id
    simp only [zero_mul, zero_add, pow_zero, Nat.div_one] at hloop_id
    unfold u256Val
    dsimp only
    have hdiv_mod : q_hi.val * d.val + rem.val = x.hi.val := by
      rw [hq_hi, hrem, Nat.mul_comm]
      exact Nat.div_add_mod x.hi.val d.val
    calc
      (q_hi.val * 2 ^ 128 + q_lo.val) * d.val + rem1.val
        = q_hi.val * d.val * 2 ^ 128 + (q_lo.val * d.val + rem1.val) := by ring
      _ = q_hi.val * d.val * 2 ^ 128 + (rem.val * 2 ^ 128 + x.lo.val) := by rw [hloop_id]
      _ = (q_hi.val * d.val + rem.val) * 2 ^ 128 + x.lo.val := by ring
      _ = x.hi.val * 2 ^ 128 + x.lo.val := by rw [hdiv_mod]

/-- `gcd_u256_u128` returns `none` iff `d = 0`, and otherwise returns `Nat.gcd (u256Val x) d.val > 0`. -/
@[step]
theorem gcd_u256_u128_spec (x : U256) (d : Std.U128) :
    gcd_u256_u128 x d ⦃ opt =>
      match opt with
      | none => d.val = 0
      | some g => 0 < d.val ∧ 0 < g.val ∧ g.val = Nat.gcd (u256Val x) d.val ⦄ := by
  unfold gcd_u256_u128
  step as ⟨opt_div, hdiv⟩
  cases opt_div with
  | none => exact hdiv
  | some p =>
    rcases p with ⟨q, rem⟩
    rcases hdiv with ⟨hd_pos, hrem_lt, hdiv_id⟩
    step as ⟨g, hg⟩
    have hrem_mod : rem.val = u256Val x % d.val := by
      rw [← hdiv_id, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
    have hg_eq : g.val = Nat.gcd (u256Val x) d.val := by
      rw [hg, hrem_mod, Nat.gcd_comm, ← Nat.gcd_rec]
      exact Nat.gcd_comm _ _
    refine ⟨hd_pos, ?_, hg_eq⟩
    rw [hg_eq]
    exact Nat.gcd_pos_of_pos_right _ hd_pos

/-- `reduce_u256_over_u128` cancels `gcd(x, d)` so any `some (n, d')` result is in
    lowest terms with `n * d = u256Val x * d'`. -/
@[step]
theorem reduce_u256_over_u128_spec (x : U256) (d : Std.U128) :
    reduce_u256_over_u128 x d ⦃ opt =>
      match opt with
      | none => True
      | some (n, d') =>
          0 < d.val ∧ 0 < d'.val ∧ Nat.Coprime n.val d'.val ∧
          n.val * d.val = u256Val x * d'.val ⦄ := by
  unfold reduce_u256_over_u128
  step as ⟨opt_g, hg⟩
  cases opt_g with
  | none => simp only [WP.spec_ok]
  | some g =>
    rcases hg with ⟨hd_pos, hg_pos, hg_eq⟩
    step as ⟨opt_q, hq⟩
    cases opt_q with
    | none => simp only [WP.spec_ok]
    | some p =>
      rcases p with ⟨num_wide, rem⟩
      rcases hq with ⟨_, hrem_lt, hq_id⟩
      change (if (num_wide.hi != 0#u128) = true then ok none
        else do
          let i ← d / g
          ok (some (num_wide.lo, i))) ⦃ _ ⦄
      by_cases hne_hi : (num_wide.hi != 0#u128) = true
      · simp only [hne_hi, ↓reduceIte, WP.spec_ok]
      · simp only [hne_hi, Bool.false_eq_true, ↓reduceIte]
        have hhi0 : num_wide.hi = 0#u128 := by
          by_contra h
          have : (num_wide.hi != 0#u128) = true := by simp [bne_iff_ne, h]
          exact hne_hi this
        have hhi0_v : num_wide.hi.val = 0 := by rw [hhi0]; decide
        have hg_dvd_x : g.val ∣ u256Val x := by rw [hg_eq]; exact Nat.gcd_dvd_left _ _
        have hg_dvd_d : g.val ∣ d.val := by rw [hg_eq]; exact Nat.gcd_dvd_right _ _
        have hrem0 : rem.val = 0 := by
          have hmod : u256Val x % g.val = 0 := Nat.mod_eq_zero_of_dvd hg_dvd_x
          have hrem_mod : rem.val = u256Val x % g.val := by
            rw [← hq_id, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
          rw [hrem_mod, hmod]
        have hn_mul_g : num_wide.lo.val * g.val = u256Val x := by
          have hu : u256Val num_wide = num_wide.lo.val := by
            unfold u256Val; rw [hhi0_v]; simp
          rw [hrem0, add_zero, hu] at hq_id
          exact hq_id
        have hn_div : num_wide.lo.val = u256Val x / g.val := by
          rw [← hn_mul_g, Nat.mul_div_cancel _ hg_pos]
        obtain ⟨d', hd'_eq, hd'⟩ := UScalar.div_spec (x := d) (y := g) (Nat.ne_of_gt hg_pos)
        rw [hd'_eq, bind_tc_ok]
        simp only [WP.spec_ok]
        have hd'_mul_g : d'.val * g.val = d.val := by
          rw [hd', Nat.div_mul_cancel hg_dvd_d]
        have hd'_pos : 0 < d'.val := by
          apply Nat.pos_of_ne_zero
          intro h
          rw [h, zero_mul] at hd'_mul_g
          exact Nat.ne_of_gt hd_pos hd'_mul_g.symm
        have hcop : Nat.Coprime num_wide.lo.val d'.val := by
          rw [hn_div, hd', hg_eq]
          exact Nat.coprime_div_gcd_div_gcd (by rw [← hg_eq]; exact hg_pos)
        refine ⟨hd_pos, hd'_pos, hcop, ?_⟩
        calc
          num_wide.lo.val * d.val = num_wide.lo.val * (d'.val * g.val) := by rw [hd'_mul_g]
          _ = (num_wide.lo.val * g.val) * d'.val := by ring
          _ = u256Val x * d'.val := by rw [hn_mul_g]

/-- `reduce_signed_u256_over_u128` reduces `(pos - neg) / d` to lowest terms with exact
    cross-product `n * d = (pos - neg) * d'`. -/
@[step]
theorem reduce_signed_u256_over_u128_spec (pos neg : U256) (d : Std.U128) :
    reduce_signed_u256_over_u128 pos neg d ⦃ opt =>
      match opt with
      | none => True
      | some (n, d') =>
          0 < d.val ∧ 0 < d'.val ∧ Nat.Coprime n.val.natAbs d'.val ∧
          n.val * (d.val : Int) = ((u256Val pos : Int) - (u256Val neg : Int)) * (d'.val : Int) ⦄ := by
  unfold reduce_signed_u256_over_u128
  by_cases hd0 : d = 0#u128
  · simp only [hd0, ↓reduceIte, WP.spec_ok]
  · simp only [hd0, ↓reduceIte]
    have hd_pos : 0 < d.val := by
      by_contra h; apply hd0; scalar_tac
    step as ⟨ord, hlt, heq, hgt⟩
    cases ord with
    | Less =>
      have hlt_v : u256Val pos < u256Val neg := hlt.mp rfl
      step as ⟨opt_mag, hmag⟩
      cases opt_mag with
      | none => simp only [WP.spec_ok]
      | some mag =>
        step as ⟨opt_red, hred⟩
        cases opt_red with
        | none => simp only [WP.spec_ok]
        | some p =>
          rcases p with ⟨m_red, d_red⟩
          rcases hred with ⟨_, hd_red_pos, hcop, hcross⟩
          step as ⟨opt_num, hnum⟩
          cases opt_num with
          | none => simp only [WP.spec_ok]
          | some num =>
            simp only [WP.spec_ok]
            refine ⟨hd_pos, hd_red_pos, ?_, ?_⟩
            · rw [hnum]; simpa using hcop
            · have hmag_i : (u256Val mag : Int) = (u256Val neg : Int) - (u256Val pos : Int) := by
                have : (u256Val mag : Int) + (u256Val pos : Int) = (u256Val neg : Int) := by
                  exact_mod_cast hmag
                linarith
              have hcross_i : (m_red.val : Int) * (d.val : Int) =
                  (u256Val mag : Int) * (d_red.val : Int) := by exact_mod_cast hcross
              rw [hmag_i] at hcross_i
              rw [hnum]
              linarith
    | Equal =>
      have heq_v : u256Val pos = u256Val neg := heq.mp rfl
      simp only [WP.spec_ok]
      have h0 : (0#i128 : Std.I128).val = 0 := by decide
      have h1 : (1#u128 : Std.U128).val = 1 := by decide
      rw [h0, h1, heq_v]
      refine ⟨hd_pos, by decide, ?_, by ring⟩
      simp
    | Greater =>
      have hgt_v : u256Val neg < u256Val pos := hgt.mp rfl
      step as ⟨opt_mag, hmag⟩
      cases opt_mag with
      | none => simp only [WP.spec_ok]
      | some mag =>
        step as ⟨opt_red, hred⟩
        cases opt_red with
        | none => simp only [WP.spec_ok]
        | some p =>
          rcases p with ⟨m_red, d_red⟩
          rcases hred with ⟨_, hd_red_pos, hcop, hcross⟩
          step as ⟨opt_num, hnum⟩
          cases opt_num with
          | none => simp only [WP.spec_ok]
          | some num =>
            rcases hnum with ⟨hnum_val, _⟩
            simp only [WP.spec_ok]
            refine ⟨hd_pos, hd_red_pos, ?_, ?_⟩
            · have hnat : num.val.natAbs = m_red.val := by
                rw [hnum_val]; exact Int.natAbs_natCast m_red.val
              rw [hnat]; exact hcop
            · have hmag_i : (u256Val mag : Int) = (u256Val pos : Int) - (u256Val neg : Int) := by
                have : (u256Val mag : Int) + (u256Val neg : Int) = (u256Val pos : Int) := by
                  exact_mod_cast hmag
                linarith
              have hcross_i : (m_red.val : Int) * (d.val : Int) =
                  (u256Val mag : Int) * (d_red.val : Int) := by exact_mod_cast hcross
              rw [hmag_i] at hcross_i
              rw [hnum_val]
              exact hcross_i

end SecurityAnalysis
