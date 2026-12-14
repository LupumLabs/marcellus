import Navier.Stokes3NormalHeatDecayCapture.Recurrence

open Aeneas Aeneas.Std Result WP
open NavierStokes3NormalHeatDecayCapture.cartesian.stokes3.certificate.observation.row

namespace NavierStokes3NormalHeatDecayCapture

/-- Integer ceiling quotient for a positive denominator. -/
def ceilQuotient (x d : Int) : Int := x / d + if 0 < x % d then 1 else 0

theorem le_ceilQuotient_mul (x d : Int) (hd : 0 < d) :
    x ≤ ceilQuotient x d * d := by
  have decomposition := Int.emod_add_ediv_mul x d
  have hmod := Int.emod_nonneg x hd.ne'
  have lt := Int.emod_lt_of_pos x hd
  unfold ceilQuotient
  split <;> rw [Int.add_mul] <;> omega

private theorem ceilQuotient_bounds {x d u : Int} (hx : 0 ≤ x) (hd : 0 < d)
    (hu : x ≤ u * d) :
    0 ≤ ceilQuotient x d ∧ ceilQuotient x d ≤ u := by
  have q_nonneg := Int.ediv_nonneg hx hd.le
  have q_upper := Int.ediv_le_of_le_mul hd hu
  unfold ceilQuotient
  split
  · rename_i hrem
    have decomp := Int.emod_add_ediv_mul x d
    have hne : x / d ≠ u := by
      intro equal
      rw [equal] at decomp
      omega
    omega
  · omega

private theorem mul_result (x y : I128)
    (lower : 0 ≤ x.val * y.val) (upper : x.val * y.val ≤ I128.max) :
    ∃ z, x * y = ok z ∧ z.val = x.val * y.val :=
  spec_imp_exists (I128.mul_spec (by rw [I128.min_eq]; omega) upper)

private theorem div_result (x d : I128) (hx : 0 ≤ x.val) (hd : 0 < d.val) :
    ∃ z, x / d = ok z ∧ z.val = x.val / d.val := by
  obtain ⟨z, call, value⟩ := IScalar.div_spec (x := x) (y := d) hd.ne'
    (by intro h; omega)
  exact ⟨z, call, value.trans (Int.tdiv_eq_ediv_of_nonneg hx)⟩

private theorem neg_result (x : I128) (lower : I128.min < x.val) :
    ∃ z, (-. x) = ok z ∧ z.val = -x.val := by
  exact spec_imp_exists (HNeg.hNeg.step x (by rw [IScalar.min_IScalarTy_I128_eq]; exact lower.ne'))

/-- The emitted positive-denominator division gives the exact ceiling. -/
theorem ceil_div_spec (x d : I128) (hx : 0 ≤ x.val) (hd : 0 < d.val)
    (room : x.val < I128.max) :
    kernel.ceil_div x d ⦃ z => z.val = ceilQuotient x.val d.val ⦄ := by
  obtain ⟨q, qcall, qval⟩ := div_result x d hx hd
  obtain ⟨r, rcall, rval⟩ := spec_imp_exists (IScalar.rem_spec x (y := d) hd.ne')
  rw [Int.tmod_eq_emod_of_nonneg hx] at rval
  have hcmp : (0#i128 < r) ↔ 0 < x.val % d.val := by
    change 0 < r.val ↔ _
    rw [rval]
  rw [kernel.ceil_div, qcall, bind_tc_ok, rcall, bind_tc_ok]
  by_cases extra : 0 < x.val % d.val
  · have qle : q.val ≤ x.val := qval ▸ Int.ediv_le_self d.val hx
    have qnonneg : 0 ≤ q.val := qval ▸ Int.ediv_nonneg hx hd.le
    have lower : I128.min ≤ q.val + (1#i128).val := by
      rw [I128.min_eq]
      change _ ≤ q.val + 1
      omega
    have upper : q.val + (1#i128).val ≤ I128.max := by
      change q.val + 1 ≤ _
      omega
    obtain ⟨out, called, value⟩ := spec_imp_exists
      (I128.add_spec (x := q) (y := 1#i128) lower upper)
    change out.val = q.val + 1 at value
    simp only [if_pos (hcmp.mpr extra), called, spec_ok, ceilQuotient, if_pos extra, value, qval]
  · simp only [if_neg (mt hcmp.mp extra), spec_ok, ceilQuotient, if_neg extra, add_zero, qval]

/-- Arithmetic right shift of the negated word yields the ceiling after
negating again. -/
theorem ceil_shift_spec (x : I128) (hx : 0 ≤ x.val) (upper : x.val ≤ scale * scale) :
    kernel.ceil_shift x ⦃ z => z.val = -((-x.val) / scale) ⦄ := by
  obtain ⟨negated, call, value⟩ := neg_result x (by rw [I128.min_eq]; omega)
  obtain ⟨floor, floor_call, floor_val, _⟩ :=
    spec_imp_exists (I128.ShiftRight_spec negated 48#u32 (by decide))
  have exact_floor : floor.val = -x.val / scale := by
    rw [floor_val, Int.shiftRight_eq_div_pow, value]
    rfl
  have floor_lower : -scale ≤ floor.val := by
    rw [exact_floor, Int.le_ediv_iff_mul_le (by decide)]
    simpa only [Int.neg_mul] using Int.neg_le_neg upper
  obtain ⟨out, out_call, out_val⟩ := neg_result floor
    (lt_of_lt_of_le (by rw [I128.min_eq]; decide) floor_lower)
  simp only [kernel.ceil_shift, kernel.FRACTION, call, bind_tc_ok, floor_call,
    out_call, spec_ok, out_val, exact_floor]

/-- The two emitted square steps use this integer operation. -/
def ceilSquare (x : Int) : Int := - (-(x * x) / scale)

theorem square_le_ceilSquare_mul (x : Int) : x * x ≤ ceilSquare x * scale := by
  have h := Int.emod_add_ediv_mul (-(x * x)) scale
  have nonneg := Int.emod_nonneg (-(x * x)) (by decide : scale ≠ 0)
  unfold ceilSquare
  rw [Int.neg_mul]
  omega

private theorem ceilSquare_bounds {x : Int} (hx : 0 ≤ x) (hUpper : x ≤ scale) :
    0 ≤ ceilSquare x ∧ ceilSquare x ≤ scale := by
  have x2_lower : 0 ≤ x * x := Int.mul_nonneg hx hx
  have x2_upper := Int.mul_le_mul hUpper hUpper hx (by decide : 0 ≤ scale)
  have neg_upper : -(x * x) / scale ≤ 0 := by
    exact Int.ediv_le_of_le_mul (by decide) (by omega)
  have neg_lower : -scale ≤ -(x * x) / scale := by
    rw [Int.le_ediv_iff_mul_le (by decide)]
    simpa only [Int.neg_mul] using Int.neg_le_neg x2_upper
  unfold ceilSquare
  omega

private theorem square_step (x : I128) (hx : 0 ≤ x.val) (upper : x.val ≤ scale) :
    (do let p ← x * x; kernel.ceil_shift p) ⦃ z =>
      z.val = ceilSquare x.val ∧ 0 ≤ z.val ∧ z.val ≤ scale ⦄ := by
  have x2_lower := Int.mul_nonneg hx hx
  have x2_upper := Int.mul_le_mul upper upper hx (by decide : 0 ≤ scale)
  obtain ⟨product, call, value⟩ := mul_result x x x2_lower
    (x2_upper.trans (by rw [I128.max_eq]; decide))
  obtain ⟨out, out_call, out_val⟩ := spec_imp_exists
    (ceil_shift_spec product (value ▸ x2_lower) (value ▸ x2_upper))
  have exact : out.val = ceilSquare x.val := by
    rw [out_val, value, ceilSquare]
  rw [call, bind_tc_ok, out_call, spec_ok, exact]
  exact ⟨rfl, ceilSquare_bounds hx upper⟩

/-- The emitted polynomial reciprocal before any power is taken. -/
theorem decay_fixed_exact (x : I128) (nonneg : 0 ≤ x.val) :
    kernel.decay_fixed x ⦃ z =>
      z.val = ceilQuotient (scale * scale) (series (min x.val (8 * scale)) 24).2 ∧
      0 ≤ z.val ∧ z.val ≤ scale ⦄ := by
  let one := 281474976710656#i128
  let cap := 2251799813685248#i128
  let square := 79228162514264337593543950336#i128
  have one_call : kernel.ONE = ok one := by unfold kernel.ONE kernel.FRACTION; rfl
  have reach_val : (8#i128).val * one.val = cap.val := by
    change (8 : Int) * 281474976710656 = 2251799813685248
    decide
  have reach_mul : (8#i128 * one) = ok cap := by
    obtain ⟨z, call, value⟩ := mul_result 8#i128 one
      (by rw [reach_val]; change (0 : Int) ≤ 2251799813685248; decide)
      (by rw [reach_val, I128.max_eq]; change (2251799813685248 : Int) ≤ _; decide)
    have exact_z : z = cap := IScalar.eq_of_val_eq (value.trans reach_val)
    simpa only [exact_z] using call
  have reach_call : kernel.WEIGHT_REACH = ok cap := by
    rw [kernel.WEIGHT_REACH, one_call, bind_tc_ok, reach_mul]
  let clamped := if x < cap then x else cap
  have least_call : kernel.least x cap = ok clamped := by
    unfold kernel.least clamped
    split <;> rfl
  have clamp_value : clamped.val = min x.val (8 * scale) := by
    unfold clamped
    split
    · rename_i smaller
      exact (min_eq_left (show x.val < 8 * scale from smaller).le).symm
    · rename_i larger
      exact (min_eq_right (le_of_not_gt (show ¬ x.val < 8 * scale from larger))).symm
  have hmin : 0 ≤ clamped.val := by rw [clamp_value]; exact le_min nonneg (by decide)
  have hmax : clamped.val ≤ 8 * scale := by rw [clamp_value]; exact min_le_right _ _
  obtain ⟨sum, sum_call, sum_value⟩ :=
    spec_imp_exists (decay_fixed_loop_series clamped hmin hmax)
  change kernel.decay_fixed_loop clamped one one 1#i128 = ok sum at sum_call
  have sum_ge : scale ≤ sum.val := by rw [sum_value]; exact series_sum_ge_scale hmin 24
  have sum_pos : 0 < sum.val := lt_of_lt_of_le (by decide : (0 : Int) < scale) sum_ge
  have square_val : one.val * one.val = square.val := by
    change (281474976710656 : Int) * 281474976710656 = 79228162514264337593543950336
    decide
  have square_call : one * one = ok square := by
    obtain ⟨z, call, value⟩ := mul_result one one
      (by rw [square_val]; change (0 : Int) ≤ 79228162514264337593543950336; decide)
      (by rw [square_val, I128.max_eq]; change (79228162514264337593543950336 : Int) ≤ _; decide)
    have exact_z : z = square := IScalar.eq_of_val_eq (value.trans square_val)
    simpa only [exact_z] using call
  obtain ⟨out, out_call, out_val⟩ := spec_imp_exists
    (ceil_div_spec square sum (by decide) sum_pos (by rw [I128.max_eq]; decide))
  change out.val = ceilQuotient (scale * scale) sum.val at out_val
  have cap_product : scale * scale ≤ scale * sum.val :=
    Int.mul_le_mul_of_nonneg_left sum_ge (by decide)
  have bounds := ceilQuotient_bounds (by decide : 0 ≤ scale * scale) sum_pos cap_product
  simp only [kernel.decay_fixed, reach_call, bind_tc_ok, least_call, one_call,
    sum_call, square_call, out_call, spec_ok]
  exact ⟨by rw [out_val, sum_value, clamp_value], out_val ▸ bounds.1, out_val ▸ bounds.2⟩

/-- The clamped quarter exponent in the emitted Q48 argument. Because the
physical bin floor is `4*bin`, division by four is exact at the word grid. -/
def quarterWord (a : Int) (bin : Nat) : Int := min (4 * a * (bin : Int)^2) (8 * scale)

def decayWord (a : Int) (bin : Nat) : Int :=
  ceilSquare (ceilSquare (ceilQuotient (scale * scale) (series (quarterWord a bin) 24).2))

/-- Exact returned integer and checked-word totality for all native input
words satisfying the lag cap and bin range. -/
theorem bin_decay_exact (a : I128) (bin : Usize)
    (ha : 0 ≤ a.val) (ha_cap : a.val ≤ 2 * scale) (hb : bin.val < 64) :
    kernel.bin_decay a bin ⦃ z => z.val = decayWord a.val bin.val ∧
      0 ≤ z.val ∧ z.val ≤ scale ⦄ := by
  have bin_cast_bound : (bin.val : Int) ≤ IScalar.max .I128 := by
    rw [IScalar.max_IScalarTy_I128_eq, I128.max_eq]
    omega
  obtain ⟨i, i_call, i_val⟩ := spec_imp_exists (UScalar.hcast_inBounds_spec .I128 bin bin_cast_bound)
  have i_nonneg : 0 ≤ i.val := by omega
  have i_cap : i.val ≤ 63 := by omega
  obtain ⟨q, q_call, q_val⟩ := mul_result i 4#i128
    (by change 0 ≤ i.val * 4; omega)
    (by rw [I128.max_eq]; change i.val * 4 ≤ _; omega)
  change q.val = i.val * 4 at q_val
  have q_nonneg : 0 ≤ q.val := by omega
  have q_cap : q.val ≤ 252 := by omega
  have aq_nonneg := Int.mul_nonneg ha q_nonneg
  have aq_cap := Int.mul_le_mul ha_cap q_cap q_nonneg (by decide : 0 ≤ 2 * scale)
  obtain ⟨aq, aq_call, aq_val⟩ := mul_result a q aq_nonneg
    (aq_cap.trans (by rw [I128.max_eq]; decide))
  have aq2_nonneg := Int.mul_nonneg (aq_val ▸ aq_nonneg) q_nonneg
  have aq2_cap := Int.mul_le_mul (aq_val ▸ aq_cap) q_cap q_nonneg
    (by decide : 0 ≤ 2 * scale * 252)
  obtain ⟨aq2, aq2_call, aq2_val⟩ := mul_result aq q aq2_nonneg
    (aq2_cap.trans (by rw [I128.max_eq]; decide))
  obtain ⟨x, x_call, x_val⟩ := div_result aq2 4#i128 (aq2_val ▸ aq2_nonneg) (by decide)
  change x.val = aq2.val / 4 at x_val
  have x_nonneg : 0 ≤ x.val := by rw [x_val]; exact Int.ediv_nonneg (aq2_val ▸ aq2_nonneg) (by decide)
  have x_exact : x.val = 4 * a.val * (bin.val : Int)^2 := by
    rw [x_val, aq2_val, aq_val, q_val, i_val]
    rw [show a.val * ((bin.val : Int) * 4) * ((bin.val : Int) * 4) =
      (4 * a.val * (bin.val : Int)^2) * 4 by ring, Int.mul_ediv_cancel _ (by decide)]
  obtain ⟨r, r_call, r_val, r_nonneg, r_cap⟩ := spec_imp_exists (decay_fixed_exact x x_nonneg)
  obtain ⟨s, s_call, s_val, s_nonneg, s_cap⟩ := spec_imp_exists (square_step r r_nonneg r_cap)
  obtain ⟨out, out_call, out_val, out_nonneg, out_cap⟩ :=
    spec_imp_exists (square_step s s_nonneg s_cap)
  simp only [kernel.bin_decay, kernel.HeatRows.WIDTH, i_call, bind_tc_ok, q_call,
    aq_call, aq2_call, x_call, r_call]
  rw [← bind_assoc, s_call, bind_tc_ok, out_call, spec_ok]
  exact ⟨by rw [out_val, s_val, r_val, x_exact, decayWord, quarterWord], out_nonneg, out_cap⟩

end NavierStokes3NormalHeatDecayCapture

/-- info: 'NavierStokes3NormalHeatDecayCapture.bin_decay_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3NormalHeatDecayCapture.bin_decay_exact

/-- info: 'NavierStokes3NormalHeatDecayCapture.decay_fixed_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3NormalHeatDecayCapture.decay_fixed_exact
