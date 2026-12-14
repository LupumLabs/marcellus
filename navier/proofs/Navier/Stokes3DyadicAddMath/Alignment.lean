import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Navier.Stokes3DyadicAddMath

/-- The finite signed mantissa range of a nonzero native dyadic. -/
def NormalMantissa (m : ℤ) : Prop := 2 ^ 119 ≤ m.natAbs ∧ m.natAbs < 2 ^ 120

def FitsI128 (m : ℤ) : Prop := -(2 ^ 127) ≤ m ∧ m < 2 ^ 127

def Fractions (sticky : Bool) (f : ℚ) : Prop :=
  0 ≤ f ∧ f < 1 ∧ (sticky = true ↔ 0 < f)

def signed (negative : Bool) (x : ℚ) : ℚ := if negative then -x else x

def dyadicValue (m e : ℤ) : ℚ := (m : ℚ) * (2 : ℚ) ^ e

/-- The saturating right-shift path of the native add alignment. -/
def alignedFloor (m : ℤ) (drop : ℕ) : ℤ :=
  if 127 ≤ drop then (if m < 0 then -1 else 0) else m >>> drop

def alignedSticky (m : ℤ) (drop : ℕ) : Bool :=
  if 127 ≤ drop then true else decide ((alignedFloor m drop <<< drop) ≠ m)

private theorem abs_window {m : ℤ} (h : NormalMantissa m) :
    -(2 ^ 120) < m ∧ m < 2 ^ 120 ∧ m ≠ 0 := by
  unfold NormalMantissa at h
  norm_num at h ⊢
  omega

private theorem pow_pos_int (n : ℕ) : 0 < (2 : ℤ) ^ n := pow_pos (by decide) _

private theorem large_drop (m : ℤ) (drop : ℕ) (normal : NormalMantissa m)
    (large : 127 ≤ drop) :
    alignedFloor m drop = m / 2 ^ drop ∧ m % ((2 : ℤ) ^ drop) ≠ 0 := by
  obtain ⟨mLo, mHi, mNZ⟩ := abs_window normal
  have pLo : (2 : ℤ) ^ 120 ≤ 2 ^ drop := pow_le_pow_right₀ (by decide) (by omega)
  have q : alignedFloor m drop = m / 2 ^ drop := by
    rw [alignedFloor, if_pos large]
    split_ifs with negative
    · exact (Int.ediv_eq_neg_one_of_neg_of_le negative (by omega)).symm
    · exact (Int.ediv_eq_zero_of_lt (by omega) (mHi.trans_le pLo)).symm
  refine ⟨q, ?_⟩
  intro lost
  have exactMul := Int.emod_add_ediv_mul m ((2 : ℤ) ^ drop)
  rw [lost, Int.zero_add, ← q, alignedFloor, if_pos large] at exactMul
  split_ifs at exactMul
  · rw [neg_one_mul] at exactMul
    omega
  · rw [zero_mul] at exactMul
    exact mNZ exactMul.symm

/-- The source's saturated floor and its lost-bit flag have exact signed meaning. -/
theorem aligned_floor_sticky (m : ℤ) (drop : ℕ) (normal : NormalMantissa m) :
    alignedFloor m drop = m / 2 ^ drop ∧
      (alignedSticky m drop = true ↔ m % ((2 : ℤ) ^ drop) ≠ 0) := by
  by_cases h : 127 ≤ drop
  · obtain ⟨q, lost⟩ := large_drop m drop normal h
    exact ⟨q, by simp [alignedSticky, h, lost]⟩
  · have q : alignedFloor m drop = m / 2 ^ drop := by
      rw [alignedFloor, if_neg h, Int.shiftRight_eq_div_pow]
      norm_cast
    refine ⟨q, ?_⟩
    rw [alignedSticky, if_neg h, decide_eq_true_eq, Int.shiftLeft_eq, q]
    have exactMul := Int.emod_add_ediv_mul m ((2 : ℤ) ^ drop)
    omega

/-- Both the right-shifted word and the reconstructed floor fit the native mantissa register. -/
theorem aligned_floor_fit (m : ℤ) (drop : ℕ) (normal : NormalMantissa m) :
    FitsI128 (alignedFloor m drop) ∧ FitsI128 (alignedFloor m drop <<< drop) ∨ 127 ≤ drop := by
  by_cases h : 127 ≤ drop
  · exact Or.inr h
  · left
    obtain ⟨mLo, mHi, _⟩ := abs_window normal
    obtain ⟨q, _⟩ := aligned_floor_sticky m drop normal
    have pPos := pow_pos_int drop
    have qLo : -(2 ^ 120) ≤ m / (2 : ℤ) ^ drop := by
      rw [Int.le_ediv_iff_mul_le pPos]
      have hh : (-(2 ^ 120) : ℤ) * 1 ≤ m := by simpa using mLo.le
      exact (mul_le_mul_of_nonpos_left (by omega : 1 ≤ (2 : ℤ)^drop)
        (by decide : (-(2 ^ 120) : ℤ) ≤ 0)).trans hh
    have qHi : m / (2 : ℤ) ^ drop < 2 ^ 120 := by
      rw [Int.ediv_lt_iff_lt_mul pPos]
      have hh : m < (2 ^ 120 : ℤ) * 1 := by simpa using mHi
      exact hh.trans_le (mul_le_mul_of_nonneg_left (by omega : 1 ≤ (2 : ℤ)^drop)
        (by decide : (0 : ℤ) ≤ 2 ^ 120))
    have pHi : (2 : ℤ) ^ drop ≤ 2 ^ 126 := pow_le_pow_right₀ (by decide) (by omega)
    have rem := Int.emod_nonneg m (ne_of_gt pPos)
    have remHi := Int.emod_lt_of_pos m pPos
    have exactMul := Int.emod_add_ediv_mul m ((2 : ℤ) ^ drop)
    rw [FitsI128, FitsI128, q, Int.shiftLeft_eq]
    norm_num at mLo mHi qLo qHi pHi ⊢
    omega

private theorem positive_drop_of_sticky (m : ℤ) (drop : ℕ) (normal : NormalMantissa m)
    (h : alignedSticky m drop = true) : 0 < drop := by
  have result := (aligned_floor_sticky m drop normal).2.mp h
  by_contra! bad
  have drop0 : drop = 0 := by omega
  simp [drop0] at result

private theorem sticky_floor_smaller (m : ℤ) (drop : ℕ) (normal : NormalMantissa m)
    (h : alignedSticky m drop = true) :
    -(2 ^ 119) ≤ alignedFloor m drop ∧ alignedFloor m drop < 2 ^ 119 := by
  obtain ⟨mLo, mHi, _⟩ := abs_window normal
  have pPos := pow_pos_int drop
  have pLo : (2 : ℤ) ≤ 2 ^ drop := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (positive_drop_of_sticky m drop normal h))
  rw [(aligned_floor_sticky m drop normal).1, Int.le_ediv_iff_mul_le pPos, Int.ediv_lt_iff_lt_mul pPos]
  constructor
  · have exact : (-(2 ^ 119) : ℤ) * 2 = -(2 ^ 120) := by decide
    exact (mul_le_mul_of_nonpos_left pLo (by decide : (-(2 ^ 119) : ℤ) ≤ 0)).trans
      (exact.symm ▸ mLo.le)
  · have exact : (2 ^ 119 : ℤ) * 2 = 2 ^ 120 := by decide
    exact (exact ▸ mHi).trans_le (mul_le_mul_of_nonneg_left pLo (by decide : (0 : ℤ) ≤ 2 ^ 119))

private theorem narrow_floor (m : ℤ) (drop : ℕ) (normal : NormalMantissa m) :
    -(2 ^ 120) ≤ alignedFloor m drop ∧ alignedFloor m drop < 2 ^ 120 := by
  cases drop with
  | zero =>
    have q := (aligned_floor_sticky m 0 normal).1
    rw [q, pow_zero, Int.ediv_one]
    exact ⟨(abs_window normal).1.le, (abs_window normal).2.1⟩
  | succ drop =>
    obtain ⟨mLo, mHi, _⟩ := abs_window normal
    have pPos := pow_pos_int (drop + 1)
    have pLo : 1 ≤ (2 : ℤ) ^ (drop + 1) := by omega
    rw [(aligned_floor_sticky m _ normal).1, Int.le_ediv_iff_mul_le pPos, Int.ediv_lt_iff_lt_mul pPos]
    exact ⟨(mul_le_mul_of_nonpos_left pLo (by decide : (-(2 ^ 120) : ℤ) ≤ 0)).trans
        (by simpa using mLo.le),
      (by simpa using mHi : m < (2 ^ 120 : ℤ) * 1).trans_le
        (mul_le_mul_of_nonneg_left pLo (by decide : (0 : ℤ) ≤ 2 ^ 120))⟩

private theorem convert_small_fraction (m : ℤ) (drop : ℕ) (normal : NormalMantissa m) :
    ∃ f : ℚ, Fractions (alignedSticky m drop) f ∧
      (m : ℚ) / (2 : ℚ) ^ drop = (alignedFloor m drop : ℚ) + f := by
  let p := (2 : ℤ) ^ drop
  let f := ((m % p : ℤ) : ℚ) / (p : ℚ)
  have pPos : 0 < p := pow_pos_int drop
  have pPosQ : (0 : ℚ) < p := by exact_mod_cast pPos
  have zeroRem : 0 ≤ m % p := Int.emod_nonneg _ (ne_of_gt pPos)
  have smallRem : m % p < p := Int.emod_lt_of_pos _ pPos
  have zeroRemQ : (0 : ℚ) ≤ (m % p : ℤ) := by exact_mod_cast zeroRem
  have smallRemQ : ((m % p : ℤ) : ℚ) < (p : ℚ) := by exact_mod_cast smallRem
  have den : (p : ℚ) = (2 : ℚ) ^ drop := by dsimp only [p]; norm_cast
  have call := aligned_floor_sticky m drop normal
  refine ⟨f, ⟨div_nonneg zeroRemQ pPosQ.le, (div_lt_one pPosQ).mpr smallRemQ, ?_⟩, ?_⟩
  · dsimp only [f]
    rw [call.2, div_pos_iff_of_pos_right pPosQ, Int.cast_pos]
    exact ⟨fun h => lt_of_le_of_ne zeroRem h.symm, ne_of_gt⟩
  · have decomp : ((m % p : ℤ) : ℚ) + (alignedFloor m drop : ℚ) * (p : ℚ) = (m : ℚ) := by
      have divided : alignedFloor m drop = m / p := call.1
      rw [divided]
      exact_mod_cast (Int.emod_add_ediv_mul m p)
    dsimp only [f]
    rw [← den]
    apply (div_eq_iff (ne_of_gt pPosQ)).2
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt pPosQ), add_comm]
    exact decomp.symm

def target (bigExponent smallExponent : ℤ) : ℤ :=
  max smallExponent (bigExponent - 6)

def liftAmount (bigExponent smallExponent : ℤ) : ℤ :=
  bigExponent - target bigExponent smallExponent

def dropAmount (bigExponent smallExponent : ℤ) : ℤ :=
  target bigExponent smallExponent - smallExponent

def roundedInput (big small eb es : ℤ) : ℤ :=
  (big <<< (liftAmount eb es).toNat) + alignedFloor small (dropAmount eb es).toNat

def stickyInput (small eb es : ℤ) : Bool :=
  alignedSticky small (dropAmount eb es).toNat

/-- The ordering selects a left shift in [0,6] and an unsigned drop. -/
theorem shift_amounts (eb es : ℤ) (ordered : es ≤ eb) :
    0 ≤ liftAmount eb es ∧ liftAmount eb es ≤ 6 ∧ 0 ≤ dropAmount eb es := by
  unfold liftAmount dropAmount target
  have tlo : eb - 6 ≤ max es (eb - 6) := le_max_right _ _
  have thi : max es (eb - 6) ≤ eb := max_le ordered (by omega)
  have ts : es ≤ max es (eb - 6) := le_max_left _ _
  omega

private theorem full_lift_of_drop_pos (eb es : ℤ) (h : 0 < dropAmount eb es) :
    liftAmount eb es = 6 := by
  unfold liftAmount dropAmount target at *
  by_cases alo : eb - 6 ≤ es
  · rw [max_eq_left alo] at h
    omega
  · rw [max_eq_right (le_of_not_ge alo)]
    omega

private theorem six_bits (n : ℕ) (h : n ≤ 6) : (2 : ℤ) ^ n ≤ 64 :=
  pow_le_pow_right₀ (by decide) h

private theorem lifted_word (big eb es : ℤ) (normal : NormalMantissa big) (ordered : es ≤ eb) :
    -(2 ^ 126) < big <<< (liftAmount eb es).toNat ∧
      big <<< (liftAmount eb es).toNat < 2 ^ 126 := by
  obtain ⟨bigLo, bigHi, _⟩ := abs_window normal
  obtain ⟨liftLo, liftHi, _⟩ := shift_amounts eb es ordered
  have nHi : (liftAmount eb es).toNat ≤ 6 := by omega
  have pHi := six_bits _ nHi
  have pPos : 0 < (2 : ℤ)^((liftAmount eb es).toNat) := pow_pos_int _
  rw [Int.shiftLeft_eq]
  have pLo := mul_le_mul_of_nonpos_left pHi (by decide : (-(2 ^ 120) : ℤ) ≤ 0)
  have pp := mul_le_mul_of_nonneg_left pHi (by decide : (0 : ℤ) ≤ 2 ^ 120)
  have loConst : (-(2 ^ 120) : ℤ) * 64 = -(2 ^ 126) := by decide
  have hiConst : (2 ^ 120 : ℤ) * 64 = 2 ^ 126 := by decide
  rw [loConst] at pLo
  rw [hiConst] at pp
  refine ⟨?_, ?_⟩
  · apply lt_of_le_of_lt pLo (mul_lt_mul_of_pos_right bigLo pPos)
  · exact (mul_lt_mul_of_pos_right bigHi pPos).trans_le pp

/-- The lifted operand, raw sum, and its negated magnitude fit signed 128-bit arithmetic. -/
theorem aligned_sum_fit (big small eb es : ℤ) (bigNorm : NormalMantissa big)
    (smallNorm : NormalMantissa small) (ordered : es ≤ eb) :
    FitsI128 (big <<< (liftAmount eb es).toNat) ∧
      -(2 ^ 127) < roundedInput big small eb es ∧ roundedInput big small eb es < 2 ^ 127 := by
  obtain ⟨lLo, lHi⟩ := lifted_word big eb es bigNorm ordered
  obtain ⟨sLo, sHi⟩ := narrow_floor small (dropAmount eb es).toNat smallNorm
  unfold FitsI128 roundedInput
  norm_num at lLo lHi sLo sHi ⊢
  omega

/-- Inexact alignment forces exactly six lift bits, so cancellation leaves ample magnitude. -/
theorem sticky_sum_large (big small eb es : ℤ) (bigNorm : NormalMantissa big)
    (smallNorm : NormalMantissa small) (h : stickyInput small eb es = true) :
    2 ^ 124 + 1 ≤ (roundedInput big small eb es).natAbs := by
  let drop := (dropAmount eb es).toNat
  have sticky : alignedSticky small drop = true := h
  have pos : 0 < drop := positive_drop_of_sticky _ _ smallNorm sticky
  have dropPos : 0 < dropAmount eb es := by
    dsimp only [drop] at pos
    omega
  have hlift := full_lift_of_drop_pos eb es dropPos
  obtain ⟨floorLo, floorHi⟩ := sticky_floor_smaller _ _ smallNorm sticky
  obtain ⟨bigLo, _⟩ := bigNorm
  have bigSplit : big ≤ -(2 ^ 119) ∨ 2 ^ 119 ≤ big := by
    norm_num at bigLo ⊢
    omega
  unfold roundedInput
  rw [hlift, Int.shiftLeft_eq]
  change 2 ^ 124 + 1 ≤ (big * 64 + alignedFloor small drop).natAbs
  norm_num at bigSplit floorLo floorHi ⊢
  omega

private theorem split_at_target (big small eb es : ℤ) (smallNorm : NormalMantissa small)
    (ordered : es ≤ eb) :
    ∃ f : ℚ, Fractions (stickyInput small eb es) f ∧
      dyadicValue big eb + dyadicValue small es =
        ((roundedInput big small eb es : ℚ) + f) * (2 : ℚ) ^ target eb es := by
  let lift := (liftAmount eb es).toNat
  let drop := (dropAmount eb es).toNat
  obtain ⟨lift0, _, drop0⟩ := shift_amounts eb es ordered
  obtain ⟨f, frac, smallEq⟩ := convert_small_fraction small drop smallNorm
  refine ⟨f, frac, ?_⟩
  have eb' : eb = target eb es + (lift : ℤ) := by
    rw [show (lift : ℤ) = liftAmount eb es from Int.toNat_of_nonneg lift0]
    unfold liftAmount
    omega
  have es' : es = target eb es - (drop : ℤ) := by
    rw [show (drop : ℤ) = dropAmount eb es from Int.toNat_of_nonneg drop0]
    unfold dropAmount
    omega
  have twoNZ : (2 : ℚ) ≠ 0 := by decide
  have bigScale : (2 : ℚ) ^ eb = (2 : ℚ)^target eb es * (2 : ℚ)^lift := by
    conv_lhs => rw [eb', zpow_add₀ twoNZ, zpow_natCast]
  have smallScale : (2 : ℚ) ^ es = (2 : ℚ)^target eb es / (2 : ℚ)^drop := by
    conv_lhs => rw [es', zpow_sub₀ twoNZ, zpow_natCast]
  unfold dyadicValue
  calc
    _ = (big : ℚ) * ((2 : ℚ) ^ target eb es * (2 : ℚ)^lift) +
        (small : ℚ) * ((2 : ℚ) ^ target eb es / (2 : ℚ)^drop) := by
      rw [bigScale, smallScale]
    _ = (((big : ℚ) * (2 : ℚ)^lift) + (small : ℚ) / (2 : ℚ)^drop) *
        (2 : ℚ) ^ target eb es := by ring
    _ = _ := by
      rw [smallEq, roundedInput, Int.shiftLeft_eq, Int.cast_add, Int.cast_mul, Int.cast_pow]
      change ((big : ℚ) * (2 : ℚ)^lift + ((alignedFloor small drop : ℚ) + f)) *
          (2 : ℚ)^target eb es =
        ((big : ℚ) * (2 : ℚ)^lift + (alignedFloor small drop : ℚ) + f) * (2 : ℚ)^target eb es
      ring

def roundMagnitude (sum : ℤ) (sticky : Bool) : ℕ :=
  if sum < 0 ∧ sticky = true then sum.natAbs - 1 else sum.natAbs

private theorem complement_fraction (n : ℤ) (sticky : Bool) (f : ℚ)
    (hf : Fractions sticky f) :
    ∃ g : ℚ, Fractions sticky g ∧
      signed (decide (n < 0)) ((roundMagnitude n sticky : ℚ) + g) = (n : ℚ) + f := by
  by_cases hn : n < 0
  · have absI : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos hn.le
    have absQ : (n.natAbs : ℚ) = -(n : ℚ) := by
      rw [← Int.cast_natCast, absI, Int.cast_neg]
    have oneLe : 1 ≤ n.natAbs := by omega
    cases sticky
    · have notPos : ¬ 0 < f := fun h => Bool.false_ne_true (hf.2.2.mpr h)
      have f0 : f = 0 := le_antisymm (le_of_not_gt notPos) hf.1
      refine ⟨0, by simp [Fractions], ?_⟩
      simp [signed, hn, roundMagnitude, absQ, f0]
    · have fpos : 0 < f := hf.2.2.mp rfl
      refine ⟨1-f, ⟨by linarith [hf.2.1], by linarith, ?_⟩, ?_⟩
      · simp [sub_pos.mpr hf.2.1]
      · simp only [signed, hn, decide_true, if_true, roundMagnitude, and_self,
          Nat.cast_sub oneLe, Nat.cast_one, absQ]
        ring
  · have absI : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg (le_of_not_gt hn)
    have absQ : (n.natAbs : ℚ) = (n : ℚ) := by rw [← Int.cast_natCast, absI]
    exact ⟨f, hf, by simp [signed, hn, roundMagnitude, absQ]⟩

/-- Every nonzero aligned input admits the exact low-word rounding contract.
The sign and complement are the two native arguments of the round call. -/
theorem add_round_input (big small eb es : ℤ) (bigNorm : NormalMantissa big)
    (smallNorm : NormalMantissa small) (ordered : es ≤ eb) :
    let n := roundedInput big small eb es
    let sticky := stickyInput small eb es
    let m := roundMagnitude n sticky
    m < 2 ^ 127 ∧ (sticky = true → 2 ^ 124 ≤ m) ∧
      ∃ f : ℚ, Fractions sticky f ∧
        dyadicValue big eb + dyadicValue small es =
          signed (decide (n < 0)) ((m : ℚ) + f) * (2 : ℚ) ^ target eb es := by
  dsimp only
  obtain ⟨_, nLo, nHi⟩ := aligned_sum_fit big small eb es bigNorm smallNorm ordered
  have mHi : (roundedInput big small eb es).natAbs < 2 ^ 127 := by
    norm_num at nLo nHi ⊢
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold roundMagnitude
    split
    · exact (Nat.sub_le _ _).trans_lt mHi
    · exact mHi
  · intro h
    have mLo := sticky_sum_large big small eb es bigNorm smallNorm h
    unfold roundMagnitude
    split <;> omega
  · obtain ⟨f, hf, feq⟩ := split_at_target big small eb es smallNorm ordered
    obtain ⟨g, hg, geq⟩ := complement_fraction (roundedInput big small eb es) _ f hf
    exact ⟨g, hg, by rw [geq, feq]⟩

/-- Every exponent intermediate before the final packing cast has ample I64 headroom. -/
theorem alignment_exponent_bounds (eb es : ℤ) (ordered : es ≤ eb)
    (lo : -(2 ^ 31) ≤ es) (hi : eb < 2 ^ 31) :
    -(2 ^ 31) ≤ target eb es ∧ target eb es < 2 ^ 31 ∧
    0 ≤ dropAmount eb es ∧ dropAmount eb es < 2 ^ 32 ∧ 0 ≤ liftAmount eb es ∧ liftAmount eb es ≤ 6 := by
  obtain ⟨l0, lHi, d0⟩ := shift_amounts eb es ordered
  have lower : es ≤ target eb es := le_max_left _ _
  have upper : target eb es ≤ eb := max_le ordered (by omega)
  unfold dropAmount at *
  norm_num at lo hi ⊢
  omega

/-- info: 'Navier.Stokes3DyadicAddMath.aligned_floor_sticky' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aligned_floor_sticky

/-- info: 'Navier.Stokes3DyadicAddMath.aligned_floor_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aligned_floor_fit

/-- info: 'Navier.Stokes3DyadicAddMath.alignment_exponent_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms alignment_exponent_bounds

/-- info: 'Navier.Stokes3DyadicAddMath.add_round_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms add_round_input

end Navier.Stokes3DyadicAddMath
