import Navier.Stokes3DyadicProductCapture.ProductRound
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Order.Defs.LinearOrder

open Aeneas Aeneas.Std Result

namespace NavierStokes3DyadicProductCapture

open NavierStokes3DyadicShiftCapture (NormalizedWord value)

open cartesian.stokes3.certificate
open cartesian.stokes3.certificate.dyadic

private def M (x : dyadic.Dyadic) : ℚ :=
  (x.mantissa.val.natAbs : ℚ) * (2 : ℚ) ^ x.exponent.val

private def signWord (m : I128) : I128 :=
  if m.val < 0 then (-1)#i128 else if m.val = 0 then 0#i128 else 1#i128

private theorem signWord_val (m : I128) :
    (signWord m).val = if m.val < 0 then -1 else if m.val = 0 then 0 else 1 := by
  unfold signWord
  split
  · decide
  · split <;> decide

private theorem absWord_val (m : I128) :
    (⟨BitVec.ofNat 128 m.val.natAbs⟩ : U128).val = m.val.natAbs := by
  change (BitVec.ofNat 128 m.val.natAbs).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h : -170141183460469231731687303715884105728 ≤ m.val ∧
      m.val < 170141183460469231731687303715884105728 := m.hBounds
  norm_num
  omega

private theorem value_neg (x : dyadic.Dyadic) (h : x.mantissa.val < 0) : value x = -M x := by
  unfold value M
  rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos h.le, Int.cast_neg, neg_mul, neg_neg]

private theorem value_nonneg (x : dyadic.Dyadic) (h : 0 ≤ x.mantissa.val) : value x = M x := by
  unfold value M
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg h]

private theorem value_lt_zero (x : dyadic.Dyadic) : value x < 0 ↔ x.mantissa.val < 0 := by
  have positive : 0 < (2 : ℚ) ^ x.exponent.val := zpow_pos (by decide) _
  rw [value, ← Int.cast_lt_zero (R := ℚ)]
  exact ⟨fun h => lt_of_not_ge (fun hn => h.not_ge (mul_nonneg hn positive.le)),
    fun h => mul_neg_of_neg_of_pos h positive⟩

private theorem zero_lt_value (x : dyadic.Dyadic) : 0 < value x ↔ 0 < x.mantissa.val := by
  have positive : 0 < (2 : ℚ) ^ x.exponent.val := zpow_pos (by decide) _
  rw [value, mul_pos_iff_of_pos_right positive, Int.cast_pos]

theorem value_nonnegative_iff (x : dyadic.Dyadic) : 0 ≤ value x ↔ 0 ≤ x.mantissa.val := by
  rw [← not_lt, ← not_lt, value_lt_zero]

theorem value_nonpositive_iff (x : dyadic.Dyadic) : value x ≤ 0 ↔ x.mantissa.val ≤ 0 := by
  rw [← not_lt, ← not_lt, zero_lt_value]

private theorem value_zero (x : dyadic.Dyadic) (h : x.mantissa.val = 0) : value x = 0 := by
  simp [value, h]

private theorem mantissa_window (x : dyadic.Dyadic)
    (norm : NormalizedWord x.mantissa x.exponent) (nz : x.mantissa.val ≠ 0) :
    (2 : ℚ)^119 ≤ (x.mantissa.val.natAbs : ℚ) ∧ (x.mantissa.val.natAbs : ℚ) < (2 : ℚ)^120 := by
  rw [NormalizedWord, if_neg nz] at norm
  exact ⟨by exact_mod_cast norm.1, by exact_mod_cast norm.2⟩

private theorem M_lt_of_exponents (x y : dyadic.Dyadic)
    (xn : NormalizedWord x.mantissa x.exponent) (yn : NormalizedWord y.mantissa y.exponent)
    (xz : x.mantissa.val ≠ 0) (yz : y.mantissa.val ≠ 0) (e : x.exponent.val < y.exponent.val) :
    M x < M y := by
  obtain ⟨_, xhi⟩ := mantissa_window x xn xz
  obtain ⟨ylo, _⟩ := mantissa_window y yn yz
  have pow2 : 0 < (2 : ℚ) ^ x.exponent.val := zpow_pos (by decide) _
  have powShift : 2 * (2 : ℚ) ^ x.exponent.val ≤ (2 : ℚ) ^ y.exponent.val := by
    have h := zpow_le_zpow_right₀ (by decide : (1 : ℚ) ≤ 2)
      (show x.exponent.val + 1 ≤ y.exponent.val by omega)
    rwa [zpow_add₀ (by decide : (2 : ℚ) ≠ 0), zpow_one, mul_comm] at h
  calc
    M x < (2 : ℚ)^120 * (2 : ℚ)^x.exponent.val := mul_lt_mul_of_pos_right xhi pow2
    _ = (2 : ℚ)^119 * (2 * (2 : ℚ)^x.exponent.val) := by
      change (2 : ℚ) ^ (119 + 1 : Nat) * _ = _
      rw [pow_succ, mul_assoc]
    _ ≤ (2 : ℚ)^119 * (2 : ℚ)^y.exponent.val :=
      mul_le_mul_of_nonneg_left powShift (by positivity)
    _ ≤ M y := mul_le_mul_of_nonneg_right ylo (zpow_pos (by decide) _).le

private theorem compare_reverse (a b : ℚ) :
    NavierStokes3DyadicProductCapture.core.cmp.Ordering.reverse (compare a b) = ok (compare b a) := by
  rcases lt_trichotomy a b with h | h | h
  · rw [compare_lt_iff_lt.mpr h, compare_gt_iff_gt.mpr h]
    rfl
  · subst b
    rw [compare_eq_iff_eq.mpr rfl]
    rfl
  · rw [compare_gt_iff_gt.mpr h, compare_lt_iff_lt.mpr h]
    rfl

private theorem compare_neg_both (a b : ℚ) : compare (-a) (-b) = compare b a := by
  rcases lt_trichotomy a b with h | h | h
  · rw [compare_gt_iff_gt.mpr (neg_lt_neg h), compare_gt_iff_gt.mpr h]
  · subst b
    rw [compare_eq_iff_eq.mpr (rfl : -a = -a), compare_eq_iff_eq.mpr (rfl : a = a)]
  · rw [compare_lt_iff_lt.mpr (neg_lt_neg h), compare_lt_iff_lt.mpr h]

private theorem abs_cmp_same_exp (x y : dyadic.Dyadic) (e : x.exponent.val = y.exponent.val) :
    compare x.mantissa.val.natAbs y.mantissa.val.natAbs = compare (M x) (M y) := by
  have positive : 0 < (2 : ℚ)^y.exponent.val := zpow_pos (by decide) _
  unfold M
  rw [e]
  rcases lt_trichotomy x.mantissa.val.natAbs y.mantissa.val.natAbs with h | h | h
  · rw [Nat.compare_eq_lt.mpr h, compare_lt_iff_lt.mpr
      (mul_lt_mul_of_pos_right (by exact_mod_cast h) positive)]
  · rw [h]
    rw [Nat.compare_eq_eq.mpr rfl, compare_eq_iff_eq.mpr rfl]
  · rw [Nat.compare_eq_gt.mpr h, compare_gt_iff_gt.mpr
      (mul_lt_mul_of_pos_right (by exact_mod_cast h) positive)]

private theorem compare_magnitude (x y : dyadic.Dyadic)
    (xn : NormalizedWord x.mantissa x.exponent) (yn : NormalizedWord y.mantissa y.exponent)
    (xz : x.mantissa.val ≠ 0) (yz : y.mantissa.val ≠ 0) :
    (match compare x.exponent.val y.exponent.val with
    | .lt => ok Ordering.lt
    | .eq => do
      let a ← core.num.I128.unsigned_abs x.mantissa
      let b ← core.num.I128.unsigned_abs y.mantissa
      ok (core.cmp.impls.OrdU128.cmp a b)
    | .gt => ok Ordering.gt) = ok (compare (M x) (M y)) := by
  rcases lt_trichotomy x.exponent.val y.exponent.val with h | h | h
  · rw [Int.compare_eq_lt.mpr h, compare_lt_iff_lt.mpr (M_lt_of_exponents x y xn yn xz yz h)]
  · rw [Int.compare_eq_eq.mpr h]
    simp only [core.num.I128.unsigned_abs, bind_tc_ok, core.cmp.impls.OrdU128.cmp, absWord_val,
      abs_cmp_same_exp x y h]
  · rw [Int.compare_eq_gt.mpr h, compare_gt_iff_gt.mpr (M_lt_of_exponents y x yn xn yz xz h)]

private theorem compare_signed_magnitude (x y : dyadic.Dyadic)
    (xn : NormalizedWord x.mantissa x.exponent) (yn : NormalizedWord y.mantissa y.exponent)
    (xz : x.mantissa.val ≠ 0) (yz : y.mantissa.val ≠ 0)
    (matchSign : x.mantissa.val < 0 ↔ y.mantissa.val < 0) :
    (do
      let magnitude ← (match compare x.exponent.val y.exponent.val with
      | .lt => ok Ordering.lt
      | .eq => do
        let a ← core.num.I128.unsigned_abs x.mantissa
        let b ← core.num.I128.unsigned_abs y.mantissa
        ok (core.cmp.impls.OrdU128.cmp a b)
      | .gt => ok Ordering.gt)
      let b ← dyadic.Dyadic.is_negative x
      if b then core.cmp.Ordering.reverse magnitude else ok magnitude) = ok (compare (value x) (value y)) := by
  rw [compare_magnitude x y xn yn xz yz, bind_tc_ok]
  by_cases htt : x.mantissa.val < 0
  · have hy := matchSign.mp htt
    have xb : x.mantissa < 0#i128 := (IScalar.lt_equiv _ _).mpr htt
    simp only [dyadic.Dyadic.is_negative, xb, decide_true, bind_tc_ok, if_true,
      value_neg x htt, value_neg y hy, compare_neg_both]
    exact compare_reverse _ _
  · have hyy : ¬ y.mantissa.val < 0 := fun hx => htt (matchSign.mpr hx)
    have xb : ¬ x.mantissa < 0#i128 := fun hx => htt ((IScalar.lt_equiv _ _).1 hx)
    simp only [dyadic.Dyadic.is_negative, xb, decide_false, bind_tc_ok, Bool.false_eq_true, if_false,
      value_nonneg x (le_of_not_gt htt), value_nonneg y (le_of_not_gt hyy)]

private theorem zero_normalized (x : dyadic.Dyadic)
    (xn : NormalizedWord x.mantissa x.exponent) (z : x.mantissa.val = 0) :
    x = dyadic.Dyadic.ZERO := by
  have m : x.mantissa = 0#i128 := IScalar.eq_of_val_eq z
  have e : x.exponent = 0#i32 := IScalar.eq_of_val_eq (by
    rw [NormalizedWord, if_pos z] at xn
    exact xn)
  rw [dyadic.Dyadic.ZERO.eq_def]
  cases x
  congr

private theorem cmp_self (x : dyadic.Dyadic) : dyadic.Dyadic.Insts.CoreCmpOrd.cmp x x = ok Ordering.eq := by
  unfold dyadic.Dyadic.Insts.CoreCmpOrd.cmp
  simp only [OrdDyadic.cmp.closure.Insts.CoreOpsFunctionFnTupleSharedDyadicI128.call,
    core.num.I128.signum, core.num.I128.unsigned_abs, bind_tc_ok, lift,
    core.cmp.impls.OrdI128.cmp, core.cmp.impls.OrdI32.cmp, core.cmp.impls.OrdU128.cmp,
    Int.compare_eq_eq.mpr rfl, Nat.compare_eq_eq.mpr rfl, dyadic.Dyadic.is_negative]
  split <;> rfl

private theorem magnitude_when_signs_equal (x y : dyadic.Dyadic)
    (xn : NormalizedWord x.mantissa x.exponent) (yn : NormalizedWord y.mantissa y.exponent)
    (xNZ : x.mantissa.val ≠ 0) (yNZ : y.mantissa.val ≠ 0)
    (matchSign : x.mantissa.val < 0 ↔ y.mantissa.val < 0)
    (sameSign : (signWord x.mantissa).val = (signWord y.mantissa).val) :
    dyadic.Dyadic.Insts.CoreCmpOrd.cmp x y = ok (compare (value x) (value y)) := by
  unfold dyadic.Dyadic.Insts.CoreCmpOrd.cmp
  have xModel : (if x.mantissa.val < 0 then (-1)#i128 else if x.mantissa.val = 0
      then 0#i128 else 1#i128) = signWord x.mantissa := rfl
  have yModel : (if y.mantissa.val < 0 then (-1)#i128 else if y.mantissa.val = 0
      then 0#i128 else 1#i128) = signWord y.mantissa := rfl
  simp only [OrdDyadic.cmp.closure.Insts.CoreOpsFunctionFnTupleSharedDyadicI128.call,
    core.num.I128.signum, bind_tc_ok, lift, xModel, yModel, core.cmp.impls.OrdI128.cmp,
    Int.compare_eq_eq.mpr sameSign, core.cmp.impls.OrdI32.cmp]
  exact compare_signed_magnitude x y xn yn xNZ yNZ matchSign

private theorem compare_signs (x y : dyadic.Dyadic)
    (wordLt : (signWord x.mantissa).val < (signWord y.mantissa).val) :
    dyadic.Dyadic.Insts.CoreCmpOrd.cmp x y = ok Ordering.lt ∧
    dyadic.Dyadic.Insts.CoreCmpOrd.cmp y x = ok Ordering.gt := by
  have cmpLT := Int.compare_eq_lt.mpr wordLt
  have cmpGT := Int.compare_eq_gt.mpr wordLt
  unfold dyadic.Dyadic.Insts.CoreCmpOrd.cmp
  have xModel : (if x.mantissa.val < 0 then (-1)#i128 else if x.mantissa.val = 0
      then 0#i128 else 1#i128) = signWord x.mantissa := rfl
  have yModel : (if y.mantissa.val < 0 then (-1)#i128 else if y.mantissa.val = 0
      then 0#i128 else 1#i128) = signWord y.mantissa := rfl
  simp only [OrdDyadic.cmp.closure.Insts.CoreOpsFunctionFnTupleSharedDyadicI128.call,
    core.num.I128.signum, bind_tc_ok, lift, xModel, yModel, core.cmp.impls.OrdI128.cmp, cmpLT, cmpGT,
    and_self]

/-- The actual lexicographic mantissa/exponent comparison orders exact normalized values. -/
theorem cmp_returns (x y : dyadic.Dyadic)
    (xn : NormalizedWord x.mantissa x.exponent) (yn : NormalizedWord y.mantissa y.exponent) :
    dyadic.Dyadic.Insts.CoreCmpOrd.cmp x y = ok (compare (value x) (value y)) := by
  have sx := signWord_val x.mantissa
  have sy := signWord_val y.mantissa
  have negX := (value_lt_zero x).2
  have negY := (value_lt_zero y).2
  have posX := (zero_lt_value x).2
  have posY := (zero_lt_value y).2
  have casesDiff : ∀ {a b : dyadic.Dyadic},
      (signWord a.mantissa).val < (signWord b.mantissa).val → value a < value b →
      dyadic.Dyadic.Insts.CoreCmpOrd.cmp a b = ok (compare (value a) (value b)) ∧
      dyadic.Dyadic.Insts.CoreCmpOrd.cmp b a = ok (compare (value b) (value a)) := by
    intro a b sub lt
    rw [compare_lt_iff_lt.mpr lt, compare_gt_iff_gt.mpr lt]
    exact compare_signs a b sub
  rcases lt_trichotomy x.mantissa.val 0 with xN | xZ | xP
  · rcases lt_trichotomy y.mantissa.val 0 with yN | yZ | yP
    · apply magnitude_when_signs_equal x y xn yn (ne_of_lt xN) (ne_of_lt yN)
        (iff_of_true xN yN)
      simp only [sx, sy, if_pos xN, if_pos yN]
    · exact (casesDiff (by rw [sx, sy, if_pos xN, if_neg (by omega), if_pos yZ]; decide)
        (by rw [value_zero y yZ]; exact negX xN)).1
    · exact (casesDiff (by rw [sx, sy, if_pos xN, if_neg (by omega), if_neg (by omega)]; decide)
        ((negX xN).trans (posY yP))).1
  · rcases lt_trichotomy y.mantissa.val 0 with yN | yZ | yP
    · exact (casesDiff (by rw [sy, sx, if_pos yN, if_neg (by omega), if_pos xZ]; decide)
        (by rw [value_zero x xZ]; exact negY yN)).2
    · rw [zero_normalized x xn xZ, zero_normalized y yn yZ, compare_eq_iff_eq.mpr rfl]
      exact cmp_self _
    · exact (casesDiff (by
        rw [sx, sy, if_neg (by omega), if_pos xZ, if_neg (by omega), if_neg (by omega)]; decide)
        (by rw [value_zero x xZ]; exact posY yP)).1
  · rcases lt_trichotomy y.mantissa.val 0 with yN | yZ | yP
    · exact (casesDiff (by rw [sy, sx, if_pos yN, if_neg (by omega), if_neg (by omega)]; decide)
        ((negY yN).trans (posX xP))).2
    · exact (casesDiff (by
        rw [sy, sx, if_neg (by omega), if_pos yZ, if_neg (by omega), if_neg (by omega)]; decide)
        (by rw [value_zero y yZ]; exact posX xP)).2
    · apply magnitude_when_signs_equal x y xn yn (ne_of_gt xP) (ne_of_gt yP)
        (iff_of_false (not_lt_of_gt xP) (not_lt_of_gt yP))
      rw [sx, sy, if_neg (not_lt_of_gt xP), if_neg (not_lt_of_gt yP),
        if_neg (ne_of_gt xP), if_neg (ne_of_gt yP)]

private abbrev ord := dyadic.Dyadic.Insts.CoreCmpOrd
private abbrev minCall := Aeneas.Std.core.cmp.Ord.min.trait_default ord
private abbrev maxCall := NavierStokes3DyadicProductCapture.core.cmp.Ord.max.default ord

private theorem lt_call (x y : dyadic.Dyadic)
    (xn : NormalizedWord x.mantissa x.exponent) (yn : NormalizedWord y.mantissa y.exponent) :
    ord.partialOrdInst.lt x y = ok (decide (value x < value y)) := by
  change core.cmp.PartialOrd.lt_body dyadic.Dyadic.Insts.CoreCmpPartialOrdDyadic.partial_cmp x y = _
  simp only [core.cmp.PartialOrd.lt_body, dyadic.Dyadic.Insts.CoreCmpPartialOrdDyadic.partial_cmp,
    cmp_returns x y xn yn, bind_tc_ok, Option.some.injEq, compare_lt_iff_lt]

theorem min_returns (x y : dyadic.Dyadic)
    (xn : NormalizedWord x.mantissa x.exponent) (yn : NormalizedWord y.mantissa y.exponent) :
    ∃ z, minCall x y = ok z ∧ NormalizedWord z.mantissa z.exponent ∧
      value z = min (value x) (value y) := by
  unfold minCall core.cmp.Ord.min.trait_default core.cmp.Ord.min.default core.cmp.Ord.min_body
  rw [lt_call x y xn yn, bind_tc_ok]
  by_cases h : value x < value y
  · exact ⟨x, by simp [h], xn, (min_eq_left h.le).symm⟩
  · exact ⟨y, by simp [h], yn, (min_eq_right (le_of_not_gt h)).symm⟩

theorem max_returns (x y : dyadic.Dyadic)
    (xn : NormalizedWord x.mantissa x.exponent) (yn : NormalizedWord y.mantissa y.exponent) :
    ∃ z, maxCall x y = ok z ∧ NormalizedWord z.mantissa z.exponent ∧
      value z = max (value x) (value y) := by
  unfold maxCall NavierStokes3DyadicProductCapture.core.cmp.Ord.max.default
    Aeneas.Std.core.cmp.Ord.max.default core.cmp.Ord.max_body
  rw [lt_call x y xn yn, bind_tc_ok]
  by_cases h : value x < value y
  · exact ⟨y, by simp [h], yn, (max_eq_right h.le).symm⟩
  · exact ⟨x, by simp [h], xn, (max_eq_left (le_of_not_gt h)).symm⟩

/-- info: 'NavierStokes3DyadicProductCapture.cmp_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cmp_returns

/-- info: 'NavierStokes3DyadicProductCapture.min_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms min_returns

/-- info: 'NavierStokes3DyadicProductCapture.max_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms max_returns

end NavierStokes3DyadicProductCapture
