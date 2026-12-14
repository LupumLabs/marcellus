import Navier.Stokes3MixedAppendCapture.Funs
import Navier.Stokes3MixedScanCapture.Input

/-! Exact checked words for the six shifts and the in-box test. -/

open Aeneas Aeneas.Std WP Result
open NavierStokes3MixedAppendCapture.cartesian.stokes3.certificate.observation.row

namespace NavierStokes3MixedAppendCapture

set_option autoImplicit false

abbrev Frequency := Array I64 3#usize
abbrev Shifts := Array Frequency 3#usize

open NavierStokes3MixedScanCapture (word mode index_word)

def shiftSign (index : Nat) : Int := if index % 2 = 0 then 1 else -1

def shiftedMode (j : Frequency) (s : Shifts) (index : Nat) (hi : index < 6) (a : Fin 3) : Int :=
  mode j a + shiftSign index * mode (word s ⟨index / 2, by omega⟩) a

private theorem make_mode (a b c : I64) (i : Fin 3) :
    mode (Array.make 3#usize [a,b,c]) i = ![a.val,b.val,c.val] i := by
  fin_cases i <;> rfl

theorem increment_word (x : I64) (upper : x.val ≤ 2^12) :
    ∃ y, x + 1#i64 = ok y ∧ y.val = x.val + 1 := by
  have low : I64.min ≤ x.val := by scalar_tac
  refine spec_imp_exists (I64.add_spec (x := x) (y := 1#i64) ?_ ?_)
  · change I64.min ≤ x.val + 1
    omega
  · rw [I64.max_eq]
    change x.val + 1 ≤ I64.rMax
    norm_num [I64.rMax] at upper ⊢
    omega

theorem negative_half (x : I64) (nonneg : 0 ≤ x.val) :
    ∃ negative, (-. x) = ok negative ∧ negative.val = -x.val := by
  have h : x.val ≠ IScalar.min .I64 := by
    rw [IScalar.min_IScalarTy_I64_eq, I64.min_eq]
    norm_num [I64.rMin]
    omega
  exact spec_imp_exists (HNeg.hNeg.step x h)

private theorem add_shift (x s sign : I64)
    (inputCap : |x.val| ≤ 2^12) (shiftCap : |s.val| ≤ 2^31) (signCap : |sign.val| = 1) :
    ∃ p y, sign * s = ok p ∧ p.val = sign.val * s.val ∧ x + p = ok y ∧
      y.val = x.val + sign.val * s.val := by
  have pCap : |sign.val * s.val| ≤ 2^31 := by rwa [abs_mul, signCap, one_mul]
  obtain ⟨plo, phi⟩ := abs_le.mp pCap
  obtain ⟨p, prod, exactP⟩ := spec_imp_exists
    (I64.mul_spec (x := sign) (y := s)
      (by rw [I64.min_eq]; norm_num [I64.rMin] at plo ⊢; omega)
      (by rw [I64.max_eq]; norm_num [I64.rMax] at phi ⊢; omega))
  obtain ⟨xlo, xhi⟩ := abs_le.mp inputCap
  obtain ⟨y, added, exactY⟩ := spec_imp_exists
    (I64.add_spec (x := x) (y := p)
      (by rw [I64.min_eq]; norm_num [I64.rMin] at xlo plo ⊢; omega)
      (by rw [I64.max_eq]; norm_num [I64.rMax] at xhi phi ⊢; omega))
  exact ⟨p, y, prod, exactP, added, by rw [exactY, exactP]⟩

/-- The emitted signed shift is exact in all three components. -/
theorem shifted_returns (j : Frequency) (s : Shifts) (index : Usize) (hi : index.val < 6)
    (inputCap : ∀ i, |mode j i| ≤ 2^12)
    (shiftCap : ∀ k i, |mode (word s k) i| ≤ 2^31) :
    mixed.shifted j s index ⦃ out => ∀ a, mode out a = shiftedMode j s index.val hi a ⦄ := by
  obtain ⟨r, remCall, remValue⟩ := spec_imp_exists (UScalar.rem_spec index (y := 2#usize) (by decide))
  obtain ⟨q, divCall, divValue⟩ := UScalar.div_spec index (y := 2#usize) (by decide)
  change r.val = index.val % 2 at remValue
  change q.val = index.val / 2 at divValue
  let k : Fin 3 := ⟨index.val / 2, by omega⟩
  let sign := if r = 0#usize then 1#i64 else (-1)#i64
  have signValue : sign.val = shiftSign index.val := by
    have zero : r = 0#usize ↔ index.val % 2 = 0 := by
      rw [← remValue]
      exact ⟨fun h => congrArg UScalar.val h, fun h => UScalar.eq_of_val_eq h⟩
    simp only [sign, shiftSign]
    split
    · rw [if_pos (zero.mp ‹_›)]
      rfl
    · rw [if_neg (mt zero.mpr ‹_›)]
      rfl
  have signCap : |sign.val| = 1 := by rw [signValue]; unfold shiftSign; split <;> decide
  obtain ⟨p0, y0, mul0, _, add0, val0⟩ := add_shift (word j 0) (word (word s k) 0) sign
    (inputCap 0) (shiftCap k 0) signCap
  obtain ⟨p1, y1, mul1, _, add1, val1⟩ := add_shift (word j 1) (word (word s k) 1) sign
    (inputCap 1) (shiftCap k 1) signCap
  obtain ⟨p2, y2, mul2, _, add2, val2⟩ := add_shift (word j 2) (word (word s k) 2) sign
    (inputCap 2) (shiftCap k 2) signCap
  have signCall : (if r = 0#usize then ok 1#i64 else ok (-1)#i64) = ok sign := by
    unfold sign
    split <;> rfl
  simp only [mixed.shifted, remCall, divCall, bind_tc_ok, signCall, index_word j 0#usize 0 rfl,
    index_word j 1#usize 1 rfl, index_word j 2#usize 2 rfl, index_word s q k divValue,
    index_word (word s k) 0#usize 0 rfl, index_word (word s k) 1#usize 1 rfl,
    index_word (word s k) 2#usize 2 rfl, mul0, add0, mul1, add1, mul2, add2, spec_ok]
  intro i
  rw [make_mode]
  fin_cases i
  · change y0.val = mode j 0 + shiftSign index.val * mode (word s k) 0
    simpa only [mode, signValue] using val0
  · change y1.val = mode j 1 + shiftSign index.val * mode (word s k) 1
    simpa only [mode, signValue] using val1
  · change y2.val = mode j 2 + shiftSign index.val * mode (word s k) 2
    simpa only [mode, signValue] using val2

/-- The emitted predicate excludes exactly the zero output. -/
theorem nonzero_returns (j : Frequency) :
    mixed.nonzero j = ok (decide (mode j ≠ 0)) := by
  have zero : mode j = 0 ↔ word j 0 = 0#i64 ∧ word j 1 = 0#i64 ∧ word j 2 = 0#i64 := by
    constructor
    · intro h
      exact ⟨IScalar.eq_of_val_eq (congrFun h 0), IScalar.eq_of_val_eq (congrFun h 1),
        IScalar.eq_of_val_eq (congrFun h 2)⟩
    · intro h
      funext i
      fin_cases i
      · exact congrArg IScalar.val h.1
      · exact congrArg IScalar.val h.2.1
      · exact congrArg IScalar.val h.2.2
  rw [mixed.nonzero]
  simp only [bind_tc_ok, index_word j 0#usize 0 rfl,
    index_word j 1#usize 1 rfl, index_word j 2#usize 2 rfl]
  by_cases x0 : word j 0 = 0#i64
  · have x : (word j 0 != 0#i64) = false := by simp [x0]
    rw [x]
    by_cases y0 : word j 1 = 0#i64
    · by_cases z0 : word j 2 = 0#i64 <;> simp [zero, x0, y0, z0]
    · have y : (word j 1 != 0#i64) = true := by simp [y0]
      simp [y, zero, y0]
  · have x : (word j 0 != 0#i64) = true := by simp [x0]
    simp [x, zero, x0]

def inBox (half : Frequency) (j : Fin 3 → Int) : Prop :=
  ∀ i, |j i| ≤ mode half i

/-- Direct coordinate comparisons are equivalent to the native absolute-value test. -/
theorem in_box_returns (j half : Frequency) (nonneg : ∀ i, 0 ≤ mode half i) :
    mixed.in_box j half ⦃ out => out = true ↔ inBox half (mode j) ⦄ := by
  obtain ⟨neg0, neg0Call, neg0Val⟩ := negative_half (word half 0) (nonneg 0)
  obtain ⟨neg1, neg1Call, neg1Val⟩ := negative_half (word half 1) (nonneg 1)
  obtain ⟨neg2, neg2Call, neg2Val⟩ := negative_half (word half 2) (nonneg 2)
  have range : inBox half (mode j) ↔
      neg0 ≤ word j 0 ∧ word j 0 ≤ word half 0 ∧
      neg1 ≤ word j 1 ∧ word j 1 ≤ word half 1 ∧
      neg2 ≤ word j 2 ∧ word j 2 ≤ word half 2 := by
    change (∀ i, |mode j i| ≤ mode half i) ↔
      neg0.val ≤ mode j 0 ∧ mode j 0 ≤ mode half 0 ∧
      neg1.val ≤ mode j 1 ∧ mode j 1 ≤ mode half 1 ∧
      neg2.val ≤ mode j 2 ∧ mode j 2 ≤ mode half 2
    rw [neg0Val, neg1Val, neg2Val]
    constructor
    · intro h
      exact ⟨(abs_le.mp (h 0)).1, (abs_le.mp (h 0)).2, (abs_le.mp (h 1)).1,
        (abs_le.mp (h 1)).2, (abs_le.mp (h 2)).1, (abs_le.mp (h 2)).2⟩
    · rintro ⟨l0, h0, l1, h1, l2, h2⟩ i
      fin_cases i
      · exact abs_le.mpr ⟨l0, h0⟩
      · exact abs_le.mpr ⟨l1, h1⟩
      · exact abs_le.mpr ⟨l2, h2⟩
  simp only [mixed.in_box, index_word j 0#usize 0 rfl, index_word j 1#usize 1 rfl,
    index_word j 2#usize 2 rfl, index_word half 0#usize 0 rfl, index_word half 1#usize 1 rfl,
    index_word half 2#usize 2 rfl, bind_tc_ok, neg0Call, neg1Call, neg2Call]
  split <;> rename_i lower0
  · split <;> rename_i upper0
    · split <;> rename_i lower1
      · split <;> rename_i upper1
        · split <;> rename_i lower2 <;> simp [spec_ok, range, lower0, upper0, lower1, upper1, lower2]
        · simp [spec_ok, range, upper1]
      · simp [spec_ok, range, lower1]
    · simp [spec_ok, range, upper0]
  · simp [spec_ok, range, lower0]

end NavierStokes3MixedAppendCapture

/-- info: 'NavierStokes3MixedAppendCapture.shifted_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedAppendCapture.shifted_returns

/-- info: 'NavierStokes3MixedAppendCapture.nonzero_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedAppendCapture.nonzero_returns

/-- info: 'NavierStokes3MixedAppendCapture.in_box_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedAppendCapture.in_box_returns
