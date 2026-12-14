import Max.BackwardEuler.BackwardEulerWordCaptureDecode

/-! # Exactness of the four-residue backward Euler row check -/

namespace Max.BackwardEulerWordCapture

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxBackwardEulerWordSource.euler_word
open Max.GuardFaceEulerWordCapture (widen_i64 widen_u32)
open scoped BigOperators

set_option autoImplicit false

private def dotTerm (s : Step) (i j : ℕ) : ℤ :=
  numerator s.generator.numerators (i * s.next.numerators.val.length + j) *
    numerator s.next.numerators j

private def clearedResidual (x : State) (s : Step) (i : ℕ) : ℤ :=
  let scale := (s.duration.denominator.val : ℤ) * s.generator.denominator.val
  (numerator x.numerators i * s.next.denominator.val) * scale -
    (numerator s.next.numerators i * scale + (∑ j ∈ Finset.range s.next.numerators.val.length,
      dotTerm s i j) * s.duration.numerator.val) * x.denominator.val

private theorem i64_abs_le (v : I64) : |v.val| ≤ (2 : ℤ)^63 := by
  rw [abs_le]
  constructor <;> scalar_tac

private theorem numerator_abs_le (a : Slice I64) (i : ℕ) : |numerator a i| ≤ (2 : ℤ)^63 := by
  unfold numerator
  cases lookup : a.val[i]? with
  | none => norm_num [lookup]
  | some value => exact i64_abs_le value

private theorem u32_abs_le (v : U32) : |(v.val : ℤ)| ≤ (2 : ℤ)^32 := by
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  scalar_tac

private theorem abs_mul_le_of {a b u v : ℤ} (ha : |a| ≤ u) (hb : |b| ≤ v) :
    |a * b| ≤ u * v := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

private theorem signed_fits {v : ℤ} (h : |v| < (2 : ℤ)^127) :
    I128.min ≤ v ∧ v ≤ I128.max := by
  have bound := abs_lt.mp h
  norm_num at bound
  rw [I128.min_eq, I128.max_eq]
  omega

private theorem mul_fits (x y : I128) {a b : ℤ} (hx : |x.val| ≤ a) (hy : |y.val| ≤ b)
    (fit : a * b < (2 : ℤ)^127) :
    ∃ z : I128, x * y = ok z ∧ z.val = x.val * y.val ∧ |z.val| ≤ a * b := by
  have bound := abs_mul_le_of hx hy
  obtain ⟨z, run, value⟩ := spec_imp_exists
    (I128.mul_spec (x := x) (y := y) (signed_fits (bound.trans_lt fit)).1
      (signed_fits (bound.trans_lt fit)).2)
  exact ⟨z, run, value, value ▸ bound⟩

private theorem add_fits (x y : I128) {a b : ℤ} (hx : |x.val| ≤ a) (hy : |y.val| ≤ b)
    (fit : a + b < (2 : ℤ)^127) :
    ∃ z : I128, x + y = ok z ∧ z.val = x.val + y.val ∧ |z.val| ≤ a + b := by
  have bound := (abs_add_le x.val y.val).trans (add_le_add hx hy)
  obtain ⟨z, run, value⟩ := spec_imp_exists
    (I128.add_spec (x := x) (y := y) (signed_fits (bound.trans_lt fit)).1
      (signed_fits (bound.trans_lt fit)).2)
  exact ⟨z, run, value, value ▸ bound⟩

private theorem sub_fits (x y : I128) {a b : ℤ} (hx : |x.val| ≤ a) (hy : |y.val| ≤ b)
    (fit : a + b < (2 : ℤ)^127) :
    ∃ z : I128, x - y = ok z ∧ z.val = x.val - y.val := by
  have bound := (abs_sub x.val y.val).trans (add_le_add hx hy)
  exact spec_imp_exists
    (I128.sub_spec (x := x) (y := y) (signed_fits (bound.trans_lt fit)).1
      (signed_fits (bound.trans_lt fit)).2)

private theorem widen_i64_abs_le (v : I64) : |(IScalar.cast .I128 v).val| ≤ (2 : ℤ)^63 := by
  rw [widen_i64]
  exact i64_abs_le v

private theorem widen_u32_abs_le (v : U32) :
    |(UScalar.hcast .I128 v).val| ≤ (2 : ℤ)^32 - 1 := by
  rw [widen_u32, abs_of_nonneg (Int.natCast_nonneg _)]
  scalar_tac

private theorem dot_abs_le (s : Step) (i : ℕ) (hn : s.next.numerators.val.length ≤ 32) :
    |∑ j ∈ Finset.range s.next.numerators.val.length, dotTerm s i j| ≤ (2 : ℤ)^131 := by
  have term (j : ℕ) : |dotTerm s i j| ≤ (2 : ℤ)^126 := by
    simpa only [dotTerm, ← pow_add] using abs_mul_le_of
      (numerator_abs_le s.generator.numerators (i * s.next.numerators.val.length + j))
      (numerator_abs_le s.next.numerators j)
  have count : (s.next.numerators.val.length : ℤ) ≤ 32 := by exact_mod_cast hn
  calc
    _ ≤ ∑ j ∈ Finset.range s.next.numerators.val.length, |dotTerm s i j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range s.next.numerators.val.length, (2 : ℤ)^126 :=
      Finset.sum_le_sum fun j _ => term j
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right count (show (0 : ℤ) ≤ 2^126 by norm_num)

/-- The cleared residual is smaller in absolute value than the modulus product.
The two state terms contribute at most `2^159` each, and the drift contributes
at most `2^195` including the duration numerator and current denominator. -/
private theorem clearedResidual_abs_lt (x : State) (s : Step) (i : ℕ)
    (hn : s.next.numerators.val.length ≤ 32) : |clearedResidual x s i| < (2 : ℤ)^196 := by
  unfold clearedResidual
  dsimp only
  have scale := abs_mul_le_of (u32_abs_le s.duration.denominator) (u32_abs_le s.generator.denominator)
  have left := abs_mul_le_of
    (abs_mul_le_of (numerator_abs_le x.numerators i) (u32_abs_le s.next.denominator)) scale
  have next := abs_mul_le_of (numerator_abs_le s.next.numerators i) scale
  have drift := abs_mul_le_of (dot_abs_le s i hn) (u32_abs_le s.duration.numerator)
  have sum := (abs_add_le _ _).trans (add_le_add next drift)
  have right := abs_mul_le_of sum (u32_abs_le x.denominator)
  refine (abs_sub _ _).trans_lt ((add_le_add left right).trans_lt ?_)
  norm_num

private theorem tmod_equiv (value modulus : ℤ) :
    value.tmod modulus ≡ value [ZMOD modulus] := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨value.tdiv modulus, ?_⟩
  have split := Int.tmod_add_mul_tdiv value modulus
  omega

private theorem rem_fits (x m : I128) (positive : 0 < m.val) (cap : m.val ≤ (2 : ℤ)^50) :
    ∃ z : I128, x % m = ok z ∧ z.val ≡ x.val [ZMOD m.val] ∧ |z.val| ≤ (2 : ℤ)^50 := by
  obtain ⟨z, run, value⟩ := spec_imp_exists (I128.rem_spec x positive.ne')
  have small : ((x.val.natAbs % m.val.natAbs : ℕ) : ℤ) < (m.val.natAbs : ℤ) := by
    exact_mod_cast Nat.mod_lt x.val.natAbs (Int.natAbs_pos.mpr positive.ne')
  rw [Int.natCast_natAbs, abs_of_pos positive] at small
  have bound : |z.val| < m.val := by
    rw [value, Int.abs_eq_natAbs, Int.natAbs_tmod]
    exact small
  exact ⟨z, run, value ▸ tmod_equiv _ _, bound.le.trans cap⟩

private theorem dot_residue_spec {s : Step} {i : Usize} {m : I128}
    (hn : s.next.numerators.val.length ≤ 32) (hi : i.val < s.next.numerators.val.length)
    (matrix : s.generator.numerators.val.length =
      s.next.numerators.val.length * s.next.numerators.val.length)
    (positive : 0 < m.val) (cap : m.val ≤ (2 : ℤ)^50) :
    ∃ out : I128, row_dot_residue_sum s.generator s.next i m = ok out ∧ |out.val| ≤ (2 : ℤ)^55 ∧
      out.val ≡ (∑ j ∈ Finset.range s.next.numerators.val.length, dotTerm s i.val j) [ZMOD m.val] := by
  let n := s.next.numerators.val.length
  have offsetFits : i.val * s.next.numerators.len.val ≤ Usize.max := by
    rw [Slice.len_val]
    exact (Nat.mul_le_mul_right _ hi.le).trans (matrix ▸ s.generator.numerators.length_ineq)
  obtain ⟨offset, offsetRun, offsetVal⟩ := spec_imp_exists
    (Usize.mul_spec (x := i) (y := s.next.numerators.len) offsetFits)
  have expectedOffset : offset.val = i.val * n := by simpa [n, Slice.len_val] using offsetVal
  let tick (q : Usize × I128) :=
    row_dot_residue_sum_loop.body s.generator.numerators s.next.numerators
      m s.next.numerators.len offset q.1 q.2
  let partialSum (k : ℕ) := ∑ j ∈ Finset.range k, dotTerm s i.val j
  let invariant (q : Usize × I128) :=
    q.1.val ≤ n ∧ |q.2.val| ≤ (q.1.val : ℤ) * 2^50 ∧ q.2.val ≡ partialSum q.1.val [ZMOD m.val]
  have replay : loop tick (0#usize, 0#i128) ⦃ out =>
      |out.val| ≤ (2 : ℤ)^55 ∧ out.val ≡ partialSum n [ZMOD m.val] ⦄ := by
    apply loop.spec_decr_nat (fun (q : Usize × I128) => n - q.1.val) invariant
    · rintro ⟨column, total⟩ ⟨bound, mag, equiv⟩
      change column.val ≤ n at bound
      change |total.val| ≤ (column.val : ℤ) * 2^50 at mag
      change total.val ≡ partialSum column.val [ZMOD m.val] at equiv
      by_cases inside : column.val < n
      · have inMatrix : offset.val + column.val < s.generator.numerators.val.length := by
          rw [expectedOffset, matrix]
          change i.val * n + column.val < n * n
          calc
            _ < (i.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
            _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi)
        obtain ⟨slot, slotRun, slotVal⟩ := spec_imp_exists (Usize.add_spec
          (x := offset) (y := column) (inMatrix.le.trans s.generator.numerators.length_ineq))
        obtain ⟨entry, entryRun, _⟩ := spec_imp_exists (Slice.index_usize_spec s.generator.numerators
          slot (by rw [slotVal]; exact inMatrix))
        obtain ⟨endpoint, endpointRun, _⟩ := spec_imp_exists
          (Slice.index_usize_spec s.next.numerators column inside)
        obtain ⟨term, termRun, termVal, _⟩ := mul_fits _ _ (widen_i64_abs_le entry)
          (widen_i64_abs_le endpoint) (by norm_num)
        obtain ⟨reduced, reducedRun, reducedEq, reducedMag⟩ := rem_fits term m positive cap
        have indexBound : (column.val : ℤ) ≤ 32 := by exact_mod_cast inside.le.trans hn
        have sumFits : (column.val : ℤ) * 2^50 + 2^50 < (2 : ℤ)^127 := by
          norm_num
          omega
        obtain ⟨nextTotal, totalRun, totalVal, totalMag⟩ := add_fits _ _ mag reducedMag sumFits
        obtain ⟨nextColumn, advance, advanceVal⟩ := spec_imp_exists (Usize.add_spec
          (x := column) (y := 1#usize) (by
            change column.val + 1 ≤ Usize.max
            exact (Nat.succ_le_of_lt inside).trans s.next.numerators.length_ineq))
        have inc : nextColumn.val = column.val + 1 := advanceVal
        have go : column < s.next.numerators.len := (UScalar.lt_equiv _ _).mpr
          (by simpa only [Slice.len_val] using inside)
        simp only [tick, row_dot_residue_sum_loop.body, if_pos go, slotRun, entryRun,
          endpointRun, termRun, reducedRun, totalRun, advance, lift, bind_tc_ok, WP.spec_ok]
        change (nextColumn.val ≤ n ∧ |nextTotal.val| ≤ (nextColumn.val : ℤ) * 2^50 ∧
          nextTotal.val ≡ partialSum nextColumn.val [ZMOD m.val]) ∧ n - nextColumn.val < n - column.val
        have termValue := numerator_of_index entryRun
        rw [slotVal, expectedOffset] at termValue
        have termEq : reduced.val ≡ dotTerm s i.val column.val [ZMOD m.val] := by
          simpa only [termVal, widen_i64, ← termValue, ← numerator_of_index endpointRun, dotTerm, n]
            using reducedEq
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · rw [inc, Int.natCast_add, Int.natCast_one, add_mul, one_mul]
          exact totalMag
        · dsimp only [partialSum]
          rw [inc, Finset.sum_range_succ, totalVal]
          exact equiv.add termEq
      · have stop : ¬ column < s.next.numerators.len := by
          simpa only [UScalar.lt_equiv, Slice.len_val] using inside
        simp only [tick, row_dot_residue_sum_loop.body, if_neg stop, WP.spec_ok]
        have last := Nat.le_antisymm bound (Nat.le_of_not_gt inside)
        have indexBound : (column.val : ℤ) ≤ 32 := by exact_mod_cast last.le.trans hn
        refine ⟨mag.trans ?_, last ▸ equiv⟩
        norm_num
        omega
    · exact ⟨Nat.zero_le _, by norm_num, by simp [partialSum, Int.ModEq.refl]⟩
  obtain ⟨out, run, bound, equiv⟩ := spec_imp_exists replay
  exact ⟨out, by simpa only [row_dot_residue_sum, offsetRun, bind_tc_ok, row_dot_residue_sum_loop, tick]
    using run, bound, equiv⟩

private theorem probe_exact {x : State} {s : Step} {i : Usize} {m : I128}
    (hn : s.next.numerators.val.length ≤ 32) (hx : i.val < x.numerators.val.length)
    (hy : i.val < s.next.numerators.val.length)
    (matrix : s.generator.numerators.val.length =
      s.next.numerators.val.length * s.next.numerators.val.length)
    (positive : 0 < m.val) (cap : m.val ≤ (2 : ℤ)^50) :
    ∃ test : Bool, row_residual_is_zero x s i m = ok test ∧
      (test = true ↔ m.val ∣ clearedResidual x s i.val) := by
  obtain ⟨scale, scaleRun, scaleVal, scaleMag⟩ := mul_fits _ _
    (widen_u32_abs_le s.duration.denominator) (widen_u32_abs_le s.generator.denominator) (by norm_num)
  obtain ⟨curr, currentRun, _⟩ := spec_imp_exists (Slice.index_usize_spec x.numerators i hx)
  obtain ⟨currScaled, currRun, currVal, _⟩ := mul_fits _ _
    (widen_i64_abs_le curr) (widen_u32_abs_le s.next.denominator) (by norm_num)
  obtain ⟨currRem, currRemRun, currEquiv, currMag⟩ := rem_fits currScaled m positive cap
  obtain ⟨left, leftRun, leftVal, leftMag⟩ := mul_fits _ _ currMag scaleMag (by norm_num)
  obtain ⟨dot, dotRun, dotMag, dotEquiv⟩ := dot_residue_spec hn hy matrix positive cap
  obtain ⟨next, nextRun, _⟩ := spec_imp_exists (Slice.index_usize_spec s.next.numerators i hy)
  obtain ⟨nextScaled, nextScaledRun, nextVal, _⟩ := mul_fits _ _
    (widen_i64_abs_le next) scaleMag (by norm_num)
  obtain ⟨nextRem, nextRemRun, nextEquiv, nextMag⟩ := rem_fits nextScaled m positive cap
  obtain ⟨drift, driftRun, driftVal, driftMag⟩ := mul_fits _ _
    dotMag (widen_u32_abs_le s.duration.numerator) (by norm_num)
  obtain ⟨sum, sumRun, sumVal, sumMag⟩ := add_fits _ _ nextMag driftMag (by norm_num)
  obtain ⟨right, rightRun, rightVal, rightMag⟩ := mul_fits _ _
    sumMag (widen_u32_abs_le x.denominator) (by norm_num)
  obtain ⟨difference, differenceRun, differenceVal⟩ :=
    sub_fits _ _ leftMag rightMag (by norm_num)
  obtain ⟨out, remRun, remVal⟩ := spec_imp_exists (I128.rem_spec difference positive.ne')
  refine ⟨decide (out = 0#i128), ?_, ?_⟩
  · simp only [row_residual_is_zero, lift, bind_tc_ok, scaleRun, currentRun, currRun,
      currRemRun, leftRun, dotRun, nextRun, nextScaledRun, nextRemRun, driftRun,
      sumRun, rightRun, differenceRun, remRun]
  have congruence : difference.val ≡ clearedResidual x s i.val [ZMOD m.val] := by
    unfold clearedResidual
    dsimp only
    rw [differenceVal, leftVal, rightVal, sumVal, driftVal]
    have leftEq := currEquiv.mul_right scale.val
    have rightEq := (nextEquiv.add (dotEquiv.mul_right
      (UScalar.hcast .I128 s.duration.numerator).val)).mul_right (UScalar.hcast .I128 x.denominator).val
    simpa only [currVal, nextVal, scaleVal, widen_i64, widen_u32, ← numerator_of_index currentRun,
      ← numerator_of_index nextRun] using leftEq.sub rightEq
  rw [decide_eq_true_eq, ← congruence.dvd_iff]
  constructor
  · rintro rfl
    exact Int.dvd_of_tmod_eq_zero remVal.symm
  · intro h
    apply IScalar.eq_of_val_eq
    rw [remVal, Int.tmod_eq_zero_of_dvd h]
    rfl

private theorem residual_zero_iff (x : State) (s : Step) (i : ℕ) :
    clearedResidual x s i = 0 ↔ RowIdentity s.next.numerators.val.length x s i := by
  unfold clearedResidual
  dsimp only
  simp only [RowIdentity, sub_eq_zero, dotTerm]
  constructor <;> intro h <;> linear_combination h

private theorem exact_of_divisors {residual : ℤ} (bound : |residual| < (2 : ℤ)^196)
    (d₀ : (2 : ℤ)^50 ∣ residual) (d₁ : (2 : ℤ)^50 - 1 ∣ residual)
    (d₂ : (2 : ℤ)^50 - 3 ∣ residual) (d₃ : (2 : ℤ)^50 - 5 ∣ residual) :
    residual = 0 := by
  have p₀₁ := (Int.modEq_and_modEq_iff_modEq_mul
    (show ((2 : ℤ)^50).natAbs.Coprime ((2 : ℤ)^50 - 1).natAbs by decide)).mp
    ⟨d₀.zero_modEq_int, d₁.zero_modEq_int⟩
  have p₂₃ := (Int.modEq_and_modEq_iff_modEq_mul
    (show ((2 : ℤ)^50 - 3).natAbs.Coprime ((2 : ℤ)^50 - 5).natAbs by decide)).mp
    ⟨d₂.zero_modEq_int, d₃.zero_modEq_int⟩
  have product := (Int.modEq_and_modEq_iff_modEq_mul
    (show ((2 : ℤ)^50 * (2^50 - 1)).natAbs.Coprime (((2 : ℤ)^50 - 3) * (2^50 - 5)).natAbs
      by decide)).mp ⟨p₀₁, p₂₃⟩
  exact Int.eq_zero_of_abs_lt_dvd (Int.modEq_zero_iff_dvd.mp product.symm) (bound.trans (by norm_num))

private theorem modulus_sub {x y z : I128} (value : x.val - y.val = z.val) :
    x - y = ok z := by
  obtain ⟨out, run, val⟩ := spec_imp_exists
    (I128.sub_spec (x := x) (y := y) (by rw [value]; scalar_tac) (by rw [value]; scalar_tac))
  rwa [IScalar.eq_of_val_eq (val.trans value)] at run

/-- On a validated row, the four-residue fallback completes within the native
arithmetic bounds and tests the exact integer equation. -/
theorem residue_row_identity_exact {x : State} {s : Step} {i : Usize}
    (hn : s.next.numerators.val.length ≤ 32) (hx : i.val < x.numerators.val.length)
    (hy : i.val < s.next.numerators.val.length)
    (matrix : s.generator.numerators.val.length =
      s.next.numerators.val.length * s.next.numerators.val.length) :
    ∃ test : Bool, residue_row_identity x s i = ok test ∧
      (test = true ↔ RowIdentity s.next.numerators.val.length x s i.val) := by
  let m₀ : I128 := 1125899906842624#i128
  let m₁ : I128 := 1125899906842623#i128
  let m₂ : I128 := 1125899906842621#i128
  let m₃ : I128 := 1125899906842619#i128
  have base : residue_row_identity.BASE = ok m₀ := by
    unfold residue_row_identity.BASE
    with_unfolding_all rfl
  have sub₁ : m₀ - 1#i128 = ok m₁ := modulus_sub (by decide)
  have sub₂ : m₀ - 3#i128 = ok m₂ := modulus_sub (by decide)
  have sub₃ : m₀ - 5#i128 = ok m₃ := modulus_sub (by decide)
  obtain ⟨b₀, r₀, h₀⟩ := probe_exact (m := m₀) hn hx hy matrix (by decide) (by decide)
  obtain ⟨b₁, r₁, h₁⟩ := probe_exact (m := m₁) hn hx hy matrix (by decide) (by decide)
  obtain ⟨b₂, r₂, h₂⟩ := probe_exact (m := m₂) hn hx hy matrix (by decide) (by decide)
  obtain ⟨b₃, r₃, h₃⟩ := probe_exact (m := m₃) hn hx hy matrix (by decide) (by decide)
  refine ⟨b₀ && b₁ && b₂ && b₃, ?_, ?_⟩
  · simp only [residue_row_identity, base, bind_tc_ok, r₀, sub₁, r₁, sub₂, r₂, sub₃, r₃]
    cases b₀ <;> cases b₁ <;> cases b₂ <;> rfl
  · simp only [Bool.and_eq_true, h₀, h₁, h₂, h₃, ← residual_zero_iff]
    constructor
    · rintro ⟨⟨⟨a₀, a₁⟩, a₂⟩, a₃⟩
      exact exact_of_divisors (clearedResidual_abs_lt x s i.val hn) a₀ a₁ a₂ a₃
    · intro zero
      simp [zero]

/-- info: 'Max.BackwardEulerWordCapture.residue_row_identity_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms residue_row_identity_exact

end Max.BackwardEulerWordCapture
