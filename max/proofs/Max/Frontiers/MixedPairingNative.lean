import Max.Generated.MixedGramSource
import Max.Frontiers.MixedPairing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Exact integer arithmetic for the native weighted Gram entry checker. -/

namespace Max.MixedPairingNative

open Aeneas Aeneas.Std Result ControlFlow WP MaxMixedGramSource
open scoped BigOperators

set_option autoImplicit false

private def weightWord (weights : Slice U16) (row : Nat) : U16 :=
  weights.val[row]?.getD 0#u16

private def factorWord {C : Usize} (factors : Slice (Array I16 C)) (row col : Nat) : I16 :=
  ((factors.val[row]?).bind fun sample => sample.val[col]?).getD 0#i16

private def term {C : Usize} (weights : Slice U16) (factors : Slice (Array I16 C))
    (i j row : Nat) : Int :=
  (weightWord weights row).val * (factorWord factors row i).val * (factorWord factors row j).val

private def prefixSum {C : Usize} (weights : Slice U16) (factors : Slice (Array I16 C))
    (i j count : Nat) : Int :=
  ∑ row ∈ Finset.range count, term weights factors i j row

/-- The exact signed sum checked by the native entry routine. -/
def entrySum {C : Usize} (weights : Slice U16) (factors : Slice (Array I16 C))
    (i j : Nat) : Int :=
  prefixSum weights factors i j weights.length

/-- Both columns come from one factor matrix with one weight per sample. -/
def Shape {C : Usize} (weights : Slice U16) (factors : Slice (Array I16 C))
    (i j : Usize) : Prop :=
  factors.length = weights.length ∧ i.val < C.val ∧ j.val < C.val

def WithinCaps (weights : Slice U16) (C : Usize) : Prop :=
  weights.length ≤ 64 ∧ C.val ≤ 32

private theorem prefix_succ {C : Usize} (weights : Slice U16) (factors : Slice (Array I16 C))
    (i j count : Nat) :
    prefixSum weights factors i j (count + 1) =
      prefixSum weights factors i j count + term weights factors i j count := by
  simp only [prefixSum, Finset.sum_range_succ]

private theorem weight_bound (w : U16) : |(w.val : Int)| ≤ 65536 := by
  have cap : w.val ≤ U16.max := by scalar_tac
  rw [U16.max_eq] at cap
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast cap.trans (by decide : 65535 ≤ 65536)

private theorem factor_bound (a : I16) : |a.val| ≤ 32768 := by
  rw [abs_le]
  constructor <;> scalar_tac

private theorem abs_product_le {x y a b : Int} (left : |x| ≤ a) (right : |y| ≤ b) :
    |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul left right (abs_nonneg _) ((abs_nonneg x).trans left)

private theorem term_bound {C : Usize} (weights : Slice U16) (factors : Slice (Array I16 C))
    (i j row : Nat) : |term weights factors i j row| ≤ (2 ^ 46 : Int) := by
  exact abs_product_le
    (abs_product_le (weight_bound (weightWord weights row)) (factor_bound (factorWord factors row i)))
    (factor_bound (factorWord factors row j))

private theorem prefix_bound {C : Usize} (weights : Slice U16) (factors : Slice (Array I16 C))
    (i j count : Nat) : |prefixSum weights factors i j count| ≤ (count : Int) * 2 ^ 46 := by
  induction count with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [prefix_succ]
    calc
      |prefixSum weights factors i j n + term weights factors i j n| ≤
          |prefixSum weights factors i j n| + |term weights factors i j n| := abs_add_le _ _
      _ ≤ (n : Int) * 2 ^ 46 + 2 ^ 46 := add_le_add ih (term_bound weights factors i j n)
      _ = (n + 1 : Nat) * (2 ^ 46 : Int) := by push_cast; ring

private theorem fits64 {n : Int} (bound : |n| ≤ (2 ^ 52 : Int)) :
    I64.min ≤ n ∧ n ≤ I64.max := by
  rw [abs_le] at bound
  rw [I64.min_eq, I64.max_eq]
  omega

private theorem multiply (a b : I64) (safe : |a.val * b.val| ≤ (2 ^ 52 : Int)) :
    ∃ out : I64, a * b = ok out ∧ out.val = a.val * b.val :=
  spec_imp_exists (I64.mul_spec (fits64 safe).1 (fits64 safe).2)

private theorem read_slice {α : Type} (values : Slice α) (i : Usize) (bound : i.val < values.length) :
    values.index_usize i = ok values.val[i.val] := by
  simp [Slice.index_usize, List.getElem?_eq_getElem bound]

private theorem read_factor {C : Usize} (factors : Slice (Array I16 C)) (k d : Usize)
    (rowBound : k.val < factors.length) (colBound : d.val < C.val) :
    Array.index_usize factors.val[k.val] d = ok (factorWord factors k.val d.val) := by
  have col : d.val < factors.val[k.val].val.length := by rwa [Array.length_eq]
  simp [Array.index_usize, factorWord, List.getElem?_eq_getElem rowBound, List.getElem?_eq_getElem col]

private theorem entry_step {C : Usize} (weights : Slice U16) (factors : Slice (Array I16 C))
    (i j : Usize) (total : I64) (k : Usize) (shape : Shape weights factors i j)
    (limit : weights.length ≤ 64) (active : k.val < weights.length)
    (value : total.val = prefixSum weights factors i.val j.val k.val) :
    ∃ next : I64, ∃ index : Usize,
      check_entry_loop.body weights factors i j (Slice.len weights) total k =
        ok (cont (next, index)) ∧
      next.val = prefixSum weights factors i.val j.val (k.val + 1) ∧ index.val = k.val + 1 := by
  have rowBound : k.val < factors.length := shape.1.symm ▸ active
  have weightRead : weights.index_usize k = ok (weightWord weights k.val) := by
    simp [Slice.index_usize, weightWord, List.getElem?_eq_getElem active]
  let w := UScalar.hcast .I64 (weightWord weights k.val)
  let a := core.convert.num.FromI64I16.from (factorWord factors k.val i.val)
  let b := core.convert.num.FromI64I16.from (factorWord factors k.val j.val)
  obtain ⟨wideWeight, wideRun, wideVal⟩ := spec_imp_exists
    (UScalar.hcast_inBounds_spec .I64 (weightWord weights k.val) (by scalar_tac))
  have wVal : w.val = (weightWord weights k.val).val := by
    change ok w = ok wideWeight at wideRun
    rw [Result.ok.inj wideRun]
    exact wideVal
  have aVal : a.val = (factorWord factors k.val i.val).val :=
    core.convert.num.FromI64I16.from_val_eq _
  have bVal : b.val = (factorWord factors k.val j.val).val :=
    core.convert.num.FromI64I16.from_val_eq _
  have firstBound : |w.val * a.val| ≤ (2 ^ 52 : Int) := by
    rw [wVal, aVal]
    exact (abs_product_le (weight_bound _) (factor_bound _)).trans (by decide)
  obtain ⟨first, firstRun, firstVal⟩ := multiply w a firstBound
  have productVal : first.val * b.val = term weights factors i.val j.val k.val := by
    rw [firstVal, wVal, aVal, bVal, term]
  obtain ⟨product, productRun, productExact⟩ := multiply first b (by
    rw [productVal]
    exact (term_bound weights factors i.val j.val k.val).trans (by decide))
  have nextValue : total.val + product.val = prefixSum weights factors i.val j.val (k.val + 1) := by
    rw [value, productExact, productVal, prefix_succ]
  have sumBound : |total.val + product.val| ≤ (2 ^ 52 : Int) := by
    rw [nextValue]
    have nextFits : (↑(k.val + 1) : Int) ≤ 64 := by exact_mod_cast (show k.val + 1 ≤ 64 by omega)
    exact (prefix_bound weights factors i.val j.val (k.val + 1)).trans
      (mul_le_mul_of_nonneg_right nextFits (by decide : (0 : Int) ≤ 2 ^ 46))
  obtain ⟨next, nextRun, nextVal⟩ :=
    spec_imp_exists (I64.add_spec (fits64 sumBound).1 (fits64 sumBound).2)
  have incFits : k.val + (1#usize : Usize).val ≤ Usize.max := by
    have lengthFits : weights.length ≤ Usize.max := weights.length_ineq
    change k.val + 1 ≤ Usize.max
    omega
  obtain ⟨index, indexRun, indexVal⟩ := spec_imp_exists (Usize.add_spec incFits)
  refine ⟨next, index, ?_, nextVal.trans nextValue, indexVal⟩
  simp only [check_entry_loop.body, UScalar.lt_equiv, Slice.len_val, active, if_true,
    read_slice factors k rowBound, read_factor factors k i rowBound shape.2.1,
    read_factor factors k j rowBound shape.2.2, weightRead, bind_tc_ok, lift]
  change (do
    let firstValue ← w * a
    let productValue ← firstValue * b
    let nextTotal ← total + productValue
    let jNext ← k + 1#usize
    ok (cont (nextTotal, jNext))) = _
  simp only [firstRun, productRun, nextRun, indexRun, bind_tc_ok]

private theorem entry_loop_execution {C : Usize} (weights : Slice U16) (factors : Slice (Array I16 C))
    (i j : Usize) (total : I64) (k : Usize) (shape : Shape weights factors i j)
    (limit : weights.length ≤ 64) (visited : k.val ≤ weights.length)
    (value : total.val = prefixSum weights factors i.val j.val k.val) :
    ∃ out : I64, check_entry_loop weights factors i j (Slice.len weights) total k = ok out ∧
      out.val = entrySum weights factors i.val j.val := by
  by_cases active : k.val < weights.length
  · obtain ⟨next, index, step, nextVal, indexVal⟩ :=
      entry_step weights factors i j total k shape limit active value
    obtain ⟨out, run, exactValue⟩ := entry_loop_execution weights factors i j next index
      shape limit (by omega) (by simpa only [indexVal] using nextVal)
    refine ⟨out, ?_, exactValue⟩
    change loop _ (total, k) = _
    rw [loop.eq_1]
    dsimp only
    rw [step]
    exact run
  · refine ⟨total, ?_, ?_⟩
    · change loop _ (total, k) = _
      rw [loop.eq_1]
      simp [check_entry_loop.body, UScalar.lt_equiv, active]
    · have complete : k.val = weights.length := by omega
      simpa only [entrySum, complete] using value
termination_by weights.length - k.val
decreasing_by omega

/-- The exact verdict, including shape and resource refusals. -/
noncomputable def entryVerdict {C : Usize} (weights : Slice U16) (factors : Slice (Array I16 C))
    (i j : Usize) (target : I64) : Verdict := by
  classical
  exact if Shape weights factors i j then
    if WithinCaps weights C then
      if entrySum weights factors i.val j.val = target.val then .Equal else .Unequal
    else .Unsupported
  else .Shape

theorem check_entry_execution {C : Usize} (weights : Slice U16) (factors : Slice (Array I16 C))
    (i j : Usize) (target : I64) :
    check_entry weights factors i j target = ok (entryVerdict weights factors i j target) := by
  classical
  by_cases lengths : factors.length = weights.length
  · have lengthWords : Slice.len factors = Slice.len weights :=
      UScalar.eq_of_val_eq (by simpa only [Slice.len_val] using lengths)
    by_cases iBound : i.val < C.val
    · by_cases jBound : j.val < C.val
      · have shape : Shape weights factors i j := ⟨lengths, iBound, jBound⟩
        by_cases rows : weights.length ≤ 64
        · by_cases cols : C.val ≤ 32
          · have caps : WithinCaps weights C := ⟨rows, cols⟩
            obtain ⟨total, ran, exactValue⟩ := entry_loop_execution weights factors i j 0#i64 0#usize
              shape rows (by change 0 ≤ weights.length; omega) (by simp [prefixSum])
            simp [check_entry, entryVerdict, shape, caps, lengthWords, UScalar.le_equiv,
              UScalar.lt_equiv, IScalar.eq_equiv, Nat.not_le_of_gt iBound, Nat.not_le_of_gt jBound,
              Nat.not_lt_of_ge rows, Nat.not_lt_of_ge cols, ran, exactValue]
            split <;> rfl
          · simp [check_entry, entryVerdict, shape, WithinCaps, cols, lengthWords, UScalar.le_equiv,
              UScalar.lt_equiv, Nat.not_le_of_gt iBound, Nat.not_le_of_gt jBound, Nat.not_lt_of_ge rows,
              Nat.lt_of_not_ge cols]
        · simp [check_entry, entryVerdict, shape, WithinCaps, rows, lengthWords, UScalar.le_equiv,
            UScalar.lt_equiv, Nat.not_le_of_gt iBound, Nat.not_le_of_gt jBound, Nat.lt_of_not_ge rows]
      · simp [check_entry, entryVerdict, Shape, jBound, lengthWords, UScalar.le_equiv,
          Nat.not_le_of_gt iBound, Nat.le_of_not_gt jBound]
    · simp [check_entry, entryVerdict, Shape, iBound, lengthWords, UScalar.le_equiv,
        Nat.le_of_not_gt iBound]
  · have lengthWords : Slice.len factors ≠ Slice.len weights :=
      fun eq => lengths (by simpa only [Slice.len_val] using congrArg UScalar.val eq)
    simp [check_entry, entryVerdict, Shape, lengths, lengthWords]

theorem check_entry_equal_iff {C : Usize} (weights : Slice U16) (factors : Slice (Array I16 C))
    (i j : Usize) (target : I64) :
    check_entry weights factors i j target = ok .Equal ↔
      Shape weights factors i j ∧ WithinCaps weights C ∧ entrySum weights factors i.val j.val = target.val := by
  rw [check_entry_execution]
  classical
  by_cases shape : Shape weights factors i j
  · by_cases caps : WithinCaps weights C
    · by_cases exactValue : entrySum weights factors i.val j.val = target.val <;>
        simp [entryVerdict, shape, caps, exactValue]
    · simp [entryVerdict, shape, caps]
  · simp [entryVerdict, shape]

/-- The native word for a column of the factor matrix. -/
def columnWord {C : Usize} (col : Fin C.val) : Usize :=
  Usize.ofNatCore col.val (col.isLt.trans C.bv.isLt)

@[simp] theorem columnWord_val {C : Usize} (col : Fin C.val) :
    (columnWord col).val = col.val :=
  Usize.ofNatCore_val_eq _

/-- Checked entries with a common factor matrix and weights yield a
nonnegative quadratic form after any common nonnegative unit scaling. -/
theorem checked_gram_nonnegative {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {C : Usize} (weights : Slice U16) (factors : Slice (Array I16 C))
    (entries : Matrix (Fin C.val) (Fin C.val) I64) (scale : K) (scaleNonnegative : 0 ≤ scale)
    (checked : ∀ i j : Fin C.val,
      check_entry weights factors (columnWord i) (columnWord j) (entries i j) = ok .Equal) :
    Max.MixedPairing.QuadraticNonnegative (fun i j => scale * ((entries i j).val : K)) := by
  let factor : Matrix (Fin weights.length) (Fin C.val) K :=
    fun row col => ((factorWord factors row.val col.val).val : K)
  let scaledWeight : Fin weights.length → K :=
    fun row => scale * ((weightWord weights row.val).val : K)
  apply Max.MixedPairing.weightedGram_nonnegative _ factor scaledWeight
  · intro row
    exact mul_nonneg scaleNonnegative (Nat.cast_nonneg _)
  · ext i j
    have exactEntry :=
      ((check_entry_equal_iff weights factors (columnWord i) (columnWord j) (entries i j)).mp
        (checked i j)).2.2
    simp only [columnWord_val] at exactEntry
    change scale * ((entries i j).val : K) = _
    rw [← exactEntry, entrySum, prefixSum, ← Fin.sum_univ_eq_sum_range (term weights factors i.val j.val),
      Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.diagonal_mul, Matrix.transpose_apply, factor, scaledWeight, term]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro row _
    ring

end Max.MixedPairingNative

/-- info: 'Max.MixedPairingNative.check_entry_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MixedPairingNative.check_entry_execution

/-- info: 'Max.MixedPairingNative.checked_gram_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MixedPairingNative.checked_gram_nonnegative
