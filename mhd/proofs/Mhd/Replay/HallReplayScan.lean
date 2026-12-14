import Mhd.Replay.HallReplayArithmetic

/-! The extracted traversals write every row and accumulate exact signed pairings. -/

namespace Mhd.HallReplayScan

open Aeneas Aeneas.Std Result ControlFlow WP
open Mhd.Generated.Hall.hall_replay.kernel
open Mhd.HallReplayArithmetic

set_option autoImplicit false

abbrev Row (α : Type) := Aeneas.Std.Array α 3#usize

def column {α : Type} (row : Row α) (j : Fin 3) : α :=
  row.val[j.val]'(by rw [Aeneas.Std.Array.length_eq]; exact j.isLt)

private theorem read_column {α : Type} (r : Row α) (j : Fin 3) (i : Usize)
    (value : i.val = j.val) : r.index_usize i = ok (column r j) := by
  simp [Aeneas.Std.Array.index_usize, column, value]

private theorem read_at {α : Type} (xs : Slice α) (i : Usize) (row : α)
    (found : xs.val[i.val]? = some row) : xs.index_usize i = ok row := by
  simp [Slice.index_usize, found]

private theorem write_at {α : Type} (xs : Slice α) (i : Usize) (row : α)
    (inside : i.val < xs.length) : xs.update i row = ok (xs.set i row) := by
  obtain ⟨_, run, rfl⟩ := spec_imp_exists (Slice.update_spec xs i row inside)
  exact run

private theorem successor (i endAt : Usize) (inside : i.val < endAt.val) :
    ∃ next : Usize, i + 1#usize = ok next ∧ next.val = i.val + 1 := by
  have fits := endAt.hmax
  have bound : i.val + 1 ≤ Usize.max := by
    change endAt.val < 2 ^ System.Platform.numBits at fits
    rw [← Usize.max_succ_eq_pow] at fits
    omega
  exact spec_imp_exists (Usize.add_spec bound)

/-- The same extracted traversal covers each pointwise assembly stage. -/
theorem fill_spec (layout : Layout) (stage : Stage)
    (potential : Slice (Row I16)) (first second : Slice (Row I64))
    (guide : Row I16) (coefficient : I16) (out : Slice (Row I64))
    (valid : ℕ → Row I64 → Prop) (size : out.length = layout.sites.val)
    (pointwise : ∀ i : Usize, i.val < layout.sites.val →
      ∃ row, compute_row layout stage potential first second guide coefficient i = ok row ∧
        valid i.val row) :
    fill layout stage potential first second guide coefficient out ⦃ result =>
      result.length = layout.sites.val ∧
        ∀ j < layout.sites.val, ∃ row, result.val[j]? = some row ∧ valid j row ⦄ := by
  let body (s : Slice (Row I64) × Usize) :=
    fill_loop.body layout stage potential first second guide coefficient s.1 s.2
  let inv (s : Slice (Row I64) × Usize) :=
    s.1.length = layout.sites.val ∧
      ∀ j < s.2.val, ∃ row, s.1.val[j]? = some row ∧ valid j row
  change loop body (out, 0#usize) ⦃ _ ⦄
  apply loop.spec_decr_nat (fun s => layout.sites.val - s.2.val) inv
  · rintro ⟨field, i⟩ ⟨size, prior⟩
    change field.length = layout.sites.val at size
    change ∀ j < i.val, ∃ row, field.val[j]? = some row ∧ valid j row at prior
    by_cases inside : i.val < layout.sites.val
    · obtain ⟨row, computed, correct⟩ := pointwise i inside
      obtain ⟨next, increment, value⟩ := successor i layout.sites inside
      have inField : i.val < field.length := by rwa [size]
      have wrote := write_at field i row inField
      simp only [body, fill_loop.body, UScalar.lt_equiv, inside, if_true,
        computed, wrote, increment, bind_tc_ok, spec_ok]
      change ((field.set i row).length = layout.sites.val ∧
            (∀ j < next.val, ∃ r, (field.set i row).val[j]? = some r ∧ valid j r)) ∧
            layout.sites.val - next.val < layout.sites.val - i.val
      refine ⟨⟨?_, ?_⟩, by rw [value]; omega⟩
      · simpa [Slice.set, Slice.setAtNat] using size
      · intro j hj
        by_cases same : j = i.val
        · subst j
          exact ⟨row, by simp [Slice.set, Slice.setAtNat, inField], correct⟩
        · obtain ⟨r, valueAt, validAt⟩ := prior j (by omega)
          refine ⟨r, ?_, validAt⟩
          simpa [Slice.set, Slice.setAtNat, Ne.symm same] using valueAt
    · simp only [body, fill_loop.body, UScalar.lt_equiv, inside, if_false, spec_ok]
      exact ⟨size, fun j hj => prior j (by omega)⟩
  · exact ⟨size, fun j hj => (Nat.not_lt_zero j hj).elim⟩

def dotInt (u v : Fin 3 → ℤ) : ℤ := ∑ j, u j * v j

theorem sum_three (f : Fin 3 → ℤ) : ∑ j, f j = f 0 + f 1 + f 2 := by
  have all : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  simp [all, add_assoc]

private theorem mul_wide (a b : I64) (ha : |a.val| ≤ 2 ^ 18) (hb : |b.val| ≤ 2 ^ 62) :
    ∃ p : I128, IScalar.cast .I128 a * IScalar.cast .I128 b = ok p ∧ p.val = a.val * b.val := by
  have wa : (IScalar.cast .I128 a).val = a.val :=
    IScalar.val_mod_pow_greater_numBits .I128 a (by decide)
  have wb : (IScalar.cast .I128 b).val = b.val :=
    IScalar.val_mod_pow_greater_numBits .I128 b (by decide)
  have bound : |a.val * b.val| ≤ 2 ^ 80 := by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) (by decide)).trans (by decide)
  have fit := pairing_word_bounds (bound.trans_lt (by decide))
  rw [← wa, ← wb] at fit
  obtain ⟨p, run, value⟩ := spec_imp_exists (I128.mul_spec fit.1 fit.2)
  exact ⟨p, run, by simpa only [wa, wb] using value⟩

private theorem dot_spec (left right : Row I64)
    (hl : ∀ j, |(column left j).val| ≤ 2 ^ 18)
    (hr : ∀ j, |(column right j).val| ≤ 2 ^ 62) :
    ∃ out : I128, dot left right = ok out ∧
      out.val = dotInt (fun j => (column left j).val) (fun j => (column right j).val) := by
  obtain ⟨p, pp, pv⟩ := mul_wide (column left 0) (column right 0) (hl 0) (hr 0)
  obtain ⟨q, qq, qv⟩ := mul_wide (column left 1) (column right 1) (hl 1) (hr 1)
  obtain ⟨r, rr, rv⟩ := mul_wide (column left 2) (column right 2) (hl 2) (hr 2)
  have pairBound : |p.val + q.val| ≤ 3 * (2 ^ 18 * 2 ^ 62) := by
    rw [pv, qv]
    simpa using (dot_bound ({0, 1} : Finset (Fin 3)) hl hr)
  have fit := pairing_word_bounds (pairBound.trans_lt (by decide))
  obtain ⟨s, ss, sv⟩ := spec_imp_exists (I128.add_spec fit.1 fit.2)
  have total : |s.val + r.val| ≤ 3 * (2 ^ 18 * 2 ^ 62) := by
    rw [sv, pv, qv, rv]
    simpa only [sum_three] using dot_bound Finset.univ hl hr
  have fitAll := pairing_word_bounds (total.trans_lt (by decide))
  obtain ⟨out, run, value⟩ := spec_imp_exists (I128.add_spec fitAll.1 fitAll.2)
  refine ⟨out, ?_, ?_⟩
  · simp only [dot, read_column left 0 0#usize rfl, read_column left 1 1#usize rfl,
      read_column left 2 2#usize rfl, read_column right 0 0#usize rfl,
      read_column right 1 1#usize rfl, read_column right 2 2#usize rfl,
      lift, bind_tc_ok, pp, qq, ss, rr, run]
  · simp only [value, sv, pv, qv, rv, dotInt, sum_three]

private theorem widen_spec (row : Row I16) :
    ∃ out, widen row = ok out ∧ ∀ j, (column out j).val = (column row j).val := by
  let wide (j : Fin 3) := IScalar.cast .I64 (column row j)
  refine ⟨Aeneas.Std.Array.make 3#usize [wide 0, wide 1, wide 2], ?_, ?_⟩
  · simp only [widen, read_column row 0 0#usize rfl, read_column row 1 1#usize rfl,
      read_column row 2 2#usize rfl, lift, bind_tc_ok, wide]
  · intro j
    fin_cases j <;> exact widen_input _

def RowsAt {α : Type} {n : ℕ} (slice : Slice (Row α)) (rows : Fin n → Row α) : Prop :=
  ∀ i, slice.val[i.val]? = some (rows i)

def partialSum {n : ℕ} (f : Fin n → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun j => j.val < k), f i

private theorem partial_zero {n : ℕ} (f : Fin n → ℤ) : partialSum f 0 = 0 := by
  simp [partialSum]

private theorem partial_all {n : ℕ} (f : Fin n → ℤ) {k : ℕ} (h : n ≤ k) :
    partialSum f k = ∑ i, f i := by
  unfold partialSum
  rw [Finset.filter_true_of_mem (fun i _ => i.isLt.trans_le h)]

private theorem partial_next {n : ℕ} (f : Fin n → ℤ) (k : Fin n) :
    partialSum f (k.val + 1) = partialSum f k.val + f k := by
  have split : Finset.univ.filter (fun j : Fin n => j.val < k.val + 1) =
      insert k (Finset.univ.filter (fun j : Fin n => j.val < k.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [Fin.ext_iff]
    omega
  rw [partialSum, split, Finset.sum_insert (by simp), add_comm]
  rfl

def nums16 (row : Row I16) (j : Fin 3) : ℤ := (column row j).val

def nums64 (row : Row I64) (j : Fin 3) : ℤ := (column row j).val

def helicityPair {n : ℕ} (a : Fin n → Row I16) (b e rate : Fin n → Row I64) (i : Fin n) : ℤ :=
  dotInt (nums16 (a i)) (nums64 (rate i)) - dotInt (nums64 (b i)) (nums64 (e i))

def energyPair {n : ℕ} (b rate : Fin n → Row I64) (i : Fin n) : ℤ :=
  dotInt (nums64 (b i)) (nums64 (rate i))

private theorem diagnostics_loop_spec (layout : Layout)
    (potential : Slice (Row I16)) (magnetic electric rate : Slice (Row I64))
    (hasHelicity : Bool)
    (a : Fin layout.sites.val → Row I16) (b e r : Fin layout.sites.val → Row I64)
    (readA : RowsAt potential a) (readB : RowsAt magnetic b) (readE : RowsAt electric e)
    (readR : RowsAt rate r) (count : layout.sites.val < 2 ^ 32)
    (bBound : ∀ i j, |nums64 (b i) j| ≤ 2 ^ 18)
    (eBound : ∀ i j, |nums64 (e i) j| ≤ 2 ^ 60)
    (rBound : ∀ i j, |nums64 (r i) j| ≤ 2 ^ 62) :
    diagnostics_loop layout potential magnetic electric rate hasHelicity 0#i128 0#i128 0#usize
      ⦃ result => result.1.val = ∑ i, energyPair b r i ∧
        result.2.val = if hasHelicity then ∑ i, helicityPair a b e r i else 0 ⦄ := by
  let body (s : I128 × I128 × Usize) :=
    diagnostics_loop.body layout potential magnetic electric rate hasHelicity s.1 s.2.1 s.2.2
  let inv (s : I128 × I128 × Usize) :=
    s.1.val = partialSum (energyPair b r) s.2.2.val ∧
      s.2.1.val = if hasHelicity then partialSum (helicityPair a b e r) s.2.2.val else 0
  have bounds (sites : Finset (Fin layout.sites.val)) :=
    pairing_sums_bound count sites (fun i => nums16 (a i)) (fun i => nums64 (b i))
      (fun i => nums64 (e i)) (fun i => nums64 (r i))
      (fun i j => input_bound (column (a i) j)) bBound eBound rBound
  change loop body (0#i128, 0#i128, 0#usize) ⦃ _ ⦄
  apply loop.spec_decr_nat (fun s => layout.sites.val - s.2.2.val) inv
  · rintro ⟨energy, helicity, i⟩ ⟨ePrefix, hPrefix⟩
    change energy.val = partialSum (energyPair b r) i.val at ePrefix
    change helicity.val = if hasHelicity then partialSum (helicityPair a b e r) i.val else 0 at hPrefix
    by_cases inside : i.val < layout.sites.val
    · let k : Fin layout.sites.val := ⟨i.val, inside⟩
      have gotB := read_at magnetic i (b k) (readB k)
      have gotR := read_at rate i (r k) (readR k)
      obtain ⟨next, increment, nextVal⟩ := successor i layout.sites inside
      obtain ⟨power, powerRun, powerVal⟩ := dot_spec (b k) (r k) (bBound k) (rBound k)
      have energyNext : energy.val + power.val = partialSum (energyPair b r) next.val := by
        rw [ePrefix, powerVal, nextVal]
        exact (partial_next (energyPair b r) k).symm
      have eFits := pairing_word_bounds ((energyNext ▸
        (bounds (Finset.univ.filter fun j => j.val < next.val)).1) :
          |energy.val + power.val| < 2 ^ 115)
      obtain ⟨energyOut, energyRun, energyVal⟩ := spec_imp_exists (I128.add_spec eFits.1 eFits.2)
      have rest := energyVal.trans energyNext
      have decreasing : layout.sites.val - next.val < layout.sites.val - i.val := by
        rw [nextVal]
        omega
      cases hasHelicity
      · simp only [body, diagnostics_loop.body, UScalar.lt_equiv, inside, if_true, gotB, gotR,
          powerRun, energyRun, increment, Bool.false_eq_true, if_false, bind_tc_ok, spec_ok]
        exact ⟨⟨rest, hPrefix⟩, decreasing⟩
      · have gotA := read_at potential i (a k) (readA k)
        have gotE := read_at electric i (e k) (readE k)
        obtain ⟨wide, widenRun, wideVal⟩ := widen_spec (a k)
        have wideBound (j : Fin 3) : |nums64 wide j| ≤ 2 ^ 18 :=
          ((wideVal j).symm ▸ input_bound (column (a k) j)).trans (by decide)
        obtain ⟨first, firstRun, firstVal⟩ := dot_spec wide (r k) wideBound (rBound k)
        obtain ⟨last, lastRun, lastVal⟩ := dot_spec (b k) (e k) (bBound k)
          (fun j => (eBound k j).trans (by decide))
        have delta : first.val - last.val = helicityPair a b e r k := by
          rw [firstVal, lastVal]
          have same : (fun j => (column wide j).val) = nums16 (a k) := funext wideVal
          rw [same]
          rfl
        have deltaFit := pairing_word_bounds ((delta ▸
          (by simpa [helicityPair, dotInt] using (bounds {k}).2 :
            |helicityPair a b e r k| < 2 ^ 115)) : |first.val - last.val| < 2 ^ 115)
        obtain ⟨changeWord, changeRun, changeVal⟩ :=
          spec_imp_exists (I128.sub_spec deltaFit.1 deltaFit.2)
        have hNext : helicity.val + changeWord.val = partialSum (helicityPair a b e r) next.val := by
          rw [changeVal, delta, nextVal, partial_next _ k]
          simp [hPrefix, k]
        have hFits := pairing_word_bounds ((hNext ▸
          (bounds (Finset.univ.filter fun j => j.val < next.val)).2) :
            |helicity.val + changeWord.val| < 2 ^ 115)
        obtain ⟨helOut, helRun, helVal⟩ := spec_imp_exists (I128.add_spec hFits.1 hFits.2)
        simp only [body, diagnostics_loop.body, UScalar.lt_equiv, inside, if_true, gotB, gotR,
          powerRun, energyRun, gotA, widenRun, firstRun, gotE, lastRun, changeRun, helRun,
          increment, bind_tc_ok, spec_ok]
        exact ⟨⟨rest, helVal.trans hNext⟩, decreasing⟩
    · simp only [body, diagnostics_loop.body, UScalar.lt_equiv, inside, if_false, spec_ok]
      constructor
      · exact ePrefix.trans (partial_all _ (by omega))
      · rw [hPrefix, partial_all _ (by omega)]
  · constructor
    · simp [partial_zero]
    · simp [partial_zero]

/-- The signed rates are the actual extracted sums. Guide flux disables ordinary helicity. -/
theorem diagnostics_spec (layout : Layout)
    (potential : Slice (Row I16)) (magnetic electric rate : Slice (Row I64))
    (guide : Row I16)
    (a : Fin layout.sites.val → Row I16) (b e r : Fin layout.sites.val → Row I64)
    (readA : RowsAt potential a) (readB : RowsAt magnetic b) (readE : RowsAt electric e)
    (readR : RowsAt rate r) (count : layout.sites.val < 2 ^ 32)
    (bBound : ∀ i j, |nums64 (b i) j| ≤ 2 ^ 18)
    (eBound : ∀ i j, |nums64 (e i) j| ≤ 2 ^ 60)
    (rBound : ∀ i j, |nums64 (r i) j| ≤ 2 ^ 62) :
    diagnostics layout potential guide magnetic electric rate ⦃ result =>
      result.1.val = ∑ i, energyPair b r i ∧
      result.2.map (fun w => w.val) =
        if (∀ j, nums16 guide j = 0) then some (∑ i, helicityPair a b e r i) else none ⦄ := by
  classical
  let hasHelicity := decide (∀ j, nums16 guide j = 0)
  have allZero :
      (∀ j, nums16 guide j = 0) ↔
        column guide 0 = 0#i16 ∧ column guide 1 = 0#i16 ∧ column guide 2 = 0#i16 := by
    simp only [IScalar.eq_equiv]
    constructor
    · intro h
      exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨hx, hy, hz⟩ j
      fin_cases j
      · exact hx
      · exact hy
      · exact hz
  have flag :
      (if column guide 0 = 0#i16 then
        if column guide 1 = 0#i16 then (decide (column guide 2 = 0#i16)) else false
        else false) = hasHelicity := by
    simp only [hasHelicity, allZero]
    by_cases hx : column guide 0 = 0#i16 <;>
      by_cases hy : column guide 1 = 0#i16 <;> simp [hx, hy]
  obtain ⟨⟨energy, helicity⟩, ran, eValue, hValue⟩ := spec_imp_exists
    (diagnostics_loop_spec layout potential magnetic electric rate hasHelicity a b e r
      readA readB readE readR count bBound eBound rBound)
  simp only [diagnostics, read_column guide 0 0#usize rfl, read_column guide 1 1#usize rfl,
    read_column guide 2 2#usize rfl, bind_tc_ok]
  have picked :
      (if column guide 0 = 0#i16 then
        if column guide 1 = 0#i16 then ok (decide (column guide 2 = 0#i16)) else ok false
        else ok false) = ok hasHelicity := by
    rw [← flag]
    by_cases hx : column guide 0 = 0#i16 <;>
      by_cases hy : column guide 1 = 0#i16 <;> simp [hx, hy]
  rw [picked, bind_tc_ok, ran, bind_tc_ok]
  by_cases zero : ∀ j, nums16 guide j = 0
  · have yes : hasHelicity = true := decide_eq_true zero
    simp [yes, zero, eValue, hValue, spec_ok] at hValue ⊢
  · have no : hasHelicity = false := decide_eq_false zero
    simp [no, zero, spec_ok, eValue]

/-- info: 'Mhd.HallReplayScan.fill_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fill_spec

/-- info: 'Mhd.HallReplayScan.diagnostics_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diagnostics_spec

end Mhd.HallReplayScan
