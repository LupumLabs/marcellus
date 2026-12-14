import Max.Generated.BoxTransferSource
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Exact action and adjoint of the native registered tensor-box transfer. -/

namespace Max.RegisteredBoxTransfer

open Aeneas Aeneas.Std Result ControlFlow WP MaxBoxTransferSource
open MaxBoxTransferSource.transfer

set_option autoImplicit false

abbrev Tables := Std.Array AxisMeasures 3#usize
abbrev Dimension := Fin 3

def axis (a : circuit.Axis) : Dimension :=
  match a with
  | .X => 0
  | .Y => 1
  | .Z => 2

def slot {α : Type} (values : Std.Array α 3#usize) (d : Dimension) : α :=
  values.val[d.val]'(by simp)

private theorem array_index {α : Type} (values : Std.Array α 3#usize) (d : Dimension) (i : Usize)
    (index : i.val = d.val) :
    Array.index_usize values i = ok (slot values d) := by
  have bound : i.val < values.val.length := by simp [index]
  obtain ⟨out, ran, eq⟩ := spec_imp_exists (Array.index_usize_spec values i bound)
  refine ran.trans (congrArg ok ?_)
  simpa [slot, index] using eq

private theorem slice_index {α : Type} (values : Slice α) (i : Usize) (bound : i.val < values.length) :
    values.index_usize i = ok values.val[i.val] := by
  simp [Slice.index_usize, List.getElem?_eq_getElem bound]

def stride (table : AxisMeasures) (normal : Bool) : Nat :=
  if normal then table.field_knots.val - 1 else table.field_knots.val

def entries (table : AxisMeasures) (normal : Bool) : alloc.vec.Vec U64 :=
  if normal then table.normal else table.transverse

def entryValue (table : AxisMeasures) (normal : Bool) (c f : Nat) : Nat :=
  ((entries table normal).val[c * stride table normal + f]?.getD 0#u64).val

/-- A coordinate slot is a conduction knot and field segment along the normal,
or a conduction interval and field knot along a transverse direction. -/
def Indexed (measures : Tables) (face edge : BoxIndex) : Prop :=
  ∀ d : Dimension,
    let table := slot measures d
    let normal := decide (d = axis face.axis)
    let c := (slot face.knots d).val
    let f := (slot edge.knots d).val
    2 ≤ table.field_knots.val ∧
      f < stride table normal ∧
      c * stride table normal + f < (entries table normal).val.length

/-- The coefficient factors use the actual registered axis and the
specified lower knot indices. -/
def factor (measures : Tables) (face edge : BoxIndex) (d : Dimension) : Nat :=
  entryValue (slot measures d) (decide (d = axis face.axis))
    (slot face.knots d).val (slot edge.knots d).val

def numerator (measures : Tables) (face edge : BoxIndex) : Nat :=
  if axis face.axis = axis edge.axis then
    factor measures face edge 0 * factor measures face edge 1 * factor measures face edge 2
  else 0

private theorem index_fits {α : Type} (values : alloc.vec.Vec α) :
    values.val.length ≤ Usize.max := (alloc.vec.Vec.deref values).length_ineq

private theorem lookup (table : AxisMeasures) (normal : Bool) (c f : Usize)
    (width : 2 ≤ table.field_knots.val)
    (bound : c.val * stride table normal + f.val < (entries table normal).val.length) :
    ∃ n : U64,
      (do
        if normal then
          let k ← table.field_knots - 1#usize
          let p ← c * k
          let i ← p + f
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) table.normal i
        else
          let p ← c * table.field_knots
          let i ← p + f
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) table.transverse i) = ok n ∧
      n.val = entryValue table normal c.val f.val := by
  let values := entries table normal
  have size : c.val * stride table normal + f.val ≤ Usize.max :=
    bound.le.trans (index_fits values)
  cases normal with
  | false =>
    simp only [stride, Bool.false_eq_true, if_false, entries] at size bound
    have mulFits : c.val * table.field_knots.val ≤ Usize.max := (Nat.le_add_right ..).trans size
    obtain ⟨p, mul, pval⟩ := spec_imp_exists (Usize.mul_spec mulFits)
    obtain ⟨i, add, ival⟩ := spec_imp_exists (Usize.add_spec (x := p) (y := f) (by rw [pval]; exact size))
    have inBounds : i.val < table.transverse.val.length := by rwa [ival, pval]
    obtain ⟨n, ran, value⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec table.transverse i inBounds)
    refine ⟨n, ?_, ?_⟩
    · simp [mul, add, alloc.vec.Vec.index_slice_index, ran]
    · simpa [entryValue, entries, stride, List.getElem?_eq_getElem bound, ival, pval] using congrArg UScalar.val value
  | true =>
    simp only [stride, if_true, entries] at size bound
    have one : (1#usize : Usize).val ≤ table.field_knots.val := by
      change 1 ≤ table.field_knots.val
      omega
    obtain ⟨k, sub, kval⟩ := spec_imp_exists (Usize.sub_spec one)
    have mulFits : c.val * k.val ≤ Usize.max := by
      rw [kval.1]
      exact (Nat.le_add_right ..).trans size
    obtain ⟨p, mul, pval⟩ := spec_imp_exists (Usize.mul_spec mulFits)
    obtain ⟨i, add, ival⟩ := spec_imp_exists (Usize.add_spec (x := p) (y := f) (by rw [pval, kval.1]; exact size))
    have inBounds : i.val < table.normal.val.length := by rwa [ival, pval, kval.1]
    obtain ⟨n, ran, value⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec table.normal i inBounds)
    refine ⟨n, ?_, ?_⟩
    · simp [sub, mul, add, alloc.vec.Vec.index_slice_index, ran]
    · simpa [entryValue, entries, stride, List.getElem?_eq_getElem bound, ival, pval, kval.1] using congrArg UScalar.val value

private theorem weight_step (measures : Tables) (face edge : BoxIndex) (indexed : Indexed measures face edge)
    (d : Dimension) (current : Usize) (cur : current.val = d.val)
    (normal : Usize) (normalVal : normal.val = (axis face.axis).val)
    (coefficient : U64) (fits : coefficient.val * factor measures face edge d ≤ U64.max) :
    ∃ next : U64, ∃ nextD : Usize,
      weight_loop.body measures face.knots edge.knots normal coefficient current = ok (cont (next, nextD)) ∧
      next.val = coefficient.val * factor measures face edge d ∧ nextD.val = d.val + 1 := by
  let c := slot face.knots d
  let f := slot edge.knots d
  let table := slot measures d
  let check := decide (d = axis face.axis)
  have info := indexed d
  obtain ⟨n, read, nval⟩ := lookup table check c f info.1 info.2.2
  change n.val = factor measures face edge d at nval
  obtain ⟨next, multiplied, expected⟩ := spec_imp_exists (U64.mul_spec (x := coefficient) (y := n) (by rw [nval]; exact fits))
  have incFits : current.val + (1#usize : Usize).val ≤ Usize.max := by
    have small : current.val + 1 ≤ 3 := by rw [cur]; exact d.isLt
    rcases Usize.bounds_eq with size | size
    · rw [size, U32.max_eq]
      exact small.trans (by decide)
    · rw [size, U64.max_eq]
      exact small.trans (by decide)
  obtain ⟨nextD, incremented, dval⟩ := spec_imp_exists (Usize.add_spec incFits)
  refine ⟨next, nextD, ?_, expected.trans (by rw [nval]), by rw [dval, cur]; rfl⟩
  have inRange : current.val < (3#usize : Usize).val := cur ▸ d.isLt
  have normalMatch : current = normal ↔ d = axis face.axis := by
    rw [UScalar.eq_equiv, cur, normalVal]
    exact Fin.ext_iff.symm
  have atSlot :
      (if d = axis face.axis then do
        let k ← table.field_knots - 1#usize
        let p ← c * k
        let i ← p + f
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) table.normal i
      else do
        let p ← c * table.field_knots
        let i ← p + f
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) table.transverse i) = ok n := by
    simpa only [check, decide_eq_true_eq] using read
  simp only [weight_loop.body, UScalar.lt_equiv, inRange, if_true,
    array_index face.knots d current cur, array_index edge.knots d current cur,
    array_index measures d current cur, bind_tc_ok, normalMatch]
  change (do
    let factor ← _
    let product ← coefficient * factor
    let i ← current + 1#usize
    ok (cont (product, i))) = _
  rw [atSlot]
  simp only [bind_tc_ok, multiplied, incremented]

private theorem axis_eval (a : circuit.Axis) : ∃ n : Usize,
    axis_number a = ok n ∧ n.val = (axis a).val := by
  cases a <;> exact ⟨_, rfl, rfl⟩

/-- The extracted tensor lookup uses the normal table and both transverse
tables at their actual native indices. Orthogonal components pair to zero. -/
theorem weight_execution (measures : Tables) (face edge : BoxIndex)
    (metadata : axis face.axis = axis edge.axis → Indexed measures face edge)
    (pairFits : axis face.axis = axis edge.axis →
      factor measures face edge 0 * factor measures face edge 1 ≤ U64.max)
    (allFit : axis face.axis = axis edge.axis →
      factor measures face edge 0 * factor measures face edge 1 * factor measures face edge 2 ≤ U64.max) :
    ∃ n : U64, weight measures face edge = ok n ∧ n.val = numerator measures face edge := by
  obtain ⟨a, arun, aval⟩ := axis_eval face.axis
  obtain ⟨b, brun, bval⟩ := axis_eval edge.axis
  have compare : a = b ↔ axis face.axis = axis edge.axis := by
    rw [UScalar.eq_equiv, aval, bval]
    exact Fin.ext_iff.symm
  by_cases same : axis face.axis = axis edge.axis
  · have indexed := metadata same
    have firstBound : (1#u64 : U64).val * factor measures face edge 0 ≤ U64.max := by
      let v := ((entries (slot measures 0) (decide ((0 : Dimension) = axis face.axis))).val[
        (slot face.knots 0).val * stride (slot measures 0) (decide ((0 : Dimension) = axis face.axis)) +
          (slot edge.knots 0).val]?).getD (0#u64 : U64)
      change 1 * v.val ≤ U64.max
      rw [one_mul, U64.max_eq]
      exact Nat.le_of_lt_succ v.bv.isLt
    obtain ⟨v₁, d₁, step₀, v₁val, d₁val⟩ := weight_step measures face edge indexed
      0 0#usize rfl a aval 1#u64 firstBound
    obtain ⟨v₂, d₂, step₁, v₂val, d₂val⟩ := weight_step measures face edge indexed
      1 d₁ d₁val a aval v₁ (by rw [v₁val]; simpa using pairFits same)
    obtain ⟨v₃, d₃, step₂, v₃val, d₃val⟩ := weight_step measures face edge indexed
      2 d₂ d₂val a aval v₂ (by rw [v₂val, v₁val]; simpa using allFit same)
    have done : weight_loop.body measures face.knots edge.knots a v₃ d₃ = ok (done v₃) := by
      have exhausted : ¬ d₃ < 3#usize := by rw [UScalar.lt_equiv, d₃val]; decide
      simp [weight_loop.body, exhausted]
    refine ⟨v₃, ?_, by rw [numerator, if_pos same, v₃val, v₂val, v₁val]; simp⟩
    have sameValue : a.val = b.val := aval.trans ((congrArg Fin.val same).trans bval.symm)
    simp [weight, arun, brun, sameValue, weight_loop]
    rw [loop.eq_1]
    dsimp only
    rw [step₀]
    change loop _ (v₁, d₁) = _
    rw [loop.eq_1]
    dsimp only
    rw [step₁]
    change loop _ (v₂, d₂) = _
    rw [loop.eq_1]
    dsimp only
    rw [step₂]
    change loop _ (v₃, d₃) = _
    rw [loop.eq_1]
    dsimp only
    rw [done]
  · have different : a.val ≠ b.val := fun eq => same (compare.mp (UScalar.eq_of_val_eq eq))
    exact ⟨0#u64, by simp [weight, arun, brun, different], by simp [numerator, same]⟩

private def selectedWeight (measures : Tables) (faces edges : Slice BoxIndex)
    (output index : Usize) (transpose : Bool) : Result U64 :=
  if transpose then do
    let face ← faces.index_usize index
    let edge ← edges.index_usize output
    weight measures face edge
  else do
    let face ← faces.index_usize output
    let edge ← edges.index_usize index
    weight measures face edge

private theorem range128 (x : Int) (bound : x.natAbs ≤ 2 ^ 113) :
    I128.min ≤ x ∧ x ≤ I128.max := by
  have absolute : (x.natAbs : Int) ≤ (2 : Int) ^ 113 := by exact_mod_cast bound
  rw [Int.natCast_natAbs, abs_le] at absolute
  rw [I128.min_eq, I128.max_eq]
  exact ⟨(by decide : -170141183460469231731687303715884105728 ≤ -(2 : Int)^113).trans absolute.1,
    absolute.2.trans (by decide)⟩

private theorem max128 : IScalar.max .I128 = I128.max := by
  norm_num [IScalar.max, IScalarTy.numBits, I128.max_eq]

private theorem min128 : IScalar.min .I128 = I128.min := by
  norm_num [IScalar.min, IScalarTy.numBits, I128.min_eq]

private theorem u64_bound (n : U64) : n.val ≤ 2 ^ 64 := n.bv.isLt.le

private theorem i32_bound (n : I32) : n.val.natAbs ≤ 2 ^ 31 := by
  have low : -(2 : Int)^31 ≤ n.val := by scalar_tac
  have high : n.val ≤ (2 : Int)^31 := by scalar_tac
  have absolute : (n.val.natAbs : Int) ≤ (2 : Int)^31 := by
    rw [Int.natCast_natAbs, abs_le]
    exact ⟨low, high⟩
  exact_mod_cast absolute

private def termBound : Nat := 2 ^ 95

private theorem term_bound (n : U64) (x : I32) :
    ((n.val : Int) * x.val).natAbs ≤ termBound := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact (Nat.mul_le_mul (u64_bound n) (i32_bound x)).trans_eq (by decide)

private theorem contract_loop_execution (measures : Tables) (faces edges : Slice BoxIndex)
    (input : Slice I32) (output : Usize) (transpose : Bool) (size : input.length ≤ 2 ^ 18)
    (values : Fin input.length → U64)
    (read : ∀ (k : Usize) (within : k.val < input.length),
      selectedWeight measures faces edges output k transpose = ok (values ⟨k.val, within⟩))
    (index : Usize) (total : I128) (prefixBound : total.val.natAbs ≤ index.val * termBound) :
    ∃ final : I128, contract_loop measures faces edges input output transpose index total = ok final ∧
      final.val = total.val +
        ((List.ofFn (fun k : Fin input.length => ((values k).val : Int) * input.val[k.val].val)).drop index.val).sum := by
  let terms := List.ofFn (fun k : Fin input.length => ((values k).val : Int) * input.val[k.val].val)
  change ∃ final : I128, _ ∧ final.val = total.val + (terms.drop index.val).sum
  by_cases within : index.val < input.length
  · let n := values ⟨index.val, within⟩
    let word := input.val[index.val]
    let term : Int := (n.val : Int) * word.val
    have bound := term_bound n word
    have valueFits : n.val ≤ IScalar.max .I128 := by
      rw [max128, I128.max_eq]
      exact_mod_cast (u64_bound n).trans (by decide : (2 : Nat)^64 ≤ 170141183460469231731687303715884105727)
    obtain ⟨nativeN, castN, nval⟩ := spec_imp_exists (UScalar.hcast_inBounds_spec .I128 n valueFits)
    obtain ⟨nativeWord, castWord, wordVal⟩ := spec_imp_exists
      (IScalar.cast_inBounds_spec .I128 word
        (by rw [min128, max128]; exact range128 _ ((i32_bound word).trans (by decide))))
    have termFits := range128 term (bound.trans (by decide))
    obtain ⟨product, multiplied, productVal⟩ := spec_imp_exists (I128.mul_spec
      (x := nativeN) (y := nativeWord) (by rw [nval, wordVal]; exact termFits.1)
      (by rw [nval, wordVal]; exact termFits.2))
    have productEq : product.val = term := by rw [productVal, nval, wordVal]
    have nextBudget : (total.val + product.val).natAbs ≤ (index.val + 1) * termBound := by
      rw [productEq, Nat.add_mul, Nat.one_mul]
      exact (Int.natAbs_add_le ..).trans (Nat.add_le_add prefixBound bound)
    have withinBudget : (index.val + 1) * termBound ≤ 2 ^ 113 :=
      (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt within |>.trans size)).trans_eq (by decide)
    have nextFits := range128 _ (nextBudget.trans withinBudget)
    obtain ⟨next, added, nextVal⟩ := spec_imp_exists (I128.add_spec (x := total) (y := product) nextFits.1 nextFits.2)
    have indexFits : index.val + (1#usize : Usize).val ≤ Usize.max := by
      have finiteSize : input.length ≤ Usize.max := input.length_ineq
      change index.val + 1 ≤ Usize.max
      omega
    obtain ⟨following, increased, followingVal⟩ := spec_imp_exists (Usize.add_spec indexFits)
    have inc : following.val = index.val + 1 := followingVal
    have boundNext : next.val.natAbs ≤ following.val * termBound := by
      rwa [inc, nextVal]
    have body : contract_loop.body measures faces edges input output transpose index total =
        ok (cont (following, next)) := by
      simp only [contract_loop.body, UScalar.lt_equiv, Slice.len_val, within, if_true]
      change (do
        let w ← selectedWeight measures faces edges output index transpose
        let x ← lift (UScalar.hcast .I128 w)
        let k ← input.index_usize index
        let y ← lift (IScalar.cast .I128 k)
        let p ← x * y
        let t ← total + p
        let i ← index + 1#usize
        ok (cont (i, t))) = _
      simp only [n] at castN
      simp only [word] at castWord
      simp only [read index within, bind_tc_ok, castN, slice_index input index within, castWord,
        multiplied, added, increased]
    obtain ⟨final, ran, finalVal⟩ := contract_loop_execution measures faces edges input output transpose
      size values read following next boundNext
    refine ⟨final, ?_, ?_⟩
    · change loop _ (index, total) = _
      rw [loop.eq_1]
      dsimp only
      rw [body]
      exact ran
    · have boundTerms : index.val < terms.length := by simpa [terms] using within
      have termValue : terms[index.val] = term := by simp [terms, List.getElem_ofFn, term, n, word]
      rw [List.drop_eq_getElem_cons boundTerms, termValue, List.sum_cons, ← add_assoc]
      rw [finalVal, inc, nextVal, productEq]
  · have body : contract_loop.body measures faces edges input output transpose index total =
        ok (done total) := by simp [contract_loop.body, within, UScalar.lt_equiv]
    have empty : terms.drop index.val = [] := by
      exact List.drop_eq_nil_of_le (by simpa [terms] using Nat.le_of_not_gt within)
    refine ⟨total, ?_, by rw [empty, List.sum_nil, add_zero]⟩
    change loop _ (index, total) = _
    rw [loop.eq_1]
    dsimp only
    rw [body]
termination_by input.length - index.val
decreasing_by omega

private theorem contract_execution (measures : Tables) (faces edges : Slice BoxIndex)
    (input : Slice I32) (output : Usize) (transpose : Bool) (size : input.length ≤ 2 ^ 18)
    (values : Fin input.length → U64)
    (read : ∀ (k : Usize) (within : k.val < input.length),
      selectedWeight measures faces edges output k transpose = ok (values ⟨k.val, within⟩)) :
    ∃ final : I128, contract measures faces edges input output transpose = ok final ∧
      final.val = ∑ k : Fin input.length, ((values k).val : Int) * input.val[k.val].val := by
  have zero : (0#i128 : I128).val.natAbs ≤ (0#usize : Usize).val * termBound := by
    change 0 ≤ 0 * termBound
    simp
  obtain ⟨final, ran, value⟩ :=
    contract_loop_execution measures faces edges input output transpose size values read 0#usize 0#i128 zero
  have atZero : (0#usize : Usize).val = 0 := rfl
  have totalZero : (0#i128 : I128).val = 0 := rfl
  exact ⟨final, ran, by simpa only [atZero, totalZero, List.drop_zero, List.sum_ofFn, zero_add] using value⟩

/-- The dimensions and positive-axis knot slots of all active pairs are
registered. All three positively scaled factors fit in the coefficient word. -/
structure Registered (measures : Tables) (faces edges : Slice BoxIndex) : Prop where
  indexed : ∀ (face : BoxIndex) (_ : face ∈ faces.val) (edge : BoxIndex) (_ : edge ∈ edges.val),
    axis face.axis = axis edge.axis → Indexed measures face edge
  pairFits : ∀ (face : BoxIndex) (_ : face ∈ faces.val) (edge : BoxIndex) (_ : edge ∈ edges.val),
    axis face.axis = axis edge.axis → factor measures face edge 0 * factor measures face edge 1 ≤ U64.max
  allFit : ∀ (face : BoxIndex) (_ : face ∈ faces.val) (edge : BoxIndex) (_ : edge ∈ edges.val),
    axis face.axis = axis edge.axis →
      factor measures face edge 0 * factor measures face edge 1 * factor measures face edge 2 ≤ U64.max

private theorem admitted_weight {measures : Tables} {faces edges : Slice BoxIndex}
    (registered : Registered measures faces edges)
    (face : BoxIndex) (faceMember : face ∈ faces.val) (edge : BoxIndex) (edgeMember : edge ∈ edges.val) :
    ∃ n : U64, weight measures face edge = ok n ∧ n.val = numerator measures face edge :=
  weight_execution measures face edge (registered.indexed face faceMember edge edgeMember)
    (registered.pairFits face faceMember edge edgeMember) (registered.allFit face faceMember edge edgeMember)

def atBox (boxes : Slice BoxIndex) (index : Nat) : BoxIndex :=
  boxes.val[index]?.getD ⟨.X, Array.repeat 3#usize 0#usize⟩

private theorem contract_registered (measures : Tables) (faces edges : Slice BoxIndex)
    (registered : Registered measures faces edges) (input : Slice I32) (output : Usize) (transpose : Bool)
    (inputSize : input.length = if transpose then faces.length else edges.length)
    (outputBound : output.val < if transpose then edges.length else faces.length)
    (size : input.length ≤ 2 ^ 18) :
    ∃ final : I128, contract measures faces edges input output transpose = ok final ∧
      final.val = ∑ k : Fin input.length,
        let face := atBox faces (if transpose then k.val else output.val)
        let edge := atBox edges (if transpose then output.val else k.val)
        (numerator measures face edge : Int) * input.val[k.val].val := by
  let faceAt (k : Fin input.length) := atBox faces (if transpose then k.val else output.val)
  let edgeAt (k : Fin input.length) := atBox edges (if transpose then output.val else k.val)
  have faceBound (k : Fin input.length) : (if transpose then k.val else output.val) < faces.length := by
    cases transpose
    · exact outputBound
    · rw [← show input.length = faces.length from inputSize]
      exact k.isLt
  have edgeBound (k : Fin input.length) : (if transpose then output.val else k.val) < edges.length := by
    cases transpose
    · rw [← show input.length = edges.length from inputSize]
      exact k.isLt
    · exact outputBound
  have faceMember (k : Fin input.length) : faceAt k ∈ faces.val := by
    simp only [faceAt, atBox, List.getElem?_eq_getElem (faceBound k), Option.getD_some]
    exact List.getElem_mem ..
  have edgeMember (k : Fin input.length) : edgeAt k ∈ edges.val := by
    simp only [edgeAt, atBox, List.getElem?_eq_getElem (edgeBound k), Option.getD_some]
    exact List.getElem_mem ..
  have admitted (k : Fin input.length) :=
    admitted_weight registered (faceAt k) (faceMember k) (edgeAt k) (edgeMember k)
  choose values ran value using admitted
  have read (k : Usize) (within : k.val < input.length) :
      selectedWeight measures faces edges output k transpose = ok (values ⟨k.val, within⟩) := by
    cases transpose
    · have eb : k.val < edges.length := by rw [← show input.length = edges.length from inputSize]; exact within
      have fb : output.val < faces.length := outputBound
      simpa only [selectedWeight, Bool.false_eq_true, if_false, slice_index faces output fb,
        slice_index edges k eb, bind_tc_ok, faceAt, edgeAt, atBox, List.getElem?_eq_getElem fb,
        List.getElem?_eq_getElem eb, Option.getD_some] using ran ⟨k.val, within⟩
    · have fb : k.val < faces.length := by rw [← show input.length = faces.length from inputSize]; exact within
      have eb : output.val < edges.length := outputBound
      simpa only [selectedWeight, if_true, slice_index faces k fb, slice_index edges output eb, bind_tc_ok,
        faceAt, edgeAt, atBox, List.getElem?_eq_getElem fb, List.getElem?_eq_getElem eb,
        Option.getD_some] using ran ⟨k.val, within⟩
  obtain ⟨final, execution, encoded⟩ := contract_execution measures faces edges input output transpose size values read
  refine ⟨final, execution, ?_⟩
  rw [encoded]
  exact Finset.sum_congr rfl (fun k _ => by rw [value])

/-- Native voltage action, in registered conduction face order. The reported
integer is the numerator for the grid denominator and input voltage scale. -/
theorem voltage_execution (measures : Tables) (faces edges : Slice BoxIndex)
    (registered : Registered measures faces edges) (e : Slice I32)
    (fieldSize : e.length = edges.length) (capacity : e.length ≤ 2 ^ 18)
    (face : Usize) (faceBound : face.val < faces.length) :
    ∃ final : I128, contract measures faces edges e face false = ok final ∧
      final.val = ∑ k : Fin e.length,
        (numerator measures (atBox faces face.val) (atBox edges k.val) : Int) * e.val[k.val].val :=
  contract_registered measures faces edges registered e face false fieldSize faceBound capacity

/-- Native weak-load action, in registered field edge order, uses the same
positive-coordinate coefficients with transposed indices. -/
theorem load_execution (measures : Tables) (faces edges : Slice BoxIndex)
    (registered : Registered measures faces edges) (i : Slice I32)
    (faceSize : i.length = faces.length) (capacity : i.length ≤ 2 ^ 18)
    (edge : Usize) (edgeBound : edge.val < edges.length) :
    ∃ final : I128, contract measures faces edges i edge true = ok final ∧
      final.val = ∑ k : Fin i.length,
        (numerator measures (atBox faces k.val) (atBox edges edge.val) : Int) * i.val[k.val].val :=
  contract_registered measures faces edges registered i edge true faceSize edgeBound capacity

/-- Exact positive work equality for the two actions after any common
scalings. The same statement applies to the returned integer numerators. -/
theorem work {faces edges : Nat} {K : Type*} [CommSemiring K]
    (coefficients : Fin faces → Fin edges → K) (current : Fin faces → K) (voltage : Fin edges → K) :
    (∑ f, current f * (∑ e, coefficients f e * voltage e)) =
      ∑ e, voltage e * (∑ f, coefficients f e * current f) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ac_rfl))

end Max.RegisteredBoxTransfer

/-- info: 'Max.RegisteredBoxTransfer.weight_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.RegisteredBoxTransfer.weight_execution

/-- info: 'Max.RegisteredBoxTransfer.voltage_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.RegisteredBoxTransfer.voltage_execution

/-- info: 'Max.RegisteredBoxTransfer.load_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.RegisteredBoxTransfer.load_execution

/-- info: 'Max.RegisteredBoxTransfer.work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.RegisteredBoxTransfer.work
