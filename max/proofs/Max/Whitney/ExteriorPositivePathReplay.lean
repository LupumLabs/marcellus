import Max.Frontiers.CertificateReplayArithmetic
import Max.Whitney.ExteriorPositivePathAdmission

/-! Integer replay of the bounded positive exterior path certificate. -/

namespace Max.ExteriorPositivePathReplay

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxExteriorCancellationSource.exterior_cancellation
open MaxExteriorCancellationSource.exterior_cancellation.positive_path
open CertificateReplayArithmetic (fits_i128 i32_abs u32_abs widen_i32 widen_u32)

set_option autoImplicit false

/-- The original row ID of the active port in a vertex's three physical slots. -/
abbrev activeRow := ExteriorPositivePathAdmission.activeIndex

def vertexAt (vertices : Slice ExteriorPathVertex) (j : Nat) : Option ExteriorPathVertex :=
  vertices.val[j]?

def swappedAt (vertices : Slice ExteriorPathVertex) (j : Nat) : Bool :=
  ((vertexAt vertices j).map (·.swapped)).getD false

def edgeAt (vertices : Slice ExteriorPathVertex) (j : Nat) : Int :=
  ((vertexAt vertices j).map (·.edge.val)).getD 0

def weightAt (witness : ExteriorPrefixWitness) (j : Nat) : Int :=
  (witness.weights.val[j]?.getD 0#i64).val

def residualAt (residual : Slice I32) (row : Nat) : Int :=
  (residual.val[row]?.getD 0#i32).val

def dotTerm (witness : ExteriorPrefixWitness) (residual : Slice I32) (j : Nat) : Int :=
  weightAt witness j * residualAt residual (activeRow j (swappedAt witness.vertices j))

/-- A successful replay binds the exact prefix and carries its rational gain words. -/
structure PrefixVerified (path : ExteriorPositivePath) (witness : ExteriorPrefixWitness)
    (cert : ExteriorPrefixCertificate) : Prop where
  model_denominator : witness.model_denominator = path.model.denominator
  vertex_count : witness.vertices.length = path.prefix_len.val
  weight_count : witness.weights.length = path.prefix_len.val
  denominator_positive : 0 < witness.factor_denominator.val
  halo : (vertexAt path.vertices path.prefix_len.val).map (·.swapped) = some witness.halo_swapped
  vertices : ∀ j < path.prefix_len.val, vertexAt witness.vertices j = vertexAt path.vertices j
  first_weight : 2 * weightAt witness 0 = (witness.factor_denominator.val : Int)
  next_weight : ∀ j, 0 < j → j < path.prefix_len.val →
    weightAt witness j * (path.model.denominator.val : Int) =
      weightAt witness (j - 1) * edgeAt witness.vertices (j - 1)
  row_count : cert.original_rows.val = path.model.defect.length
  tail_denominator : cert.tail_denominator.val = 3 * 4 ^ path.prefix_len.val
  tail_gain : cert.tail_squared_gain = ok (1#u64, cert.tail_denominator)
  evaluation_gain : cert.evaluation_squared_gain = ok (1#u64, 3#u64)
  factor_scale : cert.factor_denominator = ok witness.factor_denominator
  witness : cert.witness = witness

private theorem widen_i64 (x : I64) : (IScalar.cast .I128 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I128 x (by decide)

private theorem widen_u64 (x : U64) : (UScalar.hcast .I128 x).val = (x.val : Int) := by
  have bound : (x.val : Int) ≤ IScalar.max .I128 := by
    have small : x.val < 2 ^ 64 := x.hmax
    norm_num [IScalar.max, IScalarTy.numBits, I128.max_eq]
    omega
  simpa only [lift, WP.spec_ok] using UScalar.hcast_inBounds_spec .I128 x bound

private theorem i64_abs (x : I64) : x.val.natAbs ≤ 2 ^ 63 := by
  have low : -(2 : Int) ^ 63 ≤ x.val := x.hmin
  have high : x.val < (2 : Int) ^ 63 := x.hmax
  have bound : (x.val.natAbs : Int) ≤ (2 : Int) ^ 63 := by
    rw [Int.natCast_natAbs, abs_le]
    omega
  exact_mod_cast bound

private theorem word_product_abs (weight : I64) (word : I32) :
    (weight.val * word.val).natAbs ≤ 2 ^ 94 := by
  rw [Int.natAbs_mul]
  exact (Nat.mul_le_mul (i64_abs weight) (i32_abs word)).trans_eq (by decide)

private theorem multiply_weight (weight : I64) (word : I32) :
    ∃ out : I128, IScalar.cast .I128 weight * IScalar.cast .I128 word = ok out ∧
      out.val = weight.val * word.val := by
  have fits := fits_i128 _ ((word_product_abs weight word).trans (by decide))
  rw [← widen_i64 weight, ← widen_i32 word] at fits
  obtain ⟨out, ran, value⟩ := spec_imp_exists (I128.mul_spec fits.1 fits.2)
  exact ⟨out, ran, by rwa [widen_i64, widen_i32] at value⟩

private theorem scale_weight (weight : I64) (scale : U32) :
    ∃ out : I128, IScalar.cast .I128 weight * UScalar.hcast .I128 scale = ok out ∧
      out.val = weight.val * (scale.val : Int) := by
  have small : (weight.val * (scale.val : Int)).natAbs ≤ 2 ^ 95 := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul (i64_abs weight) (u32_abs scale)).trans_eq (by decide)
  have fits := fits_i128 _ (small.trans (by decide))
  rw [← widen_i64 weight, ← widen_u32 scale] at fits
  obtain ⟨out, ran, value⟩ := spec_imp_exists (I128.mul_spec fits.1 fits.2)
  exact ⟨out, ran, by rwa [widen_i64, widen_u32] at value⟩

private theorem double_weight (weight : I64) :
    ∃ out : I128, 2#i128 * IScalar.cast .I128 weight = ok out ∧ out.val = 2 * weight.val := by
  have small : (2 * weight.val).natAbs ≤ 2 ^ 64 := by
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul_left 2 (i64_abs weight)).trans_eq (by decide)
  have fits := fits_i128 _ (small.trans (by decide))
  rw [← widen_i64 weight] at fits
  obtain ⟨out, ran, value⟩ := spec_imp_exists (I128.mul_spec
    (x := 2#i128) (y := IScalar.cast .I128 weight) fits.1 fits.2)
  rw [widen_i64] at value
  exact ⟨out, ran, value⟩

private theorem uint_mul_value {x y out : U64} (run : x * y = ok out) :
    out.val = x.val * y.val := by
  have spec := UScalar.mul_equiv x y
  change UScalar.mul x y = ok out at run
  rw [run] at spec
  exact spec.2.1

private theorem read_slot {α : Type} (xs : Slice α) (i : Usize) (bound : i.val < xs.length) :
    xs.index_usize i = ok (xs.val[i.val]'bound) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem bound]

private theorem next_index (i limit : Usize) (inside : i.val < limit.val) :
    ∃ next : Usize, i + 1#usize = ok next ∧ next.val = i.val + 1 := by
  have limitFits : limit.val ≤ Usize.max := by scalar_tac
  apply spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) _)
  change i.val + 1 ≤ Usize.max
  omega

private theorem previous_index (i : Usize) (positive : 0 < i.val) :
    ∃ prev : Usize, i - 1#usize = ok prev ∧ prev.val = i.val - 1 := by
  obtain ⟨prev, ran, value, _⟩ := spec_imp_exists (Usize.sub_spec (x := i) (y := 1#usize) positive)
  exact ⟨prev, ran, value⟩

private def WeightMatches (witness : ExteriorPrefixWitness) (j : Nat) : Prop :=
  if j = 0 then 2 * weightAt witness j = (witness.factor_denominator.val : Int)
  else weightAt witness j * (witness.model_denominator.val : Int) =
    weightAt witness (j - 1) * edgeAt witness.vertices (j - 1)

private abbrev replayBody (actual : Slice ExteriorPathVertex) (witness : ExteriorPrefixWitness)
    (tail : U64) (i : Usize) :=
  replay_prefix_loop.body actual witness.model_denominator witness.vertices
    witness.factor_denominator witness.weights tail i

private theorem vertex_eq {a b : ExteriorPathVertex} (swapped : a.swapped = b.swapped)
    (edge : a.edge = b.edge) (weak : a.weak = b.weak) : a = b := by
  cases a
  cases b
  simp_all

open scoped Classical in
private theorem replay_body_inside (actual : Slice ExteriorPathVertex)
    (witness : ExteriorPrefixWitness) (tail : U64) (i : Usize)
    (inside : i.val < witness.vertices.length) (actualIn : i.val < actual.length)
    (weightIn : i.val < witness.weights.length) :
    replayBody actual witness tail i =
      if vertexAt actual i.val = vertexAt witness.vertices i.val then
        if WeightMatches witness i.val then do
          let nextTail ← tail * 4#u64
          let j ← i + 1#usize
          ok (cont (nextTail, j))
        else ok (done (.Err (.Weight i)))
      else ok (done (.Err (.Vertex i))) := by
  let a := actual.val[i.val]'actualIn
  let v := witness.vertices.val[i.val]'inside
  let w := witness.weights.val[i.val]'weightIn
  have readA : actual.index_usize i = ok a := read_slot actual i actualIn
  have readV : witness.vertices.index_usize i = ok v := read_slot witness.vertices i inside
  have readW : witness.weights.index_usize i = ok w := read_slot witness.weights i weightIn
  have actualValue : vertexAt actual i.val = some a := List.getElem?_eq_getElem actualIn
  have recordValue : vertexAt witness.vertices i.val = some v := List.getElem?_eq_getElem inside
  have weightValue : weightAt witness i.val = w.val := by
    simp only [weightAt, List.getElem?_eq_getElem weightIn, Option.getD_some, w]
  simp only [replayBody, replay_prefix_loop.body, Slice.len_val, UScalar.lt_equiv, inside,
    if_true, readA, readV, bind_tc_ok, actualValue, recordValue, Option.some.injEq]
  by_cases swaps : a.swapped = v.swapped
  · by_cases edges : a.edge = v.edge
    · by_cases weak : a.weak = v.weak
      · have equal : a = v := vertex_eq swaps edges weak
        simp only [equal, if_true, readW, bind_tc_ok, lift, UScalar.eq_equiv]
        by_cases first : i.val = 0
        · obtain ⟨twice, multiply, value⟩ := double_weight w
          have atZero : weightAt witness 0 = w.val := by simpa only [first] using weightValue
          simp [first, multiply, IScalar.eq_equiv, value, widen_u64, WeightMatches, atZero]
        · obtain ⟨prev, subtract, prevValue⟩ := previous_index i (Nat.pos_of_ne_zero first)
          have priorVertexIn : prev.val < witness.vertices.length := by omega
          have priorWeightIn : prev.val < witness.weights.length := by omega
          let oldWeight := witness.weights.val[prev.val]'priorWeightIn
          let oldWord := witness.vertices.val[prev.val]'priorVertexIn
          have readOldW : witness.weights.index_usize prev = ok oldWeight :=
            read_slot witness.weights prev priorWeightIn
          have readOldV : witness.vertices.index_usize prev = ok oldWord :=
            read_slot witness.vertices prev priorVertexIn
          have oldWeightValue : weightAt witness (i.val - 1) = oldWeight.val := by
            simp only [← prevValue, weightAt, List.getElem?_eq_getElem priorWeightIn,
              Option.getD_some, oldWeight]
          have oldEdgeValue : edgeAt witness.vertices (i.val - 1) = oldWord.edge.val := by
            simp only [← prevValue, edgeAt, vertexAt, List.getElem?_eq_getElem priorVertexIn,
              Option.map_some, Option.getD_some, oldWord]
          obtain ⟨left, mulLeft, leftValue⟩ := scale_weight w witness.model_denominator
          obtain ⟨right, mulRight, rightValue⟩ := multiply_weight oldWeight oldWord.edge
          simp [first, subtract, readOldW, readOldV, mulLeft, mulRight, IScalar.eq_equiv,
            leftValue, rightValue, WeightMatches, weightValue, oldWeightValue, oldEdgeValue]
      · have different : a ≠ v := fun same => weak (congrArg ExteriorPathVertex.weak same)
        simp [swaps, edges, weak, different]
    · have different : a ≠ v := fun same => edges (congrArg ExteriorPathVertex.edge same)
      simp [swaps, edges, different]
  · have different : a ≠ v := fun same => swaps (congrArg ExteriorPathVertex.swapped same)
    simp [swaps, different]

private abbrev replayLoop (actual : Slice ExteriorPathVertex) (witness : ExteriorPrefixWitness)
    (tail : U64) (i : Usize) :=
  replay_prefix_loop actual witness.model_denominator witness.vertices witness.factor_denominator
    witness.weights tail i

private theorem replay_from (actual : Slice ExteriorPathVertex) (witness : ExteriorPrefixWitness)
    (actualCount : witness.vertices.length ≤ actual.length)
    (weightCount : witness.vertices.length ≤ witness.weights.length) (tail : U64) (i : Usize)
    (past : i.val ≤ witness.vertices.length) (tailValue : tail.val = 3 * 4 ^ i.val) (out : U64)
    (run : replayLoop actual witness tail i = ok (.Ok out)) :
    (∀ j, i.val ≤ j → j < witness.vertices.length →
      vertexAt actual j = vertexAt witness.vertices j ∧ WeightMatches witness j) ∧
    out.val = 3 * 4 ^ witness.vertices.length := by
  change loop (fun (d, j) => replayBody actual witness d j) (tail, i) = _ at run
  rw [loop.eq_1] at run
  dsimp only at run
  by_cases inside : i.val < witness.vertices.length
  · rw [replay_body_inside actual witness tail i inside (inside.trans_le actualCount)
      (inside.trans_le weightCount)] at run
    by_cases matched : vertexAt actual i.val = vertexAt witness.vertices i.val
    · by_cases recurrence : WeightMatches witness i.val
      · obtain ⟨next, increment, nextValue⟩ := next_index i witness.vertices.len inside
        cases mulRun : (tail * 4#u64 : Result U64) with
        | fail | div => simp [matched, recurrence, mulRun] at run
        | ok nextTail =>
          have nextRun : replayLoop actual witness nextTail next = ok (.Ok out) := by
            change loop (fun p => replayBody actual witness p.1 p.2) (nextTail, next) = _
            simpa only [matched, recurrence, if_true, mulRun, increment, bind_tc_ok] using run
          have newValue : nextTail.val = 3 * 4 ^ next.val := by
            rw [uint_mul_value mulRun, tailValue, nextValue, Nat.pow_succ, Nat.mul_assoc]
            rfl
          obtain ⟨later, gain⟩ := replay_from actual witness actualCount weightCount nextTail next
            (by omega) newValue out nextRun
          refine ⟨fun j lower upper => ?_, gain⟩
          by_cases here : j = i.val
          · simpa only [here] using And.intro matched recurrence
          · exact later j (by omega) upper
      · simp [matched, recurrence] at run
    · simp [matched] at run
  · have finish : i.val = witness.vertices.length := by omega
    have stop : replayBody actual witness tail i = ok (.done (.Ok tail)) := by
      simp [replay_prefix_loop.body, UScalar.lt_equiv, inside]
    have result : tail = out := by simpa [stop] using run
    refine ⟨fun j lower upper => ?_, ?_⟩
    · omega
    · simpa only [← result, finish] using tailValue
termination_by witness.vertices.length - i.val
decreasing_by omega

/-- Successful public replay binds all recorded words to the admitted path, including the
halo bit. The returned certificate preserves the prepared weights and exact gain words. -/
theorem verify_prefix_spec {path : ExteriorPositivePath} {witness : ExteriorPrefixWitness}
    {cert : ExteriorPrefixCertificate} (positive : 0 < path.prefix_len.val)
    (run : path.verify_prefix witness = ok (.Ok cert)) : PrefixVerified path witness cert := by
  have scale : witness.model_denominator = path.model.denominator := by
    by_contra mismatch
    simp [ExteriorPositivePath.verify_prefix, mismatch] at run
  simp only [ExteriorPositivePath.verify_prefix, scale] at run
  have vertexSize : witness.vertices.len = path.prefix_len := by
    by_contra mismatch
    simp [mismatch] at run
  have weightSize : witness.weights.len = path.prefix_len := by
    by_contra mismatch
    simp [vertexSize, mismatch] at run
  have factorNonzero : witness.factor_denominator ≠ 0#u64 := by
    intro zero
    simp [vertexSize, weightSize, zero] at run
  have vertexCount : witness.vertices.length = path.prefix_len.val := by
    rw [← Slice.len_val, vertexSize]
  have weightCount : witness.weights.length = path.prefix_len.val := by
    rw [← Slice.len_val, weightSize]
  have denominatorPos : 0 < witness.factor_denominator.val := by
    apply Nat.pos_of_ne_zero
    intro zero
    exact factorNonzero (UScalar.eq_of_val_eq zero)
  simp only [vertexSize, weightSize, factorNonzero, if_false] at run
  have haloIn : path.prefix_len.val < path.vertices.length := by
    by_contra outside
    have missing : path.vertices.val[path.prefix_len.val]? = none :=
      List.getElem?_eq_none (Nat.le_of_not_gt outside)
    simp [Slice.index_usize, missing] at run
  let halo := path.vertices.val[path.prefix_len.val]'haloIn
  have readHalo : path.vertices.index_usize path.prefix_len = ok halo :=
    read_slot path.vertices path.prefix_len haloIn
  simp only [readHalo, bind_tc_ok] at run
  have sameHalo : witness.halo_swapped = halo.swapped := by
    by_contra mismatch
    simp [mismatch] at run
  cases replayRun : replay_prefix path.vertices witness with
  | fail | div => simp [sameHalo, replayRun] at run
  | ok r =>
    cases r with
    | Err e => simp [sameHalo, replayRun] at run
    | Ok tail =>
      have certificate :
          ({witness, original_rows := path.model.defect.len, tail_denominator := tail} :
            ExteriorPrefixCertificate) = cert := by
        simpa [sameHalo, replayRun] using run
      subst cert
      obtain ⟨record, tailValue⟩ := replay_from path.vertices witness (by omega) (by omega)
        3#u64 0#usize (by simp) (by simp) tail replayRun
      refine
        { model_denominator := scale
          vertex_count := vertexCount
          weight_count := weightCount
          denominator_positive := denominatorPos
          halo := ?_
          vertices := ?_
          first_weight := ?_
          next_weight := ?_
          row_count := rfl
          tail_denominator := by simpa only [vertexCount] using tailValue
          tail_gain := rfl
          evaluation_gain := rfl
          factor_scale := rfl
          witness := rfl }
      · simp [vertexAt, List.getElem?_eq_getElem haloIn, sameHalo, halo]
      · intro j inside
        exact (record j (by simp) (by omega)).1.symm
      · simpa [WeightMatches] using (record 0 (by simp) (by omega)).2
      · intro j later inside
        have satisfies := (record j (by simp) (by omega)).2
        simpa [WeightMatches, Nat.ne_of_gt later, scale] using satisfies

private theorem replay_prefix_congr (actual other : Slice ExteriorPathVertex)
    (witness : ExteriorPrefixWitness)
    (words : ∀ j < witness.vertices.length, vertexAt other j = vertexAt actual j) :
    replay_prefix other witness = replay_prefix actual witness := by
  have body : (fun s : U64 × Usize => replayBody other witness s.1 s.2) =
      (fun s => replayBody actual witness s.1 s.2) := by
    funext s
    obtain ⟨tail, i⟩ := s
    by_cases inside : i.val < witness.vertices.length
    · have read : other.index_usize i = actual.index_usize i := by
        simp only [Slice.index_usize, Slice.getElem?_Usize_eq]
        rw [show other.val[i.val]? = actual.val[i.val]? from words i.val inside]
      simp [replayBody, replay_prefix_loop.body, UScalar.lt_equiv, inside, read]
    · simp [replayBody, replay_prefix_loop.body, UScalar.lt_equiv, inside]
  change loop (fun s => replayBody other witness s.1 s.2) (3#u64, 0#usize) =
    loop (fun s => replayBody actual witness s.1 s.2) (3#u64, 0#usize)
  rw [body]

/-- The same accepted witness replays on any path with the same retained words,
coefficient scale, and active halo port. The transported certificate records the
second path's original residual length. -/
theorem verify_prefix_portable {path other : ExteriorPositivePath}
    {witness : ExteriorPrefixWitness} {cert : ExteriorPrefixCertificate}
    (run : path.verify_prefix witness = ok (.Ok cert))
    (scale : other.model.denominator = path.model.denominator)
    (width : other.prefix_len = path.prefix_len)
    (halo : (vertexAt other.vertices path.prefix_len.val).map (·.swapped) =
      (vertexAt path.vertices path.prefix_len.val).map (·.swapped))
    (words : ∀ j < path.prefix_len.val, vertexAt other.vertices j = vertexAt path.vertices j) :
    other.verify_prefix witness = ok (.Ok { cert with original_rows := other.model.defect.len }) := by
  unfold ExteriorPositivePath.verify_prefix at run ⊢
  rw [scale, width]
  have acceptedScale : witness.model_denominator = path.model.denominator := by
    by_contra mismatch
    simp [mismatch] at run
  simp only [acceptedScale] at run ⊢
  have vertexSize : witness.vertices.len = path.prefix_len := by
    by_contra mismatch
    simp [mismatch] at run
  have weightSize : witness.weights.len = path.prefix_len := by
    by_contra mismatch
    simp [vertexSize, mismatch] at run
  have positiveFactor : witness.factor_denominator ≠ 0#u64 := by
    intro zero
    simp [vertexSize, weightSize, zero] at run
  simp only [vertexSize, weightSize, positiveFactor, if_false] at run ⊢
  have count : witness.vertices.length = path.prefix_len.val := by rw [← Slice.len_val, vertexSize]
  have sameReplay : replay_prefix other.vertices witness = replay_prefix path.vertices witness :=
    replay_prefix_congr path.vertices other.vertices witness (by rwa [count])
  have read (xs : Slice ExteriorPathVertex) : xs.index_usize path.prefix_len =
      match vertexAt xs path.prefix_len.val with
      | none => fail Error.arrayOutOfBounds
      | some v => ok v := by
    cases hit : xs.val[path.prefix_len.val]? <;> simp [Slice.index_usize, vertexAt, hit]
  rw [read path.vertices] at run
  rw [read other.vertices, sameReplay]
  cases sourceHalo : vertexAt path.vertices path.prefix_len.val with
  | none => simp [sourceHalo] at run
  | some source =>
    cases destinationHalo : vertexAt other.vertices path.prefix_len.val with
    | none => simp [sourceHalo, destinationHalo] at halo
    | some destination =>
      have sameSwitch : destination.swapped = source.swapped := by
        simpa [sourceHalo, destinationHalo] using halo
      simp only [sourceHalo, bind_tc_ok] at run
      simp only [sameSwitch, bind_tc_ok]
      have checkedHalo : witness.halo_swapped = source.swapped := by
        by_contra mismatch
        simp [mismatch] at run
      cases ran : replay_prefix path.vertices witness with
      | fail | div => simp [checkedHalo, ran] at run
      | ok result =>
        cases result with
        | Err refused => simp [checkedHalo, ran] at run
        | Ok tail =>
          have sameCert :
              ({witness, original_rows := path.model.defect.len, tail_denominator := tail} :
                ExteriorPrefixCertificate) = cert := by
            simpa [checkedHalo, ran] using run
          subst cert
          simp [checkedHalo]

/-- An active row is contained in the original three-port directory. -/
theorem activeRow_lt (j count : Nat) (swapped : Bool) (inside : j < count) :
    activeRow j swapped < 3 * count := by
  cases swapped <;> simp [activeRow, ExteriorPositivePathAdmission.activeIndex] <;> omega

private theorem dotTerm_abs (witness : ExteriorPrefixWitness) (residual : Slice I32) (j : Nat) :
    (dotTerm witness residual j).natAbs ≤ 2 ^ 94 :=
  word_product_abs _ _

private theorem partial_dot_abs (witness : ExteriorPrefixWitness) (residual : Slice I32) (k : Nat) :
    (∑ j ∈ Finset.range k, dotTerm witness residual j).natAbs ≤ k * 2 ^ 94 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.succ_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add ih (dotTerm_abs witness residual k))

private theorem next_sum (witness : ExteriorPrefixWitness) (residual : Slice I32) (j : Nat)
    (total term : I128) (small : j < 16)
    (subtotal : total.val = ∑ k ∈ Finset.range j, dotTerm witness residual k)
    (termValue : term.val = dotTerm witness residual j) :
    ∃ sum : I128, total + term = ok sum ∧
      sum.val = ∑ k ∈ Finset.range (j + 1), dotTerm witness residual k := by
  have newSum : total.val + term.val = ∑ k ∈ Finset.range (j + 1), dotTerm witness residual k := by
    rw [Finset.sum_range_succ, subtotal, termValue]
  have fits := fits_i128 (total.val + term.val) (by
    rw [newSum]
    exact (partial_dot_abs witness residual (j + 1)).trans
      ((Nat.mul_le_mul_right _ (Nat.succ_le_of_lt small)).trans (by decide)))
  obtain ⟨sum, run, value⟩ := spec_imp_exists (I128.add_spec fits.1 fits.2)
  exact ⟨sum, run, value.trans newSum⟩

private abbrev evaluateLoop (cert : ExteriorPrefixCertificate) (residual : Slice I32)
    (total : I128) (i : Usize) :=
  ExteriorPrefixCertificate.evaluate_loop cert.witness.vertices cert.witness.weights residual total i

private theorem evaluate_from (cert : ExteriorPrefixCertificate) (residual : Slice I32)
    (counts : cert.witness.vertices.length = cert.witness.weights.length)
    (width : cert.witness.weights.length ≤ 16)
    (rows : 3 * cert.witness.weights.length ≤ residual.length)
    (total : I128) (i : Usize) (past : i.val ≤ cert.witness.weights.length)
    (subtotal : total.val = ∑ j ∈ Finset.range i.val, dotTerm cert.witness residual j) :
    ∃ out : I128, evaluateLoop cert residual total i = ok out ∧
      out.val = ∑ j ∈ Finset.range cert.witness.weights.length, dotTerm cert.witness residual j := by
  by_cases inside : i.val < cert.witness.weights.length
  · have vertexIn : i.val < cert.witness.vertices.length := by rwa [counts]
    let word := cert.witness.vertices.val[i.val]'vertexIn
    let weight := cert.witness.weights.val[i.val]'inside
    have rowIn : activeRow i.val word.swapped < residual.length :=
      (activeRow_lt i.val cert.witness.weights.length word.swapped inside).trans_le rows
    have maxSlot : 3 * i.val + 2 < residual.length := by omega
    obtain ⟨row, indexRun, rowValue⟩ := ExteriorPositivePathAdmission.active_index_spec
      i word.swapped (maxSlot.le.trans residual.length_ineq)
    have residualIn : row.val < residual.length := rowValue ▸ rowIn
    let sample := residual.val[row.val]'residualIn
    obtain ⟨term, mulRun, productValue⟩ := multiply_weight weight sample
    have termValue : term.val = dotTerm cert.witness residual i.val := by
      rw [productValue]
      simp [dotTerm, weightAt, swappedAt, vertexAt, residualAt, List.getElem?_eq_getElem inside,
        List.getElem?_eq_getElem vertexIn, ← rowValue, List.getElem?_eq_getElem residualIn,
        word, weight, sample]
    obtain ⟨sum, addRun, sumValue⟩ := next_sum cert.witness residual i.val total term
      (inside.trans_le width) subtotal termValue
    obtain ⟨j, increment, next⟩ := next_index i cert.witness.weights.len inside
    obtain ⟨out, run, value⟩ := evaluate_from cert residual counts width rows sum j (by omega)
      (by rw [next]; exact sumValue)
    refine ⟨out, ?_, value⟩
    change loop _ (total, i) = _
    rw [loop.eq_1]
    have step : ExteriorPrefixCertificate.evaluate_loop.body cert.witness.vertices
        cert.witness.weights residual total i = ok (cont (sum, j)) := by
      simp only [ExteriorPrefixCertificate.evaluate_loop.body, UScalar.lt_equiv, Slice.len_val,
        inside, if_true, read_slot _ _ vertexIn, read_slot _ _ inside, bind_tc_ok, lift]
      change (do
        let r ← active_index i word.swapped
        let x ← residual.index_usize r
        let p ← IScalar.cast .I128 weight * IScalar.cast .I128 x
        let t ← total + p
        let k ← i + 1#usize
        ok (cont (β := I128) (t, k))) = _
      simp only [indexRun, read_slot _ _ residualIn, bind_tc_ok]
      change (do
        let p ← IScalar.cast .I128 weight * IScalar.cast .I128 sample
        let t ← total + p
        let k ← i + 1#usize
        ok (cont (β := I128) (t, k))) = _
      simp only [mulRun, addRun, increment, bind_tc_ok]
    simpa only [evaluateLoop, ExteriorPrefixCertificate.evaluate_loop, step] using run
  · have finished : i.val = cert.witness.weights.length := by omega
    refine ⟨total, ?_, by rwa [finished] at subtotal⟩
    change loop _ (total, i) = _
    rw [loop.eq_1]
    simp [ExteriorPrefixCertificate.evaluate_loop.body, UScalar.lt_equiv, inside]
termination_by cert.witness.weights.length - i.val
decreasing_by omega

/-- On a full original residual slice, the captured evaluator returns the exact integer
dot product on the retained active rows. The prefix bound ensures every subtotal fits. -/
theorem evaluate_spec (cert : ExteriorPrefixCertificate) (residual : Slice I32)
    (length : residual.length = cert.original_rows.val)
    (counts : cert.witness.vertices.length = cert.witness.weights.length)
    (width : cert.witness.weights.length ≤ 16)
    (rows : 3 * cert.witness.weights.length ≤ cert.original_rows.val) :
    ∃ out : I128, cert.evaluate residual = ok (.Ok out) ∧
      out.val = ∑ j ∈ Finset.range cert.witness.weights.length, dotTerm cert.witness residual j := by
  obtain ⟨out, run, value⟩ := evaluate_from cert residual counts width (length ▸ rows)
    0#i128 0#usize (by simp) (by simp)
  refine ⟨out, ?_, value⟩
  simp only [evaluateLoop] at run
  simp [ExteriorPrefixCertificate.evaluate, UScalar.eq_equiv, length, run]

/-- A residual slice of the wrong original size is rejected before the dot product. -/
theorem evaluate_wrong_length (cert : ExteriorPrefixCertificate) (residual : Slice I32)
    (length : residual.length ≠ cert.original_rows.val) :
    cert.evaluate residual = ok (.Err .ResidualLength) := by
  simp [ExteriorPrefixCertificate.evaluate, length]

/-- info: 'Max.ExteriorPositivePathReplay.verify_prefix_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_prefix_spec

/-- info: 'Max.ExteriorPositivePathReplay.verify_prefix_portable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_prefix_portable

/-- info: 'Max.ExteriorPositivePathReplay.evaluate_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evaluate_spec

/-- info: 'Max.ExteriorPositivePathReplay.evaluate_wrong_length' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evaluate_wrong_length

end Max.ExteriorPositivePathReplay
