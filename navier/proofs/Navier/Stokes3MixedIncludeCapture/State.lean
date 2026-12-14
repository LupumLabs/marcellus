import Navier.Stokes3MixedIncludeCapture.Products

/-! Exact one-row effects of the emitted mixed collector update. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3MixedIncludeCapture.cartesian.stokes3.certificate.observation.row
open NavierStokes3MixedLookupCapture (arrayKey array_compare binary_search_pure orderAt searchBy_returns)

namespace NavierStokes3MixedIncludeCapture

set_option autoImplicit false

abbrev Key := Array I64 3#usize
abbrev Word := I128 × U8

def outputKey (o : mixed.Output) : List Int := arrayKey o.physical

def fill (physical : Key) (word : Word) (o : mixed.Output) : mixed.Output :=
  if outputKey o = arrayKey physical then { o with word := some word } else o

theorem fill_key (physical : Key) (word : Word) (o : mixed.Output) :
    outputKey (fill physical word o) = outputKey o := by
  unfold fill
  split <;> rfl

/-- Exact source update for the demanded physical key. It overwrites only
the matching word, leaves every other row intact, and never changes keys. -/
theorem include_output_returns (outputs : Slice mixed.Output) (physical : Key) (raw qHi : I128)
    (bin : Usize) (sorted : outputs.val.Pairwise (fun a b => outputKey a < outputKey b))
    (raw0 : 0 ≤ raw.val) (rawCap : raw.val < 2^62)
    (radius0 : 0 ≤ qHi.val) (radiusCap : qHi.val < 2^56) (binCap : bin.val < 64) :
    ∃ pair : Word, pair.1.val = momentWord raw.val qHi.val ∧ pair.2.val = bin.val ∧
      mixed.include_output outputs physical raw qHi bin ⦃ out =>
        out.val = outputs.val.map (fill physical pair) ∧
        out.val.map outputKey = outputs.val.map outputKey ⦄ := by
  obtain ⟨product, productCall, productValue⟩ :=
    spec_imp_exists (first_moment_returns raw qHi raw0 rawCap radius0 radiusCap)
  obtain ⟨bin8, castCall, binValue⟩ :=
    spec_imp_exists (UScalar.cast_inBounds_spec .U8 bin (by
      have room : 64 ≤ UScalar.max .U8 := by rw [UScalar.max_UScalarTy_U8_eq, U8.max_eq]; decide
      omega))
  let pair := (product, bin8)
  refine ⟨pair, productValue, binValue, ?_⟩
  suffices actual : mixed.include_output outputs physical raw qHi bin ⦃ out =>
      out.val = outputs.val.map (fill physical pair) ⦄ by
    apply spec_mono actual
    intro out words
    refine ⟨words, ?_⟩
    rw [words, List.map_map]
    exact List.map_congr_left fun o _ => fill_key physical pair o
  let getKey :=
    mixed.include_output.closure.Insts.CoreOpsFunctionFnMutTupleSharedOutputArrayI643
  let order := Array.Insts.CoreCmpOrd 3#usize core.cmp.OrdI64
  let probe (o : mixed.Output) := order.cmp o.physical physical
  have exactProbe (o : mixed.Output) : probe o = ok (orderAt (outputKey o) (arrayKey physical)) := by
    exact array_compare o.physical physical
  have pure (f : mixed.include_output.closure) (o : mixed.Output) :
      getKey.call_mut f o = ok (o.physical, f) := rfl
  obtain ⟨index, search, position⟩ :=
    searchBy_returns outputs outputKey (arrayKey physical) probe exactProbe sorted
  have searchCall :
      core.slice.Slice.binary_search_by_key getKey order outputs physical () = ok index :=
    (binary_search_pure getKey order outputs physical () mixed.Output.physical pure).trans search
  have call := mixed.include_output.eq_def outputs physical raw qHi bin
  change mixed.include_output outputs physical raw qHi bin = (do
    let result ← core.slice.Slice.binary_search_by_key getKey order outputs physical ()
    match result with
    | .Ok i =>
      let word ← mixed.first_moment raw qHi
      let b ← lift (UScalar.cast .U8 bin)
      let (o, back) ← Slice.index_mut_usize outputs i
      ok (back { o with word := some (word, b) })
    | .Err _ => ok outputs) at call
  rw [call, searchCall, bind_tc_ok]
  cases index with
  | Ok i =>
    obtain ⟨inside, hit⟩ := position
    obtain ⟨indexed, atIndex, oldValue, backValue⟩ :=
      spec_imp_exists (Slice.index_mut_usize_spec outputs i inside)
    simp only [productCall, castCall, atIndex, bind_tc_ok]
    change ok (indexed.2 { indexed.1 with word := some pair }) ⦃ out => _ ⦄
    rw [spec_ok, backValue, oldValue, Slice.set_val_eq]
    apply List.ext_getElem (by simp)
    intro j hset hmap
    have inList : j < outputs.val.length := by simpa only [List.length_map] using hmap
    by_cases same : j = i.val
    · subst j
      rw [List.getElem_set_self, List.getElem_map, fill, if_pos hit]
    · have other : outputKey outputs.val[j] ≠ arrayKey physical := by
        intro wrong
        rcases lt_or_gt_of_ne same with before | after
        · have ordered := List.pairwise_iff_getElem.mp sorted j i.val inList inside before
          rw [wrong, hit] at ordered
          exact (lt_irrefl _ ordered).elim
        · have ordered := List.pairwise_iff_getElem.mp sorted i.val j inside inList after
          rw [wrong, hit] at ordered
          exact (lt_irrefl _ ordered).elim
      rw [List.getElem_set_ne (Ne.symm same), List.getElem_map, fill, if_neg other]
  | Err i =>
    rw [spec_ok]
    obtain ⟨_, left, right⟩ := position
    symm
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro o mem
    obtain ⟨j, inside, atIndex⟩ := List.getElem_of_mem mem
    have absent : outputKey o ≠ arrayKey physical := by
      rw [← atIndex]
      by_cases before : j < i.val
      · exact (left j inside before).ne
      · exact (right j inside (Nat.le_of_not_lt before)).ne'
    exact if_neg absent

private theorem threshold_shift (qHi : I128) (radius0 : 0 ≤ qHi.val) (radiusCap : qHi.val < 2^56) :
    ∃ word, qHi <<< 16#i32 = ok word ∧ word.val = qHi.val * 2^16 := by
  obtain ⟨out, call, shape, _⟩ := spec_imp_exists
    (I128.ShiftLeft_IScalar_spec qHi 16#i32 (by decide) (by decide))
  have nonneg : 0 ≤ qHi.val * 2^16 := mul_nonneg radius0 (by decide)
  have room : qHi.val * 2^16 < 2^127 := by norm_num at radiusCap ⊢; omega
  change out.val = Int.bmod (qHi.val <<< 16) I128.size at shape
  have size : I128.size = 2^128 := by rw [I128.size, I128.numBits]; rfl
  rw [size, Int.shiftLeft_eq, Arith.Int.bmod_pow2_eq_of_inBounds 127 _
      ((by decide : -(2^127 : Int) ≤ 0).trans nonneg) room] at shape
  exact ⟨out, call, shape⟩

/-- One restricted row changes at the chosen bin precisely when the upward
radius clears its threshold. Its replacement is the exact old/first maximum. -/
theorem update_restricted_returns (bins : Array I128 64#usize) (threshold qHi : I128)
    (bin : Usize) (first : I128) (radius0 : 0 ≤ qHi.val) (radiusCap : qHi.val < 2^56)
    (binCap : bin.val < 64) :
    ∃ updated, mixed.update_restricted bins threshold qHi bin first = ok updated ∧
      (updated.val.map IScalar.val) =
        if threshold.val ≤ qHi.val * 2^16 then
          (bins.val.map IScalar.val).set bin.val
            (max (bins.val[bin.val]'(by rw [bins.length_eq]; exact binCap)).val first.val)
        else bins.val.map IScalar.val := by
  obtain ⟨shifted, shiftCall, shiftValue⟩ := threshold_shift qHi radius0 radiusCap
  have iffCut : threshold ≤ shifted ↔ threshold.val ≤ qHi.val * 2^16 := by
    change threshold.val ≤ shifted.val ↔ _
    rw [shiftValue]
  by_cases take : threshold.val ≤ qHi.val * 2^16
  · have inside : bin.val < bins.length := by
      change bin.val < bins.val.length
      rw [bins.length_eq]
      exact binCap
    obtain ⟨old, read, oldValue⟩ := spec_imp_exists (Array.index_usize_spec bins bin inside)
    let chosen := if old.val < first.val then first else old
    have coreMax : core.cmp.Ord.max.default core.cmp.OrdI128 old first = ok chosen := by
      simp only [NavierStokes3MixedIncludeCapture.core.cmp.Ord.max.default,
        Aeneas.Std.core.cmp.Ord.max.default, Aeneas.Std.core.cmp.Ord.max_body,
        Aeneas.Std.core.cmp.impls.PartialOrdI128.lt, bind_tc_ok, chosen]
      by_cases order : old.val < first.val <;> simp [order]
    have chosenValue : chosen.val = max old.val first.val := by
      unfold chosen
      split
      · exact (max_eq_right (le_of_lt (by assumption))).symm
      · exact (max_eq_left (le_of_not_gt (by assumption))).symm
    obtain ⟨updated, write, exactSet⟩ := spec_imp_exists (Array.update_spec bins bin chosen inside)
    refine ⟨updated, ?_, ?_⟩
    · simp only [mixed.update_restricted, shiftCall, bind_tc_ok, if_pos (iffCut.mpr take),
        read, coreMax, write]
    · rw [if_pos take, exactSet, Array.set_val_eq, List.map_set, chosenValue, oldValue]
  · exact ⟨bins, by simp only [mixed.update_restricted, shiftCall, bind_tc_ok,
      if_neg (mt iffCut.mp take)], (if_neg take).symm⟩

end NavierStokes3MixedIncludeCapture

/-- info: 'NavierStokes3MixedIncludeCapture.include_output_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedIncludeCapture.include_output_returns

/-- info: 'NavierStokes3MixedIncludeCapture.update_restricted_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedIncludeCapture.update_restricted_returns
