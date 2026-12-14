import Navier.Stokes3MixedLookupCapture.Types
import Navier.Stokes3MixedLookupCapture.SearchCore
import Navier.FreeSurfaceResponsePiecewiseChargeSource.FunsExternal

open Aeneas Aeneas.Std Result

/-- Rust array ordering is lexicographic. -/
private def lexCompare {T U O : Type} (cmp : T → U → Result O) (equal : O)
    [DecidableEq O] (lt gt : O) : List T → List U → Result O
  | [], [] => ok equal
  | [], _ :: _ => ok lt
  | _ :: _, [] => ok gt
  | a :: atail, b :: btail => do
      let order ← cmp a b
      if order = equal then lexCompare cmp equal lt gt atail btail else ok order

@[rust_fun "core::array::{core::cmp::PartialOrd<[@T; @N], [@T; @N]>}::partial_cmp"]
def Array.Insts.CoreCmpPartialOrdArray.partial_cmp
    {T : Type} {N : Usize} (inst : core.cmp.PartialOrd T T)
    (a b : Array T N) : Result (Option Ordering) :=
  lexCompare inst.partial_cmp (some .eq) (some .lt) (some .gt) a.val b.val

@[rust_fun "core::array::{core::cmp::PartialOrd<[@T; @N], [@T; @N]>}::lt"]
def Array.Insts.CoreCmpPartialOrdArray.lt
    {T : Type} {N : Usize} (inst : core.cmp.PartialOrd T T)
    (a b : Array T N) : Result Bool :=
  core.cmp.PartialOrd.lt_body (Array.Insts.CoreCmpPartialOrdArray.partial_cmp inst) a b

@[rust_fun "core::array::{core::cmp::Ord<[@T; @N], [@T; @N]>}::cmp"]
def Array.Insts.CoreCmpOrd.cmp
    {T : Type} {N : Usize} (inst : core.cmp.Ord T)
    (a b : Array T N) : Result Ordering :=
  lexCompare inst.cmp .eq .lt .gt a.val b.val

/-- The search retains the pinned standard library's base and size updates.
Indices use checked Lean lookups in place of Rust's unchecked accesses. -/
private def searchByKey {T B F : Type} (getKey : core.ops.function.FnMut F T B)
    (order : core.cmp.Ord B) (xs : Slice T) (key : B) (f : F) (base size : Nat) :
    Result (core.result.Result Usize Usize) :=
  if size = 0 then
    ok (.Err (Usize.ofNat 0))
  else if _next : 1 < size then do
    let mid := base + size / 2
    let x ← Result.ofOption xs.val[mid]? .arrayOutOfBounds
    let (probe, f') ← getKey.call_mut f x
    let cmp ← order.cmp probe key
    searchByKey getKey order xs key f' (if cmp = .gt then base else mid) (size - size / 2)
  else do
    let x ← Result.ofOption xs.val[base]? .arrayOutOfBounds
    let (probe, _) ← getKey.call_mut f x
    let cmp ← order.cmp probe key
    let index := base + if cmp = .lt then 1 else 0
    let index ← (if fits : index < 2 ^ UScalarTy.Usize.numBits then ok (Usize.ofNatCore index fits)
      else fail .maximumSizeExceeded)
    if cmp = .eq then ok (.Ok index) else ok (.Err index)
termination_by size
decreasing_by omega

@[rust_fun "core::slice::{[@T]}::binary_search_by_key"]
def core.slice.Slice.binary_search_by_key {T B F : Type}
    (getKey : core.ops.function.FnMut F T B) (order : core.cmp.Ord B)
    (xs : Slice T) (key : B) (f : F) : Result (core.result.Result Usize Usize) :=
  searchByKey getKey order xs key f 0 xs.val.length

namespace NavierStokes3MixedLookupCapture

/-- An array key is ordered by its three widened signed values. -/
def arrayKey {N : Usize} (a : Array I64 N) : List Int := a.val.map IScalar.val

private theorem lexCompare_I64 (a b : List I64) :
    lexCompare
      core.cmp.OrdI64.cmp .eq .lt .gt a b =
      ok (orderAt (a.map IScalar.val) (b.map IScalar.val)) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [lexCompare, orderAt]
    | cons y ys =>
      have less : ([] : List Int) < y.val :: ys.map IScalar.val := .nil
      simp [lexCompare, orderAt, less]
  | cons x xs ih =>
    cases b with
    | nil =>
      have less : ([] : List Int) < x.val :: xs.map IScalar.val := .nil
      simp [lexCompare, orderAt, less, less.not_gt]
    | cons y ys =>
      simp only [lexCompare, List.map_cons]
      change (do
        let o ← (ok (compare x.val y.val) : Result Ordering)
        if o = Ordering.eq then
          lexCompare
            core.cmp.OrdI64.cmp .eq .lt .gt xs ys
        else ok o) = _
      simp only [bind_tc_ok]
      rcases lt_trichotomy x.val y.val with lt | eq | gt
      · have cmp : compare x.val y.val = .lt := compare_lt_iff_lt.mpr lt
        have head : (x.val :: xs.map IScalar.val) < (y.val :: ys.map IScalar.val) := .rel lt
        simp [cmp, orderAt_lt.mpr head]
      · have cmp : compare x.val y.val = .eq := compare_eq_iff_eq.mpr eq
        have left : (x.val :: xs.map IScalar.val) < (y.val :: ys.map IScalar.val) ↔
            xs.map IScalar.val < ys.map IScalar.val := by
          change List.Lex (· < ·) _ _ ↔ _
          simp [List.cons_lex_cons_iff, eq]
        have right : (y.val :: ys.map IScalar.val) < (x.val :: xs.map IScalar.val) ↔
            ys.map IScalar.val < xs.map IScalar.val := by
          change List.Lex (· < ·) _ _ ↔ _
          simp [List.cons_lex_cons_iff, eq]
        simp only [cmp, if_true, ih, orderAt, left, right]
        by_cases ab : xs.map IScalar.val < ys.map IScalar.val
        · simp [ab]
        · by_cases ba : ys.map IScalar.val < xs.map IScalar.val <;> simp [ab, ba]
      · have cmp : compare x.val y.val = .gt := compare_gt_iff_gt.mpr gt
        have head : (y.val :: ys.map IScalar.val) < (x.val :: xs.map IScalar.val) := .rel gt
        simp [cmp, orderAt_gt.mpr head]

theorem array_compare {N : Usize} (a b : Array I64 N) :
    Array.Insts.CoreCmpOrd.cmp core.cmp.OrdI64 a b =
      ok (orderAt (arrayKey a) (arrayKey b)) := by
  exact lexCompare_I64 a.val b.val

private theorem search_eq_of_pure_key {T B F : Type}
    (getKey : core.ops.function.FnMut F T B) (order : core.cmp.Ord B)
    (xs : Slice T) (key : B) (f : F) (read : T → B)
    (pure : ∀ (f' : F) x, getKey.call_mut f' x = ok (read x, f'))
    (base size : Nat) :
    searchByKey getKey order xs key f base size =
      searchBy xs (fun x => order.cmp (read x) key) base size := by
  induction size using Nat.strong_induction_on generalizing base with
  | h size ih =>
    rw [searchByKey, searchBy]
    by_cases zero : size = 0
    · simp only [if_pos zero]
    · simp only [if_neg zero]
      by_cases larger : 1 < size
      · simp only [dif_pos larger, if_pos larger]
        cases at_mid : xs.val[base + size / 2]? with
        | none => rfl
        | some x =>
          simp only [Result.ofOption, bind_tc_ok, pure]
          change (do
            let cmp ← order.cmp (read x) key
            searchByKey getKey order xs key f
              (if cmp = Ordering.gt then base else base + size / 2) (size - size / 2)) = _
          cases cmp : order.cmp (read x) key with
          | ok value =>
            simp only [bind_tc_ok]
            exact ih (size - size / 2) (by omega) _
          | fail e => rfl
          | div => rfl
      · simp only [dif_neg larger, if_neg larger]
        cases at_base : xs.val[base]? with
        | none => rfl
        | some x =>
          simp only [Result.ofOption, bind_tc_ok, pure, indexWord]
          rfl

theorem binary_search_pure {T B F : Type}
    (getKey : core.ops.function.FnMut F T B) (order : core.cmp.Ord B)
    (xs : Slice T) (key : B) (f : F) (read : T → B)
    (pure : ∀ (f' : F) x, getKey.call_mut f' x = ok (read x, f')) :
    core.slice.Slice.binary_search_by_key getKey order xs key f =
      searchBy xs (fun x => order.cmp (read x) key) 0 xs.val.length :=
  search_eq_of_pure_key getKey order xs key f read pure 0 xs.val.length

end NavierStokes3MixedLookupCapture

namespace Aeneas.Std.core.option.Option

abbrev ok_or {T E : Type} (o : Option T) (err : E) : Result (core.result.Result T E) :=
  NavierFreeSurfaceResponsePiecewiseChargeSource.core.option.Option.ok_or o err

end Aeneas.Std.core.option.Option

namespace Aeneas.Std.core.result.Result

abbrev map_err {T E F O : Type} (inst : core.ops.function.FnOnce O E F)
    (r : core.result.Result T E) (f : O) : Aeneas.Std.Result (core.result.Result T F) :=
  NavierFreeSurfaceResponsePiecewiseChargeSource.core.result.Result.map_err inst r f

end Aeneas.Std.core.result.Result

/-- info: 'NavierStokes3MixedLookupCapture.binary_search_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedLookupCapture.binary_search_pure
