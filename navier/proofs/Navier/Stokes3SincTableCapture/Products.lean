import Navier.Stokes3SincTableCapture.Funs
import Navier.Stokes3PressureStepCapture.Pressure

/-! The actual emitted signed products and their row-major storage order. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3SincTableCapture.cartesian.stokes3.certificate.observation.row
open Navier.Stokes3ProjectionBoxCapture (Endpoints word endpoint boxBound encloses)

namespace NavierStokes3SincTableCapture

set_option autoImplicit false
set_option maxHeartbeats 450000

abbrev AxisWord := Array I64 2#usize
abbrev AxisTable := alloc.vec.Vec AxisWord
abbrev ProductTable := alloc.vec.Vec Endpoints
abbrev q48 : ℤ := 2^48

/-- Exact signed widening of the two words read by the native product loop. -/
def widen (x : AxisWord) : Endpoints :=
  Array.make 2#usize [core.convert.num.FromI128I64.from (word x (0 : Fin 2)),
    core.convert.num.FromI128I64.from (word x (1 : Fin 2))]

private theorem word_read {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (j : Fin n.val) (same : i.val = j.val) : Array.index_usize a i = ok (word a j) := by
  have inside : i.val < a.length := by
    change i.val < a.val.length
    rw [a.length_eq, same]
    exact j.isLt
  obtain ⟨out, called, value⟩ := spec_imp_exists (Array.index_usize_spec a i inside)
  refine called.trans (congrArg ok ?_)
  unfold word
  rw [value]
  congr

private theorem index_vec {α : Type} (xs : alloc.vec.Vec α) (j : Usize)
    (inside : j.val < xs.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) xs j =
      ok (xs.val[j.val]'inside) := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨out, call, value⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec xs j inside)
  rw [call, value]

private theorem product_same : kernel.product =
    NavierStokes3PressureStepCapture.cartesian.stokes3.certificate.observation.row.kernel.product := rfl

private theorem rounded_same : kernel.rounded =
    NavierStokes3RowIntervalCapture.cartesian.stokes3.certificate.observation.row.kernel.rounded := by
  unfold kernel.rounded NavierStokes3RowIntervalCapture.cartesian.stokes3.certificate.observation.row.kernel.rounded
  unfold kernel.ceil_shift NavierStokes3RowIntervalCapture.cartesian.stokes3.certificate.observation.row.kernel.ceil_shift
  rw [kernel.FRACTION, NavierStokes3RowIntervalCapture.cartesian.stokes3.certificate.observation.row.kernel.FRACTION]

/-- List denotation of one loop cell. Under the table bounds the default case
is unreachable, as `cell_encloses` shows. -/
def cell (x y : Endpoints) : Endpoints :=
  match (do let product ← kernel.product x y; kernel.rounded product) with
  | ok out => out
  | _ => Array.make 2#usize [0#i128, 0#i128]

/-- Both extrema and the subsequent Q48 rescaling use the actual signed
interval kernels. -/
theorem cell_encloses (x y : Endpoints) (hx : boxBound x q48) (hy : boxBound y q48) :
    ∃ product, kernel.product x y = ok product ∧ kernel.rounded product = ok (cell x y) ∧
      boxBound (cell x y) q48 ∧
      ∀ s t : ℝ, encloses x ((2 : ℝ)^48 * s) → encloses y ((2 : ℝ)^48 * t) →
        encloses (cell x y) ((2 : ℝ)^48 * (s * t)) := by
  obtain ⟨p, pCall, pBound, hp⟩ := Navier.Stokes3PressureStepCapture.product_box x y hx hy (by decide)
  rw [← product_same] at pCall
  have safe : I128.min < (endpoint p 1).val := by
    have lower := (abs_le.mp pBound.2).1
    rw [I128.min_eq]
    norm_num at lower ⊢
    omega
  obtain ⟨out, outCall, lower, upper⟩ := Navier.Stokes3RowIntervalCapture.rounded_returns p safe
  have roundedCall : kernel.rounded p = ok out := by rw [rounded_same]; exact outCall
  have val : cell x y = out := by simp only [cell, pCall, bind_tc_ok, roundedCall]
  have pos : 0 < q48 := by decide
  have floor_bound (z : ℤ) (fit : |z| ≤ q48 * q48) : |z / q48| ≤ q48 := by
    obtain ⟨lo, hi⟩ := abs_le.mp fit
    exact abs_le.mpr ⟨Int.le_ediv_of_mul_le pos (by rw [neg_mul]; exact lo),
      Int.ediv_le_of_le_mul pos hi⟩
  rw [val]
  refine ⟨p, pCall, roundedCall, ?_, ?_⟩
  · unfold boxBound
    rw [lower, upper, abs_neg]
    exact ⟨floor_bound _ pBound.1, floor_bound _ (by rw [abs_neg]; exact pBound.2)⟩
  · intro s t hs ht
    obtain ⟨out', outCall', lo, hi⟩ :=
      Navier.Stokes3RowIntervalCapture.rounded_encloses p safe (hp _ _ hs ht).1 (hp _ _ hs ht).2
    have same : out' = out := Result.ok.inj (outCall'.symm.trans outCall)
    rw [same] at lo hi
    have equality : (2 : ℝ)^48 * s * ((2 : ℝ)^48 * t) / (2 : ℝ)^48 = (2 : ℝ)^48 * (s * t) := by
      apply (div_eq_iff (by positivity : (2 : ℝ)^48 ≠ 0)).mpr
      ring
    rw [equality] at lo hi
    exact ⟨lo, hi⟩

/-- The exact input range checked on both native axes. -/
def AxisCap (xs : AxisTable) : Prop :=
  ∀ n : Fin xs.val.length, boxBound (widen (xs.val.get n)) q48

private theorem advance {α : Type} (xs : alloc.vec.Vec α) (j : Usize) (inside : j.val < xs.val.length) :
    ∃ k, j + 1#usize = ok k ∧ k.val = j.val + 1 := by
  apply spec_imp_exists (Usize.add_spec (x := j) (y := 1#usize) ?_)
  have max := alloc.vec.Vec.len_ineq xs
  change j.val + 1 ≤ Usize.max
  omega

private theorem inner_returns (second : AxisTable) (x : Endpoints) (out : ProductTable) (j : Usize)
    (prior : List Endpoints) (cap : prior.length + second.val.length ≤ Usize.max)
    (fit : boxBound x q48) (secondFit : AxisCap second) (index : j.val ≤ second.val.length)
    (contents : out.val = prior ++ (second.val.take j.val).map (fun y => cell x (widen y))) :
    ∃ matrix, kernel.sinc_products_loop0_loop0 second out x j = ok matrix ∧
      matrix.val = prior ++ second.val.map (fun y => cell x (widen y)) := by
  let n := second.val.length
  let f := fun y => cell x (widen y)
  let inv := fun state : ProductTable × Usize => state.2.val ≤ n ∧
    state.1.val = prior ++ (second.val.take state.2.val).map f
  let post := fun result : ProductTable => result.val = prior ++ second.val.map f
  have running : kernel.sinc_products_loop0_loop0 second out x j ⦃ post ⦄ := by
    unfold kernel.sinc_products_loop0_loop0
    apply loop.spec_decr_nat (measure := fun state : ProductTable × Usize => n - state.2.val) (inv := inv)
    · rintro ⟨acc,k⟩ ⟨kBound,kContents⟩
      change k.val ≤ n at kBound
      by_cases inside : k.val < n
      · let y := second.val[k.val]'inside
        have yCall : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice AxisWord) second k = ok y :=
          index_vec second k inside
        have yFit := secondFit ⟨k.val,inside⟩
        obtain ⟨p,pCall,cellCall,_,_⟩ := cell_encloses x (widen y) fit yFit
        have pushRoom : acc.val.length < Usize.max := by
          rw [kContents, List.length_append, List.length_map, List.length_take, min_eq_left kBound]
          omega
        obtain ⟨next,pushCall,nextContents⟩ := spec_imp_exists (alloc.vec.Vec.push_spec acc (f y) pushRoom)
        obtain ⟨k', inc, incValue⟩ := advance second k inside
        have more : k < alloc.vec.Vec.len second := by
          change k.val < (alloc.vec.Vec.len second).val
          rwa [alloc.vec.Vec.len_val]
        have body : kernel.sinc_products_loop0_loop0.body second x acc k = ok (ControlFlow.cont (β := ProductTable) (next,k')) := by
          simp only [kernel.sinc_products_loop0_loop0.body, if_pos more, yCall,
            word_read y 0#usize (0 : Fin 2) rfl, word_read y 1#usize (1 : Fin 2) rfl,
            lift, bind_tc_ok, inc]
          change (do
            let product ← kernel.product x (widen y)
            let value ← kernel.rounded product
            let result ← alloc.vec.Vec.push acc value
            ok (ControlFlow.cont (β := ProductTable) (result,k'))) = ok (ControlFlow.cont (β := ProductTable) (next,k'))
          simp only [pCall, bind_tc_ok, cellCall]
          change (do
            let result ← alloc.vec.Vec.push acc (f y)
            ok (ControlFlow.cont (β := ProductTable) (result,k'))) = ok (ControlFlow.cont (β := ProductTable) (next,k'))
          simp only [pushCall, bind_tc_ok]
        simp only [body, spec_ok]
        refine ⟨⟨by change k'.val ≤ n; omega, ?_⟩, by omega⟩
        change next.val = prior ++ (second.val.take k'.val).map f
        rw [nextContents, kContents, incValue, List.take_succ_eq_append_getElem inside,
          List.map_append, List.map_cons, List.map_nil, List.append_assoc]
      · have done : ¬ k < alloc.vec.Vec.len second := by
          change ¬ k.val < (alloc.vec.Vec.len second).val
          rwa [alloc.vec.Vec.len_val]
        simp only [kernel.sinc_products_loop0_loop0.body, if_neg done, spec_ok]
        change acc.val = prior ++ second.val.map f
        rw [kContents, show k.val = second.val.length by omega, List.take_length]
    · exact ⟨index,contents⟩
  exact spec_imp_exists running

private def rows (first : List AxisWord) (second : AxisTable) : List Endpoints :=
  first.flatMap (fun x => second.val.map (fun y => cell (widen x) (widen y)))

private theorem rows_length (first : List AxisWord) (second : AxisTable) :
    (rows first second).length = first.length * second.val.length := by
  induction first with
  | nil => simp [rows]
  | cons head tail ih =>
    change (second.val.map (fun y => cell (widen head) (widen y)) ++ rows tail second).length =
      (tail.length + 1) * second.val.length
    rw [List.length_append, List.length_map, ih, Nat.succ_mul, Nat.add_comm]

private theorem outer_returns (first second : AxisTable) (out : ProductTable) (i : Usize)
    (cap : first.val.length * second.val.length ≤ Usize.max)
    (firstFit : AxisCap first) (secondFit : AxisCap second) (index : i.val ≤ first.val.length)
    (contents : out.val = rows (first.val.take i.val) second) :
    ∃ matrix, kernel.sinc_products_loop0 first second out i = ok matrix ∧
      matrix.val = rows first.val second := by
  let n := first.val.length
  let inv := fun state : ProductTable × Usize => state.2.val ≤ n ∧
    state.1.val = rows (first.val.take state.2.val) second
  let post := fun result : ProductTable => result.val = rows first.val second
  have running : kernel.sinc_products_loop0 first second out i ⦃ post ⦄ := by
    unfold kernel.sinc_products_loop0
    apply loop.spec_decr_nat (measure := fun state : ProductTable × Usize => n - state.2.val) (inv := inv)
    · rintro ⟨acc,k⟩ ⟨kBound,kContents⟩
      change k.val ≤ n at kBound
      by_cases inside : k.val < n
      · let x := first.val[k.val]'inside
        let prior := rows (first.val.take k.val) second
        have xCall : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice AxisWord) first k = ok x :=
          index_vec first k inside
        have xFit := firstFit ⟨k.val,inside⟩
        have room : prior.length + second.val.length ≤ Usize.max := by
          unfold prior
          rw [rows_length, List.length_take, min_eq_left kBound, ← Nat.succ_mul]
          exact (Nat.mul_le_mul_right _ inside).trans cap
        have initial : acc.val = prior ++ (second.val.take (0#usize : Usize).val).map
            (fun y => cell (widen x) (widen y)) := by
          simpa only [show (0#usize : Usize).val = 0 from rfl, List.take_zero, List.map_nil, List.append_nil]
            using kContents
        obtain ⟨next, runInner, nextContents⟩ := inner_returns second (widen x) acc 0#usize prior room
          xFit secondFit (Nat.zero_le _) initial
        obtain ⟨k', inc, incValue⟩ := advance first k inside
        have more : k < alloc.vec.Vec.len first := by
          change k.val < (alloc.vec.Vec.len first).val
          rwa [alloc.vec.Vec.len_val]
        have body : kernel.sinc_products_loop0.body first second acc k = ok (ControlFlow.cont (β := ProductTable) (next,k')) := by
          simp only [kernel.sinc_products_loop0.body, if_pos more, xCall,
            word_read x 0#usize (0 : Fin 2) rfl, word_read x 1#usize (1 : Fin 2) rfl,
            lift, bind_tc_ok, inc]
          change (do
            let result ← kernel.sinc_products_loop0_loop0 second acc (widen x) 0#usize
            ok (ControlFlow.cont (β := ProductTable) (result,k'))) = ok (ControlFlow.cont (β := ProductTable) (next,k'))
          simp only [runInner, bind_tc_ok]
        simp only [body, spec_ok]
        refine ⟨⟨by change k'.val ≤ n; omega, ?_⟩, by omega⟩
        change next.val = rows (first.val.take k'.val) second
        rw [nextContents, incValue, List.take_succ_eq_append_getElem inside]
        simp only [prior, rows, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, x]
      · have done : ¬ k < alloc.vec.Vec.len first := by
          change ¬ k.val < (alloc.vec.Vec.len first).val
          rwa [alloc.vec.Vec.len_val]
        simp only [kernel.sinc_products_loop0.body, if_neg done, spec_ok]
        change acc.val = rows first.val second
        rw [kContents, show k.val = first.val.length by omega, List.take_length]
    · exact ⟨index,contents⟩
  exact spec_imp_exists running

private theorem rows_word (first : List AxisWord) (second : AxisTable) (i j : ℕ)
    (hi : i < first.length) (hj : j < second.val.length) :
    (rows first second)[i * second.val.length + j]'(by
        rw [rows_length]
        calc
          _ < (i + 1) * second.val.length := by rw [Nat.succ_mul]; omega
          _ ≤ _ := Nat.mul_le_mul_right _ hi) = cell (widen first[i]) (widen second.val[j]) := by
  induction first generalizing i with
  | nil => simp at hi
  | cons head tail ih =>
    cases i with
    | zero =>
      have inside : j < (second.val.map (fun y => cell (widen head) (widen y))).length := by simpa using hj
      simp [rows, List.getElem_append_left inside]
    | succ i =>
      have htail : i < tail.length := by simpa using hi
      have outside : (second.val.map (fun y => cell (widen head) (widen y))).length ≤
          (i + 1) * second.val.length + j := by
        rw [List.length_map, Nat.succ_mul]
        omega
      have sub : (i + 1) * second.val.length + j - second.val.length = i * second.val.length + j := by
        rw [Nat.succ_mul]
        omega
      simpa only [rows, List.flatMap_cons, List.getElem_append_right outside, List.length_map, sub,
        List.getElem_cons_succ] using ih i htail

/-- The native nested loops return the exact row-major vector of directed
signed products. The two axis tables are the actual arrays read from `frame`. -/
theorem sinc_products_returns (frame : kernel.Frame)
    (cap : (word frame.sinc (0 : Fin 2)).val.length * (word frame.sinc (1 : Fin 2)).val.length ≤ 2^20)
    (fit : ∀ i : Fin 2, AxisCap (word frame.sinc i)) :
    let first := word frame.sinc (0 : Fin 2)
    let second := word frame.sinc (1 : Fin 2)
    ∃ matrix, kernel.sinc_products frame = ok matrix ∧
      matrix.val.length = first.val.length * second.val.length ∧
      ∀ (i : Fin first.val.length) (j : Fin second.val.length) (k : Fin matrix.val.length),
        k.val = i.val * second.val.length + j.val →
        matrix.val.get k = cell (widen (first.val.get i)) (widen (second.val.get j)) := by
  intro first second
  have maxCap : (2 : ℕ)^20 ≤ Usize.max := by
    exact (show (2 : ℕ)^20 ≤ 4294967295 by decide).trans Usize.cMax_bound_concrete.1
  have room : first.val.length * second.val.length ≤ Usize.max := cap.trans maxCap
  have scalarRoom : (alloc.vec.Vec.len first).val * (alloc.vec.Vec.len second).val ≤ Usize.max := by
    rwa [alloc.vec.Vec.len_val, alloc.vec.Vec.len_val]
  obtain ⟨size, sizeCall, _⟩ := spec_imp_exists (Usize.mul_spec (x := alloc.vec.Vec.len first) (y := alloc.vec.Vec.len second) scalarRoom)
  let out := alloc.vec.Vec.with_capacity Endpoints size
  obtain ⟨matrix, loopCall, contents⟩ := outer_returns first second out 0#usize room (fit 0) (fit 1)
    (Nat.zero_le _) rfl
  refine ⟨matrix, ?_, by rw [contents, rows_length], ?_⟩
  · simp only [kernel.sinc_products, word_read frame.sinc 0#usize (0 : Fin 2) rfl,
      word_read frame.sinc 1#usize (1 : Fin 2) rfl, bind_tc_ok]
    change (do
      let allocated ← alloc.vec.Vec.len first * alloc.vec.Vec.len second
      kernel.sinc_products_loop0 first second (alloc.vec.Vec.with_capacity Endpoints allocated) 0#usize) = ok matrix
    simp only [sizeCall, bind_tc_ok]
    exact loopCall
  · intro i j k offset
    change matrix.val[k.val] = cell (widen first.val[i.val]) (widen second.val[j.val])
    rw [List.getElem_of_eq contents]
    simpa only [← offset] using rows_word first.val second i.val j.val i.isLt j.isLt

/-- info: 'NavierStokes3SincTableCapture.sinc_products_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sinc_products_returns

end NavierStokes3SincTableCapture
