import Navier.Stokes3PressureFoldCapture.Funs
import Navier.Stokes3PressureStepCapture.AnalyticLink
set_option maxHeartbeats 400000

/-! The actual emitted normal pressure traversal of the admitted support. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3PressureFoldCapture.cartesian.stokes3.certificate.observation.row
open Navier.Stokes3ProjectionBoxCapture (Row Endpoints Frequency word encloses boxBound rowPart)
open Navier.Stokes3PressureStepCapture (Words coefficientRe coefficientIm pressureContribution
  pressure_step_encloses_normalized_term)
open Navier.Stokes3Analytic
open Navier.Stokes3Analytic.Observation.HeatRowPhase

namespace NavierStokes3PressureFoldCapture

set_option autoImplicit false

abbrev Indices := Array I64 3#usize
abbrev ComplexRow := EuclideanSpace ℂ (Fin 3)

private theorem pressure_step_same : kernel.pressure_step =
    NavierStokes3PressureStepCapture.cartesian.stokes3.certificate.observation.row.kernel.pressure_step := by
  unfold kernel.pressure_step
    NavierStokes3PressureStepCapture.cartesian.stokes3.certificate.observation.row.kernel.pressure_step
  rw [kernel.ONE,
    NavierStokes3PressureStepCapture.cartesian.stokes3.certificate.observation.row.kernel.ONE,
    kernel.FRACTION,
    NavierStokes3PressureStepCapture.cartesian.stokes3.certificate.observation.row.kernel.FRACTION]
  rfl

def rowBox (x : Row) (v : ComplexRow) : Prop :=
  (∀ i : Fin 3, encloses (word (rowPart x 0 1) i) ((2 : ℝ)^48 * (v i).re)) ∧
  (∀ i : Fin 3, encloses (word (rowPart x 2 3) i) ((2 : ℝ)^48 * (v i).im))

def rowBound (x : Row) (B : ℤ) : Prop :=
  ∀ (i : Fin 3) (k : Fin 4), |(word (word x i) k).val| ≤ B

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

private theorem word_read_tangent {α : Type} (a : Array α 3#usize) (j : Usize)
    (hj : j.val < 3) : Array.index_usize a j = ok (word a (⟨j.val, hj⟩ : Fin 3)) :=
  word_read a j (⟨j.val, hj⟩ : Fin 3) rfl

private theorem index_vec {α : Type} (xs : alloc.vec.Vec α) (j : Usize)
    (inside : j.val < xs.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) xs j =
      ok (xs.val[j.val]'inside) := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨out, call, value⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec xs j inside)
  rw [call, value]

private theorem add64 (x y : I64) (lo : -(2 : ℤ)^63 ≤ x.val + y.val)
    (hi : x.val + y.val < (2 : ℤ)^63) :
    ∃ out, x + y = ok out ∧ out.val = x.val + y.val := by
  apply spec_imp_exists (I64.add_spec (x := x) (y := y) ?_ ?_)
  · rw [I64.min_eq]
    linarith
  · rw [I64.max_eq]
    omega

private theorem mul64 (x y : I64) (lo : -(2 : ℤ)^63 ≤ x.val * y.val)
    (hi : x.val * y.val < (2 : ℤ)^63) :
    ∃ out, x * y = ok out ∧ out.val = x.val * y.val := by
  apply spec_imp_exists (I64.mul_spec (x := x) (y := y) ?_ ?_)
  · rw [I64.min_eq]
    linarith
  · rw [I64.max_eq]
    omega

private theorem mulFrequency (x y : I64) (fit : |x.val * y.val| ≤ (2 : ℤ)^20) :
    ∃ g, (core.convert.num.FromI128I64.from x) * (core.convert.num.FromI128I64.from y) = ok g ∧
      g.val = x.val * y.val := by
  have hs := abs_le.mp fit
  let a := core.convert.num.FromI128I64.from x
  let b := core.convert.num.FromI128I64.from y
  have ha : a.val = x.val := core.convert.num.FromI128I64.from_val_eq x
  have hb : b.val = y.val := core.convert.num.FromI128I64.from_val_eq y
  have lo : I128.min ≤ a.val * b.val := by rw [I128.min_eq, ha, hb]; norm_num at hs ⊢; omega
  have hi : a.val * b.val ≤ I128.max := by rw [I128.max_eq, ha, hb]; norm_num at hs ⊢; omega
  obtain ⟨g, call, value⟩ := spec_imp_exists (I128.mul_spec (x := a) (y := b) lo hi)
  exact ⟨g, call, by rw [value, ha, hb]⟩

private theorem frequency_returns (frame : kernel.Frame) (p : Indices)
    (fit : ∀ j : Fin 3, |(word frame.scale j).val * (word p j).val| ≤ (2 : ℤ)^20) :
    ∃ g, kernel.frequency frame p = ok g ∧
      ∀ j : Fin 3, (word g j).val = (word frame.scale j).val * (word p j).val := by
  obtain ⟨g0, c0, v0⟩ := mulFrequency _ _ (fit 0)
  obtain ⟨g1, c1, v1⟩ := mulFrequency _ _ (fit 1)
  obtain ⟨g2, c2, v2⟩ := mulFrequency _ _ (fit 2)
  refine ⟨Array.make 3#usize [g0,g1,g2], ?_, ?_⟩
  · simp only [kernel.frequency, word_read frame.scale 0#usize (0 : Fin 3) rfl,
      word_read frame.scale 1#usize (1 : Fin 3) rfl, word_read frame.scale 2#usize (2 : Fin 3) rfl,
      word_read p 0#usize (0 : Fin 3) rfl, word_read p 1#usize (1 : Fin 3) rfl,
      word_read p 2#usize (2 : Fin 3) rfl, lift, bind_tc_ok, c0, c1, c2]
  · intro j
    fin_cases j
    · exact v0
    · exact v1
    · exact v2

theorem sinc_at_returns (frame : kernel.Frame) (products : Slice Endpoints) (b c : I64)
    (extent : ∀ j : Fin 2, 0 ≤ (word frame.extent j).val ∧ (word frame.extent j).val ≤ (2 : ℤ)^20)
    (hb : |b.val| ≤ (word frame.extent (0 : Fin 2)).val)
    (hc : |c.val| ≤ (word frame.extent (1 : Fin 2)).val)
    (size : (products.val.length : ℤ) =
      (2 * (word frame.extent (0 : Fin 2)).val + 1) * (2 * (word frame.extent (1 : Fin 2)).val + 1)) :
    ∃ id : Fin products.val.length,
      kernel.sinc_at frame products b c = ok (products.val.get id) ∧
      (id.val : ℤ) =
        (b.val + (word frame.extent (0 : Fin 2)).val) * (2 * (word frame.extent (1 : Fin 2)).val + 1) +
          c.val + (word frame.extent (1 : Fin 2)).val := by
  let e0 := word frame.extent (0 : Fin 2)
  let e1 := word frame.extent (1 : Fin 2)
  have e0Cap : 0 ≤ e0.val ∧ e0.val ≤ (2 : ℤ)^20 := extent 0
  have e1Cap : 0 ≤ e1.val ∧ e1.val ≤ (2 : ℤ)^20 := extent 1
  have hb := abs_le.mp hb
  have hc := abs_le.mp hc
  change -e0.val ≤ b.val ∧ b.val ≤ e0.val at hb
  change -e1.val ≤ c.val ∧ c.val ≤ e1.val at hc
  change (products.val.length : ℤ) = (2 * e0.val + 1) * (2 * e1.val + 1) at size
  have e1Double : 0 ≤ 2 * e1.val ∧ 2 * e1.val ≤ (2 : ℤ)^21 := by omega
  obtain ⟨twice, twiceCall, twiceVal⟩ := mul64 2#i64 e1
    (by change -(2 : ℤ)^63 ≤ 2 * e1.val; omega)
    (by change 2 * e1.val < (2 : ℤ)^63; omega)
  change twice.val = 2 * e1.val at twiceVal
  obtain ⟨width, widthCall, widthVal⟩ := add64 twice 1#i64
    (by change -(2 : ℤ)^63 ≤ twice.val + 1; omega)
    (by change twice.val + 1 < (2 : ℤ)^63; omega)
  change width.val = twice.val + 1 at widthVal
  obtain ⟨offset, offsetCall, offsetVal⟩ := add64 b e0 (by omega) (by omega)
  have wPos : 0 < width.val := by omega
  have offBound : 0 ≤ offset.val ∧ offset.val ≤ 2 * e0.val := by omega
  have mulCap : offset.val * width.val ≤ (2 : ℤ)^43 := by
    calc
      _ ≤ ((2 : ℤ)^21) * (((2 : ℤ)^21) + 1) :=
        mul_le_mul (by omega) (by omega) wPos.le (by decide)
      _ ≤ _ := by norm_num
  have mulNonneg : 0 ≤ offset.val * width.val := mul_nonneg offBound.1 wPos.le
  obtain ⟨base, baseCall, baseVal⟩ := mul64 offset width (by omega) (by omega)
  obtain ⟨prefixIndex, partialCall, partialVal⟩ := add64 base c (by omega) (by omega)
  obtain ⟨index, indexCall, indexVal⟩ := add64 prefixIndex e1 (by omega) (by omega)
  have nonneg : 0 ≤ index.val := by omega
  have indexFit : index.val < (products.val.length : ℤ) := by
    calc
      _ = offset.val * width.val + c.val + e1.val := by omega
      _ ≤ 2 * e0.val * width.val + 2 * e1.val := by
        have hh := mul_le_mul_of_nonneg_right offBound.2 wPos.le
        linarith [hc.2]
      _ < _ := by rw [size, ← show width.val = 2 * e1.val + 1 by omega]; nlinarith
  have castBound : index.val < (2 : ℤ)^UScalarTy.Usize.numBits := by
    have capLen : products.val.length ≤ Usize.max := products.property
    have capU : (Usize.max : ℤ) < (2 : ℤ)^UScalarTy.Usize.numBits := by
      rw [Usize.max, Usize.numBits]
      exact_mod_cast (show (2 : ℕ)^UScalarTy.Usize.numBits - 1 < 2^UScalarTy.Usize.numBits by
        have nn : 0 < (2 : ℕ)^UScalarTy.Usize.numBits := by positivity
        omega)
    exact indexFit.trans_le ((Int.ofNat_le.mpr capLen).trans capU.le)
  let idx := IScalar.hcast .Usize index
  have castVal : idx.val = index.val.toNat := by
    unfold idx
    rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt nonneg castBound]
  have idInside : idx.val < products.val.length := by
    rw [castVal]
    exact (Int.toNat_lt nonneg).mpr indexFit
  obtain ⟨out, call, value⟩ := spec_imp_exists (Slice.index_usize_spec products idx idInside)
  refine ⟨⟨idx.val,idInside⟩, ?_, ?_⟩
  · change kernel.sinc_at frame products b c = ok (products.val[idx.val]'idInside)
    rw [← value]
    simp only [kernel.sinc_at, word_read frame.extent 0#usize (0 : Fin 2) rfl,
      word_read frame.extent 1#usize (1 : Fin 2) rfl,
      ← show e0 = word frame.extent (0 : Fin 2) from rfl,
      ← show e1 = word frame.extent (1 : Fin 2) from rfl,
      twiceCall, widthCall, offsetCall, baseCall, partialCall, indexCall, bind_tc_ok, lift,
      ← show idx = IScalar.hcast .Usize index from rfl, call]
  · change (idx.val : ℤ) = _
    rw [castVal, Int.toNat_of_nonneg nonneg, indexVal, partialVal, baseVal, offsetVal, widthVal, twiceVal]

/-- The mathematical mode represented by one signed three-word key. -/
def modeOf (l : Indices) : Mode := fun i => (word l i).val

def lookupIndex (frame : kernel.Frame) (x y : ℤ) : ℤ :=
  (x + (word frame.extent (0 : Fin 2)).val) * (2 * (word frame.extent (1 : Fin 2)).val + 1) +
    y + (word frame.extent (1 : Fin 2)).val

def scaleOf (frame : kernel.Frame) (i : Fin 3) : ℤ := (word frame.scale i).val

noncomputable def signedTerm (frame : kernel.Frame) (l : Indices)
    (L : Lengths) (P : Trace.Patch) (v : Coeff) (m : Indices) : ComplexRow :=
  pressureContribution (wave (scaleOf frame) (modeOf l + modeOf m))
    (symbol L P (modeOf l + modeOf m)) (shifted L P v (modeOf m))

/-- Assumptions on the exact consumer inputs. A source theorem for frame
construction can discharge these hypotheses independently. -/
structure Admitted (frame : kernel.Frame) (products : Slice Endpoints) (l : Indices)
    (b c : Usize) (L : Lengths) (P : Trace.Patch) (v : Coeff) : Prop where
  supportCap : frame.support.val.length ≤ 4096
  valuesAligned : frame.values.val.length = frame.support.val.length
  tangentB : b.val < 3
  tangentC : c.val < 3
  extents : ∀ i : Fin 2, 0 ≤ (word frame.extent i).val ∧ (word frame.extent i).val ≤ (2 : ℤ)^20
  tableShape : (products.val.length : ℤ) =
    (2 * (word frame.extent (0 : Fin 2)).val + 1) * (2 * (word frame.extent (1 : Fin 2)).val + 1)
  tableCapacity : products.val.length ≤ (2 : ℕ)^20
  shiftedFits : ∀ (s : Fin frame.support.val.length) (i : Fin 3),
    |(modeOf l + modeOf (frame.support.val.get s)) i| ≤ (2 : ℤ)^20
  waveFits : ∀ (s : Fin frame.support.val.length) (i : Fin 3),
    |scaleOf frame i * (modeOf l + modeOf (frame.support.val.get s)) i| ≤ (2 : ℤ)^20
  inTable : ∀ (s : Fin frame.support.val.length) (ib ic : Fin 3),
    ib.val = b.val → ic.val = c.val →
    let p := modeOf l + modeOf (frame.support.val.get s)
    |p ib| ≤ (word frame.extent (0 : Fin 2)).val ∧
      |p ic| ≤ (word frame.extent (1 : Fin 2)).val
  window : ∀ (s : Fin frame.support.val.length) (ib ic : Fin 3) (id : Fin products.val.length),
    ib.val = b.val → ic.val = c.val →
    let p := modeOf l + modeOf (frame.support.val.get s)
    (id.val : ℤ) = lookupIndex frame (p ib) (p ic) →
    boxBound (products.val.get id) ((2 : ℤ)^48) ∧
      encloses (products.val.get id) ((2 : ℝ)^48 * symbol L P p)
  value : ∀ (s : Fin frame.support.val.length) (u : Fin frame.values.val.length), u.val = s.val →
    let coeff := frame.values.val.get u
    let z := shifted L P v (modeOf (frame.support.val.get s))
    (∀ (i : Fin 3) (j : Fin 4), |(word (word coeff i) j).val| ≤ (2 : ℤ)^56) ∧
    (∀ i : Fin 3, encloses (word (coefficientRe coeff) i) ((2 : ℝ)^48 * (z i).re)) ∧
    (∀ i : Fin 3, encloses (word (coefficientIm coeff) i) ((2 : ℝ)^48 * (z i).im))

private def perTerm : ℤ := 6 * (2 : ℤ)^56 * ((2 : ℤ)^20)^2 + 2 * (2 : ℤ)^20

private def prefixBound (s : ℕ) : ℤ := (2 : ℤ)^77 + (s : ℤ) * perTerm

private theorem prefixBound_fit (s : ℕ) (hs : s ≤ 4096) : prefixBound s ≤ (2 : ℤ)^111 := by
  have cast : (s : ℤ) ≤ 4096 := by exact_mod_cast hs
  unfold prefixBound perTerm
  norm_num at cast ⊢
  omega

private theorem prefixBound_next (s : ℕ) : prefixBound s + perTerm = prefixBound (s + 1) := by
  unfold prefixBound
  push_cast
  ring

private theorem advance {frame : kernel.Frame} (s : Usize) (inside : s.val < frame.support.val.length) :
    ∃ t, s + 1#usize = ok t ∧ t.val = s.val + 1 := by
  apply spec_imp_exists (Usize.add_spec (x := s) (y := 1#usize) ?_)
  have cap := alloc.vec.Vec.len_ineq frame.support
  change s.val + 1 ≤ Usize.max
  omega

private theorem add_mode_component (a b : I64) (fit : |a.val + b.val| ≤ (2 : ℤ)^20) :
    ∃ p, a + b = ok p ∧ p.val = a.val + b.val := by
  have h := abs_le.mp fit
  exact add64 a b (by omega) (by omega)

private theorem pressure_fold_body_next
    (frame : kernel.Frame) (products : Slice Endpoints) (l : Indices) (b c : Usize)
    (L : Lengths) (P : Trace.Patch) (v : Coeff)
    (admitted : Admitted frame products l b c L P v)
    (x : Row) (acc : ComplexRow) (s : Usize)
    (inside : s.val < frame.support.val.length) (hX : rowBound x (prefixBound s.val)) (hAcc : rowBox x acc) :
    ∃ out t, kernel.pressure_fold_loop.body frame products l b c x s = ok (.cont (out,t)) ∧
      t.val = s.val + 1 ∧ rowBound out (prefixBound t.val) ∧
      rowBox out (acc + signedTerm frame l L P v (frame.support.val[s.val]'inside)) := by
  let si : Fin frame.support.val.length := ⟨s.val, inside⟩
  let m := frame.support.val.get si
  let actualP := modeOf l + modeOf m
  let ib : Fin 3 := ⟨b.val, admitted.tangentB⟩
  let ic : Fin 3 := ⟨c.val, admitted.tangentC⟩
  have mCall := index_vec frame.support s inside
  change alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Indices) frame.support s = ok m at mCall
  have valueInside : s.val < frame.values.val.length := by rwa [admitted.valuesAligned]
  let xi : Fin frame.values.val.length := ⟨s.val, valueInside⟩
  let vWords := frame.values.val.get xi
  have valueCall := index_vec frame.values s valueInside
  change alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Words) frame.values s = ok vWords at valueCall
  have fit (i : Fin 3) : |(word l i).val + (word m i).val| ≤ (2 : ℤ)^20 := admitted.shiftedFits si i
  obtain ⟨p0, p0Call, p0Val⟩ := add_mode_component _ _ (fit 0)
  obtain ⟨p1, p1Call, p1Val⟩ := add_mode_component _ _ (fit 1)
  obtain ⟨p2, p2Call, p2Val⟩ := add_mode_component _ _ (fit 2)
  let p : Indices := Array.make 3#usize [p0,p1,p2]
  have same (i : Fin 3) : (word p i).val = actualP i := by
    fin_cases i
    · exact p0Val
    · exact p1Val
    · exact p2Val
  have along := admitted.inTable si ib ic rfl rfl
  change |actualP ib| ≤ (word frame.extent (0 : Fin 2)).val ∧
    |actualP ic| ≤ (word frame.extent (1 : Fin 2)).val at along
  obtain ⟨id, sincCall, sincIndex⟩ :=
    sinc_at_returns frame products (word p ib) (word p ic) admitted.extents
      (by rw [same ib]; exact along.1) (by rw [same ic]; exact along.2) admitted.tableShape
  have sincTag : (id.val : ℤ) = lookupIndex frame (actualP ib) (actualP ic) := by
    rw [sincIndex, same ib, same ic, lookupIndex]
  obtain ⟨hsBound, hsExact⟩ := admitted.window si ib ic id rfl rfl sincTag
  have stepFit (i : Fin 3) : |(word frame.scale i).val * (word p i).val| ≤ (2 : ℤ)^20 := by
    rw [same]
    exact admitted.waveFits si i
  obtain ⟨g, gCall, gVal⟩ := frequency_returns frame p stepFit
  have hgSound (i : Fin 3) : (word g i).val = scaleOf frame i * (modeOf l + modeOf m) i := by
    rw [gVal i, same i]
    rfl
  have hgFit (i : Fin 3) : |(word g i).val| ≤ (2 : ℤ)^20 := by rw [gVal]; exact stepFit i
  have vInfo := admitted.value si xi rfl
  obtain ⟨out, xCall, xRange, xAcc⟩ := pressure_step_encloses_normalized_term
    x vWords (products.val.get id) g (prefixBound_fit s.val (by have hh := admitted.supportCap; omega))
    hX vInfo.1 hsBound hgFit (scaleOf frame) (modeOf l) (modeOf m) hgSound L P v acc
    hAcc.1 hAcc.2 vInfo.2.1 vInfo.2.2 hsExact
  obtain ⟨t, tCall, tVal⟩ := advance (frame := frame) s inside
  refine ⟨out, t, ?_, tVal, ?_, ?_⟩
  · have enter : s < alloc.vec.Vec.len frame.support := by
      change s.val < (alloc.vec.Vec.len frame.support).val
      rwa [alloc.vec.Vec.len_val]
    unfold kernel.pressure_fold_loop.body
    simp only [if_pos enter, mCall, bind_tc_ok,
      word_read l 0#usize (0 : Fin 3) rfl, word_read l 1#usize (1 : Fin 3) rfl,
      word_read l 2#usize (2 : Fin 3) rfl, word_read m 0#usize (0 : Fin 3) rfl,
      word_read m 1#usize (1 : Fin 3) rfl, word_read m 2#usize (2 : Fin 3) rfl,
      p0Call, p1Call, p2Call, ← show p = Array.make 3#usize [p0,p1,p2] from rfl,
      word_read_tangent p b admitted.tangentB, word_read_tangent p c admitted.tangentC,
      valueCall, gCall, tCall, pressure_step_same]
    change (do
      let sinc ← kernel.sinc_at frame products (word p ib) (word p ic)
      let after ← NavierStokes3PressureStepCapture.cartesian.stokes3.certificate.observation.row.kernel.pressure_step x vWords sinc g
      ok (ControlFlow.cont (β := Row) (after, t))) = ok (ControlFlow.cont (out,t))
    simp only [sincCall, bind_tc_ok, xCall]
  · intro i j
    have equality : prefixBound s.val + 6 * (2 : ℤ)^56 * ((2 : ℤ)^20)^2 + 2 * (2 : ℤ)^20 =
        prefixBound t.val := by
      rw [tVal, ← prefixBound_next]
      unfold perTerm
      ring
    exact (xRange i j).trans_eq equality
  · change rowBox out (acc + signedTerm frame l L P v m)
    constructor
    · intro i
      have step := (xAcc i).1
      change encloses (word (rowPart out 0 1) i) ((2 : ℝ)^48 * ((acc i).re +
        (signedTerm frame l L P v m i).re)) at step
      simpa only [PiLp.add_apply, Complex.add_re] using step
    · intro i
      have step := (xAcc i).2
      change encloses (word (rowPart out 2 3) i) ((2 : ℝ)^48 * ((acc i).im +
        (signedTerm frame l L P v m i).im)) at step
      simpa only [PiLp.add_apply, Complex.add_im] using step

private noncomputable def partialSum (frame : kernel.Frame) (l : Indices)
    (L : Lengths) (P : Trace.Patch) (v : Coeff) (s : ℕ) : ComplexRow :=
  ((frame.support.val.take s).map (signedTerm frame l L P v)).sum

private theorem partialSum_next (frame : kernel.Frame) (l : Indices)
    (L : Lengths) (P : Trace.Patch) (v : Coeff)
    {s : ℕ} (inside : s < frame.support.val.length) :
    partialSum frame l L P v (s + 1) =
      partialSum frame l L P v s + signedTerm frame l L P v (frame.support.val[s]'inside) := by
  simp only [partialSum, List.take_succ_eq_append_getElem inside, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]

/-- The actual emitted fold visits every aligned signed support entry,
starting from the supplied viscous enclosure. Order in the specification is
exactly the vector order, and its prefix bounds apply at every iteration. -/
theorem pressure_fold_encloses
    (frame : kernel.Frame) (products : Slice Endpoints) (l : Indices) (b c : Usize)
    (L : Lengths) (P : Trace.Patch) (v : Coeff)
    (admitted : Admitted frame products l b c L P v)
    (seed : Row) (viscous : ComplexRow)
    (seedCap : rowBound seed ((2 : ℤ)^77)) (seedExact : rowBox seed viscous) :
    ∃ out, kernel.pressure_fold seed frame products l b c = ok out ∧
      rowBound out ((2 : ℤ)^77 + (frame.support.val.length : ℤ) *
        (6 * (2 : ℤ)^56 * ((2 : ℤ)^20)^2 + 2 * (2 : ℤ)^20)) ∧
      rowBox out (viscous + (frame.support.val.map (signedTerm frame l L P v)).sum) := by
  let n := frame.support.val.length
  let inv := fun state : Row × Usize => state.2.val ≤ n ∧
    rowBound state.1 (prefixBound state.2.val) ∧
    rowBox state.1 (viscous + partialSum frame l L P v state.2.val)
  let post := fun out : Row =>
    rowBound out (prefixBound n) ∧
    rowBox out (viscous + (frame.support.val.map (signedTerm frame l L P v)).sum)
  have running : kernel.pressure_fold seed frame products l b c ⦃ post ⦄ := by
    unfold kernel.pressure_fold kernel.pressure_fold_loop
    apply loop.spec_decr_nat (measure := fun state : Row × Usize => n - state.2.val) (inv := inv)
    · rintro ⟨x,s⟩ ⟨len, xCap, xValue⟩
      change s.val ≤ n at len
      by_cases inside : s.val < n
      · obtain ⟨out,t,call,next,range,value⟩ := pressure_fold_body_next frame products l b c L P v
          admitted x (viscous + partialSum frame l L P v s.val) s inside xCap xValue
        simp only [call, spec_ok]
        refine ⟨⟨by change t.val ≤ n; omega, range, ?_⟩, ?_⟩
        · rw [next, partialSum_next frame l L P v inside, ← add_assoc]
          exact value
        · omega
      · have lenEq : s.val = n := by omega
        have done : ¬ s < alloc.vec.Vec.len frame.support := by
          change ¬ s.val < (alloc.vec.Vec.len frame.support).val
          rw [alloc.vec.Vec.len_val]
          exact inside
        simp only [kernel.pressure_fold_loop.body, if_neg done, spec_ok]
        refine ⟨by rwa [lenEq] at xCap, ?_⟩
        rw [lenEq] at xValue
        simpa only [partialSum, n, List.take_length] using xValue
    · have init : (0#usize : Usize).val = 0 := rfl
      change (0#usize : Usize).val ≤ n ∧ rowBound seed (prefixBound (0#usize : Usize).val) ∧ _
      rw [init]
      refine ⟨Nat.zero_le _, ?_, ?_⟩
      · exact seedCap
      · change rowBox seed (viscous + partialSum frame l L P v 0)
        simpa only [partialSum, List.take_zero, List.map_nil, List.sum_nil, add_zero] using seedExact

  exact spec_imp_exists running

end NavierStokes3PressureFoldCapture

/-- info: 'NavierStokes3PressureFoldCapture.pressure_fold_encloses' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3PressureFoldCapture.pressure_fold_encloses

/-- info: 'NavierStokes3PressureFoldCapture.sinc_at_returns' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3PressureFoldCapture.sinc_at_returns
