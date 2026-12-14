import Navier.Stokes3FrameInitCapture.FrameValuesArithmetic
import Navier.Stokes3FrameInitCapture.FixedEnclosure
import Navier.Stokes3FrameInitCapture.PhaseTrig

/-! Complete source value rows and their conjugates at the same physical phase. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation
open Navier.Stokes3ViscosityProducerCapture (bind_successful)

namespace Navier.Stokes3FrameInitCapture.FrameValues

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Words := PhaseNormalization.Words
abbrev NarrowWords := FrameValuesArithmetic.NarrowWords
abbrev Row := Array I64 4#usize
abbrev Values := ModeTrace.Values
abbrev Amplitudes := ModeTrace.Amplitudes
abbrev Iterator := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter cartesian.stokes3.certificate.dyadic.Enclosure)

open FrameValuesArithmetic (narrowEndpoint valueCap productCap scale)
open Frequency (coordinate)

def entry (r : Row) (i : Fin 4) : I64 := r.val[i.val]'(by rw [r.length_eq]; exact i.isLt)
def realPart (r : Row) : NarrowWords := Array.make 2#usize [entry r 0, entry r 1]
def imaginaryPart (r : Row) : NarrowWords := Array.make 2#usize [entry r 2, entry r 3]

def Component (r conjugate : Row) (beta theta : ℝ) : Prop :=
  FrameValuesArithmetic.NarrowContains (realPart r) (beta * Real.sin theta) ∧
  FrameValuesArithmetic.NarrowContains (imaginaryPart r) (-beta * Real.cos theta) ∧
  FrameValuesArithmetic.NarrowContains (realPart conjugate) (beta * Real.sin theta) ∧
  FrameValuesArithmetic.NarrowContains (imaginaryPart conjugate) (beta * Real.cos theta) ∧
  entry r 0 = entry conjugate 0 ∧ entry r 1 = entry conjugate 1 ∧
  (entry r 2).val = -(entry conjugate 3).val ∧ (entry r 3).val = -(entry conjugate 2).val

def Observed (v conjugate : Values) (beta : Fin 3 → ℝ) (theta : ℝ) : Prop :=
  ∀ i : Fin 3, Component (coordinate v i) (coordinate conjugate i) (beta i) theta

def Members (b : Amplitudes) (beta : Fin 3 → ℝ) : Prop :=
  ∀ i : Fin 3, FixedEnclosure.rawContains (coordinate b i) (beta i)

namespace Internal

theorem amplitude_absolute (words : Words) (beta : ℝ)
    (member : PhaseNormalization.Contains words beta)
    (lower : -valueCap ≤ (PhaseNormalization.endpoint words 0).val)
    (upper : (PhaseNormalization.endpoint words 1).val ≤ valueCap) :
    FrameValuesArithmetic.Absolute words valueCap := by
  have ordered : (PhaseNormalization.endpoint words 0).val ≤ (PhaseNormalization.endpoint words 1).val := by
    have positive : (0 : ℝ) < scale := by norm_num [scale, PhaseNormalization.scale]
    have realOrder := (div_le_div_iff_of_pos_right positive).mp (member.1.trans member.2)
    exact_mod_cast realOrder
  intro i
  fin_cases i
  · change |(PhaseNormalization.endpoint words 0).val| ≤ valueCap
    rw [abs_le]; omega
  · change |(PhaseNormalization.endpoint words 1).val| ≤ valueCap
    rw [abs_le]; omega

theorem assembled (re co : NarrowWords) (negativeHigh negativeLow : I64) (beta theta : ℝ)
    (reContains : FrameValuesArithmetic.NarrowContains re (beta * Real.sin theta))
    (coContains : FrameValuesArithmetic.NarrowContains co (beta * Real.cos theta))
    (highValue : negativeHigh.val = -(narrowEndpoint co 1).val)
    (lowValue : negativeLow.val = -(narrowEndpoint co 0).val) :
    Component (Array.make 4#usize [narrowEndpoint re 0, narrowEndpoint re 1, negativeHigh, negativeLow])
      (Array.make 4#usize [narrowEndpoint re 0, narrowEndpoint re 1, narrowEndpoint co 0, narrowEndpoint co 1]) beta theta := by
  have negative : FrameValuesArithmetic.NarrowContains (Array.make 2#usize [negativeHigh, negativeLow]) (-beta * Real.cos theta) := by
    constructor
    · change (negativeHigh.val : ℝ) / scale ≤ -beta * Real.cos theta
      rw [highValue]
      push_cast
      simpa only [neg_div, neg_mul] using neg_le_neg coContains.2
    · change -beta * Real.cos theta ≤ (negativeLow.val : ℝ) / scale
      rw [lowValue]
      push_cast
      simpa only [neg_div, neg_mul] using neg_le_neg coContains.1
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · simpa [FrameValuesArithmetic.NarrowContains, realPart, entry, Array.make, narrowEndpoint] using reContains
  · simpa [FrameValuesArithmetic.NarrowContains, imaginaryPart, entry, Array.make, narrowEndpoint] using negative
  · simpa [FrameValuesArithmetic.NarrowContains, realPart, entry, Array.make, narrowEndpoint] using reContains
  · simpa [FrameValuesArithmetic.NarrowContains, imaginaryPart, entry, Array.make, narrowEndpoint] using coContains
  · simpa [entry, Array.make] using highValue
  · simpa [entry, Array.make] using lowValue

def iterator (b : Amplitudes) (k : Nat) (bound : k ≤ 3) : Iterator :=
  ⟨⟨Array.to_slice b, k⟩, Usize.ofNatCore k (by scalar_tac)⟩

theorem next_before (b : Amplitudes) (k : Nat) (bound : k ≤ 3) (inside : k < 3) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter cartesian.stokes3.certificate.dyadic.Enclosure)
      (iterator b k bound) =
    ok (some ((iterator b k bound).count, coordinate b ⟨k, inside⟩), iterator b (k+1) (by omega)) := by
  have countValue : (iterator b k bound).count.val = k := by simp [iterator]
  obtain ⟨next, nextCall, nextValue⟩ := spec_imp_exists
    (Usize.add_spec (x := (iterator b k bound).count) (y := 1#usize) (by scalar_tac))
  have nextSame : next = (iterator b (k+1) (by omega)).count := UScalar.eq_of_val_eq (by simpa [iterator] using nextValue)
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  dsimp only [core.iter.traits.iterator.IteratorSliceIter]
  unfold core.slice.iter.IteratorSliceIter.next
  have sliceBound : k < (Array.to_slice b).len.val := by simpa [Array.to_slice, b.length_eq] using inside
  simp only [iterator, sliceBound, dif_pos, bind_tc_ok]
  rw [nextSame] at nextCall
  dsimp only [iterator] at nextCall
  rw [nextCall, bind_tc_ok]
  rfl

theorem next_exhausted (b : Amplitudes) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter cartesian.stokes3.certificate.dyadic.Enclosure)
      (iterator b 3 (by omega)) = ok (none, iterator b 3 (by omega)) := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  simp [core.slice.iter.IteratorSliceIter.next,
    iterator, Array.to_slice, b.length_eq]

theorem update_call (v : Values) (k : Usize) (r : Row) (inside : k.val < 3) :
    Array.update v k r = ok (Aeneas.Std.Array.set v k r) := by
  obtain ⟨out, called, same⟩ := spec_imp_exists (Array.update_spec v k r (by simpa using inside))
  simpa only [same] using called

theorem coordinate_set (v : Values) (k : Usize) (r : Row) (i : Fin 3) :
    coordinate (Aeneas.Std.Array.set v k r) i = if k.val = i.val then r else coordinate v i := by
  simp [coordinate, Aeneas.Std.Array.set, List.getElem_set, eq_comm]

theorem narrow_coordinate (a : NarrowWords) (i : Fin 2) : PhaseTurn.coordinateTwo a i = narrowEndpoint a i := rfl
theorem narrow_make_zero (a b : I64) : narrowEndpoint (Array.make 2#usize [a,b]) 0 = a := rfl
theorem narrow_make_one (a b : I64) : narrowEndpoint (Array.make 2#usize [a,b]) 1 = b := rfl

abbrev State := Iterator × Values × Values
abbrev Reply := core.result.Result (Values × Values) cartesian.stokes3.certificate.CertificateRefusal

theorem body_successful (b : Amplitudes) (beta : Fin 3 → ℝ) (members : Members b beta)
    (theta : ℝ) (cosine sine : Words)
    (cosineContains : PhaseNormalization.Contains cosine (Real.cos theta))
    (sineContains : PhaseNormalization.Contains sine (Real.sin theta))
    (cosineBound : PhaseNormalization.Bounded cosine) (sineBound : PhaseNormalization.Bounded sine)
    (k : Nat) (bound : k ≤ 3) (inside : k < 3) (v conjugate : Values)
    (flow : ControlFlow State Reply)
    (called : row.frame_values_loop.body cosine sine (iterator b k bound) v conjugate = ok flow) :
    (∃ error, flow = .done (.Err error)) ∨ ∃ r c,
      Component r c (beta ⟨k, inside⟩) theta ∧
      flow = .cont (iterator b (k+1) (by omega),
        Aeneas.Std.Array.set v (iterator b k bound).count r,
        Aeneas.Std.Array.set conjugate (iterator b k bound).count c) := by
  unfold row.frame_values_loop.body at called
  rw [next_before b k bound inside, bind_tc_ok] at called
  obtain ⟨reply, fixedCall, rest⟩ := bind_successful _ _ _ called
  cases reply with
  | Err error =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        bind_tc_ok] at rest
      exact Or.inl ⟨error, (Result.ok.inj rest).symm⟩
  | Ok fixed =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at rest
      have negativeValue : (-.72057594037927936#i128) = ok (-72057594037927936)#i128 := by
        obtain ⟨out, call, value⟩ := FrameValuesArithmetic.Internal.neg_returns 72057594037927936#i128 (by norm_num [productCap])
        have same : out = (-72057594037927936)#i128 := IScalar.eq_of_val_eq (by simpa using value)
        simpa only [same] using call
      rw [FrameValuesArithmetic.Internal.read_zero, bind_tc_ok,
        FrameValuesArithmetic.Internal.value_call, bind_tc_ok, negativeValue, bind_tc_ok] at rest
      by_cases below : PhaseNormalization.endpoint fixed 0 < (-72057594037927936)#i128
      · simp only [if_pos below] at rest
        exact Or.inl ⟨_, (Result.ok.inj rest).symm⟩
      · simp only [if_neg below] at rest
        rw [FrameValuesArithmetic.Internal.read_one, bind_tc_ok] at rest
        by_cases above : PhaseNormalization.endpoint fixed 1 > 72057594037927936#i128
        · simp only [if_pos above] at rest
          exact Or.inl ⟨_, (Result.ok.inj rest).symm⟩
        · simp only [if_neg above] at rest
          have fixedMember := FixedEnclosure.fixed_enclosure_encloses _ fixed (beta ⟨k, inside⟩) fixedCall (members ⟨k, inside⟩)
          have lower : -valueCap ≤ (PhaseNormalization.endpoint fixed 0).val := by
            simp only [IScalar.lt_equiv] at below
            norm_num [valueCap]
            exact le_of_not_gt below
          have upper : (PhaseNormalization.endpoint fixed 1).val ≤ valueCap := by
            simp only [IScalar.lt_equiv] at above
            norm_num [valueCap]
            exact le_of_not_gt above
          have fixedBound := amplitude_absolute fixed (beta ⟨k, inside⟩) fixedMember lower upper
          obtain ⟨sProduct, sRounded, re, sProductCall, sRoundedCall, reCall, reContains, _⟩ :=
            FrameValuesArithmetic.product_rounded_narrow fixed sine (beta ⟨k, inside⟩) (Real.sin theta)
              fixedBound sineBound fixedMember sineContains
          obtain ⟨cProduct, cRounded, co, cProductCall, cRoundedCall, coCall, coContains, coBound⟩ :=
            FrameValuesArithmetic.product_rounded_narrow fixed cosine (beta ⟨k, inside⟩) (Real.cos theta)
              fixedBound cosineBound fixedMember cosineContains
          obtain ⟨negativeHigh, highCall, highValue⟩ := FrameValuesArithmetic.Internal.narrow_neg_returns (narrowEndpoint co 1) (coBound 1)
          obtain ⟨negativeLow, lowCall, lowValue⟩ := FrameValuesArithmetic.Internal.narrow_neg_returns (narrowEndpoint co 0) (coBound 0)
          let r : Row := Array.make 4#usize [narrowEndpoint re 0, narrowEndpoint re 1, negativeHigh, negativeLow]
          let c : Row := Array.make 4#usize [narrowEndpoint re 0, narrowEndpoint re 1, narrowEndpoint co 0, narrowEndpoint co 1]
          have indexBound : (iterator b k bound).count.val < 3 := by simpa [iterator] using inside
          have rUpdate := update_call v (iterator b k bound).count r indexBound
          have cUpdate := update_call conjugate (iterator b k bound).count c indexBound
          rw [sProductCall, bind_tc_ok, sRoundedCall, bind_tc_ok, reCall, bind_tc_ok] at rest
          simp only [bind_tc_ok] at rest
          rw [cProductCall, bind_tc_ok, cRoundedCall, bind_tc_ok, coCall, bind_tc_ok] at rest
          simp only [bind_tc_ok,
            PhaseTurn.Internal.index_two_zero, PhaseTurn.Internal.index_two_one] at rest
          simp only [narrow_coordinate] at rest
          rw [highCall, bind_tc_ok, lowCall, bind_tc_ok] at rest
          simp only [narrow_make_zero, narrow_make_one] at rest
          change (do
            let v' ← Array.update v (iterator b k bound).count r
            let c' ← Array.update conjugate (iterator b k bound).count c
            ok (ControlFlow.cont (iterator b (k+1) (by omega), v', c'))) = ok flow at rest
          rw [rUpdate, bind_tc_ok, cUpdate, bind_tc_ok] at rest
          exact Or.inr ⟨r, c, assembled re co negativeHigh negativeLow (beta ⟨k, inside⟩) theta reContains coContains highValue lowValue,
            (Result.ok.inj rest).symm⟩

theorem loop_successful (b : Amplitudes) (beta : Fin 3 → ℝ) (members : Members b beta)
    (theta : ℝ) (cosine sine : Words)
    (cosineContains : PhaseNormalization.Contains cosine (Real.cos theta))
    (sineContains : PhaseNormalization.Contains sine (Real.sin theta))
    (cosineBound : PhaseNormalization.Bounded cosine) (sineBound : PhaseNormalization.Bounded sine)
    (k : Nat) (bound : k ≤ 3) (v conjugate outV outC : Values)
    (processed : ∀ i : Fin 3, i.val < k → Component (coordinate v i) (coordinate conjugate i) (beta i) theta)
    (called : row.frame_values_loop (iterator b k bound) cosine sine v conjugate = ok (.Ok (outV, outC))) :
    Observed outV outC beta theta := by
  unfold row.frame_values_loop at called
  rw [loop] at called
  dsimp only at called
  cases bodyCall : row.frame_values_loop.body cosine sine (iterator b k bound) v conjugate with
  | fail error => simp only [bodyCall] at called; cases called
  | div => simp only [bodyCall] at called; cases called
  | ok flow =>
    rw [bodyCall] at called
    by_cases inside : k < 3
    · rcases body_successful b beta members theta cosine sine cosineContains sineContains cosineBound sineBound
        k bound inside v conjugate flow bodyCall with refusal | advanced
      · obtain ⟨error, same⟩ := refusal
        rw [same] at called
        cases called
      · obtain ⟨r, c, component, same⟩ := advanced
        rw [same] at called
        change row.frame_values_loop (iterator b (k+1) (by omega)) cosine sine
          (Aeneas.Std.Array.set v (iterator b k bound).count r)
          (Aeneas.Std.Array.set conjugate (iterator b k bound).count c) = ok (.Ok (outV, outC)) at called
        apply loop_successful b beta members theta cosine sine cosineContains sineContains cosineBound sineBound
          (k+1) (by omega) _ _ outV outC _ called
        intro i before
        by_cases equal : i.val = k
        · have sameIndex : i = ⟨k, inside⟩ := Fin.ext equal
          subst i
          simpa [coordinate_set, iterator] using component
        · have old : i.val < k := by omega
          simpa [coordinate_set, iterator, Ne.symm equal] using processed i old
    · have atEnd : k = 3 := by omega
      subst k
      have exhausted : row.frame_values_loop.body cosine sine (iterator b 3 bound) v conjugate =
          ok (.done (.Ok (v, conjugate))) := by
        simp only [row.frame_values_loop.body, next_exhausted, bind_tc_ok]
        rfl
      have sameFlow : flow = .done (.Ok (v, conjugate)) := Result.ok.inj (bodyCall.symm.trans exhausted)
      rw [sameFlow] at called
      have same : (v, conjugate) = (outV, outC) := core.result.Result.Ok.inj (Result.ok.inj called)
      cases same
      exact fun i => processed i i.isLt
termination_by 3 - k

theorem values_start (b : Amplitudes) (cosine sine : Words) :
    row.frame_values b cosine sine = row.frame_values_loop (iterator b 0 (by omega)) cosine sine
      (Array.repeat 3#usize (Array.repeat 4#usize 0#i64))
      (Array.repeat 3#usize (Array.repeat 4#usize 0#i64)) := by
  unfold row.frame_values
  simp only [lift, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_ok]
  rfl

theorem body_of_fixed_call (b : Amplitudes) (beta theta : ℝ) (cosine sine : Words)
    (cosineContains : PhaseNormalization.Contains cosine (Real.cos theta))
    (sineContains : PhaseNormalization.Contains sine (Real.sin theta))
    (cosineBound : PhaseNormalization.Bounded cosine) (sineBound : PhaseNormalization.Bounded sine)
    (k : Nat) (bound : k ≤ 3) (inside : k < 3) (v conjugate : Values) (fixed : Words)
    (fixedCall : row.fixed_enclosure (coordinate b ⟨k, inside⟩) = ok (.Ok fixed))
    (fixedMember : PhaseNormalization.Contains fixed beta)
    (lower : -valueCap ≤ (PhaseNormalization.endpoint fixed 0).val)
    (upper : (PhaseNormalization.endpoint fixed 1).val ≤ valueCap) :
    ∃ r c, Component r c beta theta ∧
      row.frame_values_loop.body cosine sine (iterator b k bound) v conjugate =
        ok (.cont (iterator b (k+1) (by omega),
          Aeneas.Std.Array.set v (iterator b k bound).count r,
          Aeneas.Std.Array.set conjugate (iterator b k bound).count c)) := by
  have fixedBound := amplitude_absolute fixed beta fixedMember lower upper
  obtain ⟨sProduct, sRounded, re, sProductCall, sRoundedCall, reCall, reContains, _⟩ :=
    FrameValuesArithmetic.product_rounded_narrow fixed sine beta (Real.sin theta)
      fixedBound sineBound fixedMember sineContains
  obtain ⟨cProduct, cRounded, co, cProductCall, cRoundedCall, coCall, coContains, coBound⟩ :=
    FrameValuesArithmetic.product_rounded_narrow fixed cosine beta (Real.cos theta)
      fixedBound cosineBound fixedMember cosineContains
  obtain ⟨negativeHigh, highCall, highValue⟩ := FrameValuesArithmetic.Internal.narrow_neg_returns (narrowEndpoint co 1) (coBound 1)
  obtain ⟨negativeLow, lowCall, lowValue⟩ := FrameValuesArithmetic.Internal.narrow_neg_returns (narrowEndpoint co 0) (coBound 0)
  let r : Row := Array.make 4#usize [narrowEndpoint re 0, narrowEndpoint re 1, negativeHigh, negativeLow]
  let c : Row := Array.make 4#usize [narrowEndpoint re 0, narrowEndpoint re 1, narrowEndpoint co 0, narrowEndpoint co 1]
  have indexBound : (iterator b k bound).count.val < 3 := by simpa [iterator] using inside
  have rUpdate := update_call v (iterator b k bound).count r indexBound
  have cUpdate := update_call conjugate (iterator b k bound).count c indexBound
  have negativeValue : (-.72057594037927936#i128) = ok (-72057594037927936)#i128 := by
    obtain ⟨out, call, value⟩ := FrameValuesArithmetic.Internal.neg_returns 72057594037927936#i128 (by norm_num [productCap])
    have same : out = (-72057594037927936)#i128 := IScalar.eq_of_val_eq (by simpa using value)
    simpa only [same] using call
  have below : ¬ PhaseNormalization.endpoint fixed 0 < (-72057594037927936)#i128 := by
    simp only [IScalar.lt_equiv]
    norm_num [valueCap] at lower
    exact not_lt.mpr lower
  have above : ¬ PhaseNormalization.endpoint fixed 1 > 72057594037927936#i128 := by
    simp only [IScalar.lt_equiv]
    norm_num [valueCap] at upper
    exact not_lt.mpr upper
  refine ⟨r, c, assembled re co negativeHigh negativeLow beta theta reContains coContains highValue lowValue, ?_⟩
  unfold row.frame_values_loop.body
  rw [next_before b k bound inside, bind_tc_ok]
  change (do let reply ← row.fixed_enclosure (coordinate b ⟨k, inside⟩); _) = _
  rw [fixedCall, bind_tc_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  rw [FrameValuesArithmetic.Internal.read_zero, bind_tc_ok, FrameValuesArithmetic.Internal.value_call, bind_tc_ok, negativeValue, bind_tc_ok]
  rw [if_neg below, FrameValuesArithmetic.Internal.read_one, bind_tc_ok, if_neg above,
    sProductCall, bind_tc_ok, sRoundedCall, bind_tc_ok, reCall, bind_tc_ok]
  simp only [bind_tc_ok]
  rw [cProductCall, bind_tc_ok, cRoundedCall, bind_tc_ok, coCall, bind_tc_ok]
  simp only [bind_tc_ok, PhaseTurn.Internal.index_two_zero, PhaseTurn.Internal.index_two_one, narrow_coordinate]
  rw [highCall, bind_tc_ok, lowCall, bind_tc_ok]
  simp only [narrow_make_zero, narrow_make_one]
  change (do
    let v' ← Array.update v (iterator b k bound).count r
    let c' ← Array.update conjugate (iterator b k bound).count c
    ok (ControlFlow.cont (iterator b (k+1) (by omega), v', c'))) = _
  rw [rUpdate, bind_tc_ok, cUpdate, bind_tc_ok]

theorem loop_of_fixed_calls (b : Amplitudes) (beta : Fin 3 → ℝ) (members : Members b beta)
    (theta : ℝ) (cosine sine : Words)
    (cosineContains : PhaseNormalization.Contains cosine (Real.cos theta))
    (sineContains : PhaseNormalization.Contains sine (Real.sin theta))
    (cosineBound : PhaseNormalization.Bounded cosine) (sineBound : PhaseNormalization.Bounded sine)
    (fixed : Fin 3 → Words)
    (fixedCalls : ∀ i, row.fixed_enclosure (coordinate b i) = ok (.Ok (fixed i)))
    (caps : ∀ i, -valueCap ≤ (PhaseNormalization.endpoint (fixed i) 0).val ∧
      (PhaseNormalization.endpoint (fixed i) 1).val ≤ valueCap)
    (k : Nat) (bound : k ≤ 3) (v conjugate : Values) :
    ∃ outV outC, row.frame_values_loop (iterator b k bound) cosine sine v conjugate = ok (.Ok (outV, outC)) := by
  by_cases inside : k < 3
  · let i : Fin 3 := ⟨k, inside⟩
    have member := FixedEnclosure.fixed_enclosure_encloses (coordinate b i) (fixed i) (beta i) (fixedCalls i) (members i)
    obtain ⟨r, c, _, bodyCall⟩ := body_of_fixed_call b (beta i) theta cosine sine cosineContains sineContains
      cosineBound sineBound k bound inside v conjugate (fixed i) (fixedCalls i) member (caps i).1 (caps i).2
    obtain ⟨outV, outC, rest⟩ := loop_of_fixed_calls b beta members theta cosine sine cosineContains sineContains
      cosineBound sineBound fixed fixedCalls caps (k+1) (by omega)
        (Aeneas.Std.Array.set v (iterator b k bound).count r)
        (Aeneas.Std.Array.set conjugate (iterator b k bound).count c)
    refine ⟨outV, outC, ?_⟩
    unfold row.frame_values_loop
    rw [loop]
    dsimp only
    rw [bodyCall]
    exact rest
  · have atEnd : k = 3 := by omega
    subst k
    refine ⟨v, conjugate, ?_⟩
    unfold row.frame_values_loop
    rw [loop]
    simp only [row.frame_values_loop.body, next_exhausted, bind_tc_ok]
    rfl
termination_by 3 - k

end Internal

theorem frame_values_successful (b : Amplitudes) (beta : Fin 3 → ℝ) (theta : ℝ) (phases : PhaseTrig.Output)
    (v conjugate : Values) (members : Members b beta) (bounds : PhaseTrig.Bounds phases theta)
    (called : row.frame_values b (PhaseTurn.coordinateTwo phases 0) (PhaseTurn.coordinateTwo phases 1) = ok (.Ok (v, conjugate))) :
    Observed v conjugate beta theta := by
  rw [Internal.values_start] at called
  apply Internal.loop_successful b beta members theta _ _ bounds.1 bounds.2.1 (bounds.2.2 0) (bounds.2.2 1)
    0 (by omega) _ _ v conjugate _ called
  intro i impossible
  omega

theorem returns_of_fixed_calls (b : Amplitudes) (beta : Fin 3 → ℝ) (theta : ℝ) (phases : PhaseTrig.Output)
    (members : Members b beta) (bounds : PhaseTrig.Bounds phases theta) (fixed : Fin 3 → Words)
    (fixedCalls : ∀ i, row.fixed_enclosure (coordinate b i) = ok (.Ok (fixed i)))
    (caps : ∀ i, -valueCap ≤ (PhaseNormalization.endpoint (fixed i) 0).val ∧
      (PhaseNormalization.endpoint (fixed i) 1).val ≤ valueCap) :
    ∃ v conjugate, row.frame_values b (PhaseTurn.coordinateTwo phases 0) (PhaseTurn.coordinateTwo phases 1) = ok (.Ok (v, conjugate)) ∧
      Observed v conjugate beta theta := by
  obtain ⟨v, c, called⟩ := Internal.loop_of_fixed_calls b beta members theta _ _ bounds.1 bounds.2.1 (bounds.2.2 0) (bounds.2.2 1)
    fixed fixedCalls caps 0 (by omega) (Array.repeat 3#usize (Array.repeat 4#usize 0#i64))
      (Array.repeat 3#usize (Array.repeat 4#usize 0#i64))
  have valuesCall : row.frame_values b (PhaseTurn.coordinateTwo phases 0) (PhaseTurn.coordinateTwo phases 1) = ok (.Ok (v,c)) := by
    rw [Internal.values_start]
    exact called
  exact ⟨v, c, valuesCall, frame_values_successful b beta theta phases v c members bounds valuesCall⟩

theorem physical_frame_mode_successful (lengths : Frequency.Lengths) (scales : PhaseFrequency.Frequencies)
    (period : I64) (m : PhaseFrequency.Modes) (b : Amplitudes) (matrix : PhaseFrequency.Matrix)
    (phase : PhaseTurn.Phase) (l : PhaseFrequency.Frequencies) (v conjugate : Values) (beta : Fin 3 → ℝ)
    (positive : Frequency.PositiveStored lengths) (common : Frequency.CommonScale lengths scales period)
    (phasesPositive : PhaseTurn.PositivePhases phase.input_phases) (patchPositive : PhaseTurn.PositivePatch phase.patch)
    (members : Members b beta)
    (called : row.frame_mode m b matrix phase = ok (.Ok (l, v, conjugate))) :
    PhaseFrequency.Product matrix m l ∧ ∃ word phases,
      row.frame_turn m l phase = ok word ∧ row.phase_of word = ok phases ∧
      row.frame_values b (PhaseTurn.coordinateTwo phases 0) (PhaseTurn.coordinateTwo phases 1) = ok (.Ok (v, conjugate)) ∧
      PhaseTrig.Bounds phases (PhaseGeometry.physicalAngle lengths scales period m l phase) ∧
      Observed v conjugate beta (PhaseGeometry.physicalAngle lengths scales period m l phase) := by
  obtain ⟨frequencyCall, word, phases, turnCall, phaseCall, valuesCall⟩ := ModeTrace.successful m b matrix phase l v conjugate called
  have bounds := PhaseTrig.phase_of_successful word phases _
    (PhaseTrig.physical_close lengths scales period m l phase word positive common phasesPositive patchPositive turnCall) phaseCall
  exact ⟨PhaseFrequency.successful matrix m l frequencyCall, word, phases, turnCall, phaseCall, valuesCall, bounds,
    frame_values_successful b beta _ phases v conjugate members bounds valuesCall⟩

end Navier.Stokes3FrameInitCapture.FrameValues

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValues.Internal.amplitude_absolute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValues.Internal.amplitude_absolute

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValues.Internal.assembled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValues.Internal.assembled

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValues.Internal.next_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValues.Internal.next_before

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValues.Internal.next_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValues.Internal.next_exhausted

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValues.Internal.update_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValues.Internal.update_call

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValues.Internal.coordinate_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValues.Internal.coordinate_set

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValues.Internal.narrow_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValues.Internal.narrow_coordinate

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValues.Internal.narrow_make_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValues.Internal.narrow_make_zero

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValues.Internal.narrow_make_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValues.Internal.narrow_make_one

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValues.Internal.body_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValues.Internal.body_successful

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValues.Internal.loop_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValues.Internal.loop_successful

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValues.Internal.values_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValues.Internal.values_start

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValues.Internal.body_of_fixed_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValues.Internal.body_of_fixed_call

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValues.Internal.loop_of_fixed_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValues.Internal.loop_of_fixed_calls

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValues.frame_values_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValues.frame_values_successful

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValues.returns_of_fixed_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValues.returns_of_fixed_calls

/-- info: 'Navier.Stokes3FrameInitCapture.FrameValues.physical_frame_mode_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrameValues.physical_frame_mode_successful
