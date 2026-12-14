import Navier.Stokes3FrameInitCapture.Euclid
import Navier.Stokes3ViscosityProducerCapture.Successful

/-! Actual common-period and integer frequency scales from positive stored lengths. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation
open Navier.Stokes3ViscosityProducerCapture (bind_successful)

namespace Navier.Stokes3FrameInitCapture.Frequency

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Length := cartesian.stokes3.stress.patch.initial_pressure.rational.ExactRational3
abbrev Lengths := Array Length 3#usize
abbrev Iterator := core.array.iter.IntoIter Length 3#usize

private theorem three_value : (3#usize).val = 3 := rfl

def coordinate {T : Type} (array : Array T 3#usize) (i : Fin 3) : T :=
  array.val[i.val]'(by rw [array.length_eq, three_value]; exact i.isLt)

def PositiveStored (lengths : Lengths) : Prop :=
  ∀ i : Fin 3, 0 < (coordinate lengths i).n.val ∧ 0 < (coordinate lengths i).d.val

def CommonScale (lengths : Lengths) (scales : Array I64 3#usize) (period : I64) : Prop :=
  0 < period.val ∧ ∀ i : Fin 3, 0 < (coordinate scales i).val ∧
    (coordinate scales i).val * (coordinate lengths i).n.val = period.val * (coordinate lengths i).d.val

private theorem iterator_next (lengths : Lengths) (k : Nat) (bound : k ≤ (3#usize).val)
    (inside : k < 3) :
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
      (⟨lengths, k, bound⟩ : Iterator) =
        ok (some (coordinate lengths ⟨k, inside⟩), (⟨lengths, k + 1, by rw [three_value]; omega⟩ : Iterator)) := by
  unfold core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
  rw [dif_pos (show k < (3#usize).val by rw [three_value]; exact inside)]
  rfl

namespace Internal

theorem period_body_next (array : Lengths) (k : Nat)
    (bound : k ≤ (3#usize).val) (inside : k < 3) (current : I128) :
    row.common_period_loop.body (⟨array, k, bound⟩ : Iterator) current = (do
      let choice ← row.least_common_multiple current (coordinate array ⟨k, inside⟩).n
      match choice with
      | none => ok (.done (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity))
      | some next => ok (.cont ((⟨array, k + 1, by rw [three_value]; omega⟩ : Iterator), next))) := by
  unfold row.common_period_loop.body
  rw [iterator_next array k bound inside, bind_tc_ok]
  change (do
    let choice ← row.least_common_multiple current (coordinate array ⟨k, inside⟩).n
    let result ← core.option.Option.ok_or choice
      cartesian.stokes3.certificate.CertificateRefusal.Capacity
    let flow ← core.result.Result.Insts.CoreOpsTry.branch result
    match flow with
    | .Continue value => ok (ControlFlow.cont ((⟨array, k + 1, by rw [three_value]; omega⟩ : Iterator), value))
    | .Break residual => do
      let result ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        I128 (core.convert.FromSame cartesian.stokes3.certificate.CertificateRefusal) residual
      ok (ControlFlow.done result)) = _
  cases reply : row.least_common_multiple current (coordinate array ⟨k, inside⟩).n with
  | fail error => rfl
  | div => rfl
  | ok choice => cases choice <;> rfl

theorem period_body_exhausted (array : Lengths) (k : Nat)
    (bound : k ≤ (3#usize).val) (outside : ¬ k < 3) (current : I128) :
    row.common_period_loop.body (⟨array, k, bound⟩ : Iterator) current = ok (.done (.Ok current)) := by
  unfold row.common_period_loop.body
  have nextCall : core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
      (⟨array, k, bound⟩ : Iterator) = ok (none, (⟨array, k, bound⟩ : Iterator)) := by
    unfold core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
    rw [dif_neg (show ¬ k < (3#usize).val by rw [three_value]; exact outside)]
  rw [nextCall, bind_tc_ok]
  rfl

end Internal

private theorem common_period_loop_spec (lengths : Lengths) (positive : PositiveStored lengths)
    (iter : Iterator) (period : I128) (same : iter.array = lengths)
    (periodPositive : 0 < period.val)
    (processed : ∀ i : Fin 3, i.val < iter.position → (coordinate lengths i).n.val ∣ period.val) :
    row.common_period_loop iter period ⦃ result => ∀ out, result = .Ok out →
      0 < out.val ∧ ∀ i : Fin 3, (coordinate lengths i).n.val ∣ out.val ⦄ := by
  unfold row.common_period_loop
  apply loop.spec_decr_nat
    (measure := fun state : Iterator × I128 => 3 - state.1.position)
    (inv := fun state => state.1.array = lengths ∧ 0 < state.2.val ∧
      ∀ i : Fin 3, i.val < state.1.position → (coordinate lengths i).n.val ∣ state.2.val)
    (post := fun result => ∀ out, result = .Ok out →
      0 < out.val ∧ ∀ i : Fin 3, (coordinate lengths i).n.val ∣ out.val)
    (body := fun state => row.common_period_loop.body state.1 state.2)
    (x := (iter, period))
  · rintro ⟨⟨array, k, bound⟩, current⟩ ⟨arraySame, currentPositive, oldDivides⟩
    dsimp only at arraySame currentPositive oldDivides ⊢
    have boundThree : k ≤ 3 := by simpa only [three_value] using bound
    by_cases inside : k < 3
    · let i : Fin 3 := ⟨k, inside⟩
      have inputPositive : 0 < (coordinate array i).n.val := by
        rw [arraySame]
        exact (positive i).1
      obtain ⟨choice, call, meaning⟩ := spec_imp_exists
        (Euclid.least_common_multiple_spec current (coordinate array i).n
          currentPositive inputPositive)
      rw [Internal.period_body_next array k bound inside current]
      cases choice with
      | none =>
          rw [call, bind_tc_ok]
          change ∀ out, (core.result.Result.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity :
            core.result.Result I128 cartesian.stokes3.certificate.CertificateRefusal) = .Ok out → _
          intro out impossible
          cases impossible
      | some next =>
          have nextMeaning := meaning next rfl
          rw [call, bind_tc_ok]
          change (array = lengths ∧ 0 < next.val ∧
            ∀ j : Fin 3, j.val < k + 1 → (coordinate lengths j).n.val ∣ next.val) ∧
            3 - (k + 1) < 3 - k
          refine ⟨⟨arraySame, nextMeaning.1, ?_⟩, ?_⟩
          ·
            intro j before
            by_cases old : j.val < k
            · exact dvd_trans (oldDivides j old) nextMeaning.2.1
            · have equal : j = i := Fin.ext (by dsimp only [i]; omega)
              subst j
              simpa only [arraySame] using nextMeaning.2.2
          · omega
    · have exhausted : k = 3 := by omega
      rw [Internal.period_body_exhausted array k bound inside current, spec_ok]
      intro out equal
      have periodSame : current = out := core.result.Result.Ok.inj equal
      subst out
      exact ⟨currentPositive, fun i => oldDivides i (by omega)⟩
  · exact ⟨same, periodPositive, processed⟩

theorem common_period_spec (lengths : Lengths) (positive : PositiveStored lengths) :
    row.common_period lengths ⦃ result => ∀ out, result = .Ok out →
      0 < out.val ∧ ∀ i : Fin 3, (coordinate lengths i).n.val ∣ out.val ⦄ := by
  unfold row.common_period
  simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter, bind_tc_ok]
  apply common_period_loop_spec lengths positive _ _ rfl (by decide)
  intro i impossible
  change i.val < 0 at impossible
  omega

theorem common_period_successful (lengths : Lengths) (period : I128)
    (positive : PositiveStored lengths) (called : row.common_period lengths = ok (.Ok period)) :
    0 < period.val ∧ ∀ i : Fin 3, (coordinate lengths i).n.val ∣ period.val := by
  have meaning := common_period_spec lengths positive
  rw [called, spec_ok] at meaning
  exact meaning period rfl

private theorem factor_normalize (length : Length) (period : I128) :
    row.frequency_factor length period = (do
      let quotient ← period / length.n
      match I128.checked_mul quotient length.d with
      | none => ok (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity)
      | some product =>
        match IScalar.tryMkOpt .I64 product.val with
        | none => ok (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity)
        | some out => ok (.Ok out)) := by
  unfold row.frequency_factor
  simp only [cartesian.stokes3.stress.patch.initial_pressure.rational.ExactRational3.numerator,
    cartesian.stokes3.stress.patch.initial_pressure.rational.ExactRational3.denominator, bind_tc_ok]
  cases divided : period / length.n with
  | fail error => rfl
  | div => rfl
  | ok quotient =>
      simp only [bind_tc_ok]
      cases product : I128.checked_mul quotient length.d with
      | none => rfl
      | some value =>
          simp only [lift, bind_tc_ok, core.option.Option.ok_or,
            core.result.Result.Insts.CoreOpsTry.branch]
          unfold I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from
          cases cast : IScalar.tryMkOpt .I64 value.val <;> rfl

theorem frequency_factor_successful (length : Length) (period : I128) (out : I64)
    (numeratorPositive : 0 < length.n.val) (denominatorPositive : 0 < length.d.val)
    (periodPositive : 0 < period.val) (divides : length.n.val ∣ period.val)
    (called : row.frequency_factor length period = ok (.Ok out)) :
    0 < out.val ∧ out.val * length.n.val = period.val * length.d.val := by
  obtain ⟨quotient, divideCall, quotientValue⟩ := spec_imp_exists
    (I128.div_spec (x := period) (y := length.n) numeratorPositive.ne' (by omega))
  have quotientProduct : quotient.val * length.n.val = period.val := by
    rw [quotientValue]
    exact Int.tdiv_mul_cancel divides
  have quotientPositive : 0 < quotient.val := by
    by_contra notPositive
    have product : quotient.val * length.n.val ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) numeratorPositive.le
    omega
  rw [factor_normalize, divideCall, bind_tc_ok] at called
  cases product : I128.checked_mul quotient length.d with
  | none => rw [product] at called; cases called
  | some wide =>
      rw [product] at called
      dsimp only at called
      have meaning := Aeneas.Std.core.num.checked_mul_IScalar_bv_spec quotient length.d
      change Aeneas.Std.core.num.checked_mul_IScalar quotient length.d = some wide at product
      rw [product] at meaning
      have wideValue : wide.val = quotient.val * length.d.val := meaning.2.2.1
      cases cast : IScalar.tryMkOpt .I64 wide.val with
      | none => rw [cast] at called; cases called
      | some word =>
          rw [cast] at called
          have same : word = out := core.result.Result.Ok.inj (Result.ok.inj called)
          have castMeaning := IScalar.tryMkOpt_eq .I64 wide.val
          rw [cast] at castMeaning
          have value : out.val = quotient.val * length.d.val := by
            rw [← same, castMeaning.1, wideValue]
          refine ⟨by rw [value]; exact mul_pos quotientPositive denominatorPositive, ?_⟩
          calc
            out.val * length.n.val = (quotient.val * length.d.val) * length.n.val := by rw [value]
            _ = (quotient.val * length.n.val) * length.d.val := by ring
            _ = period.val * length.d.val := by rw [quotientProduct]

private theorem read_coordinate {T : Type} (array : Array T 3#usize) (i : Usize) (j : Fin 3)
    (same : i.val = j.val) : Array.index_usize array i = ok (coordinate array j) := by
  have inside : i.val < array.length := by
    change i.val < array.val.length
    rw [array.length_eq, three_value, same]
    exact j.isLt
  obtain ⟨out, called, value⟩ := spec_imp_exists (Array.index_usize_spec array i inside)
  refine called.trans (congrArg ok ?_)
  unfold coordinate
  rw [value]
  congr

private theorem factors_normalize (lengths : Lengths) (period : I128) :
    row.frequency_factors lengths period = (do
      let first ← row.frequency_factor (coordinate lengths 0) period
      match first with
      | .Err error => ok (.Err error)
      | .Ok c0 =>
        let second ← row.frequency_factor (coordinate lengths 1) period
        match second with
        | .Err error => ok (.Err error)
        | .Ok c1 =>
          let third ← row.frequency_factor (coordinate lengths 2) period
          match third with
          | .Err error => ok (.Err error)
          | .Ok c2 => ok (.Ok (Array.make 3#usize [c0, c1, c2]))) := by
  unfold row.frequency_factors
  simp only [read_coordinate lengths 0#usize 0 rfl, read_coordinate lengths 1#usize 1 rfl,
    read_coordinate lengths 2#usize 2 rfl, bind_tc_ok]
  cases first : row.frequency_factor (coordinate lengths 0) period with
  | fail error => rfl
  | div => rfl
  | ok firstReply =>
      cases firstReply with
      | Err error => rfl
      | Ok c0 =>
          cases second : row.frequency_factor (coordinate lengths 1) period with
          | fail error => rfl
          | div => rfl
          | ok secondReply =>
              cases secondReply with
              | Err error => rfl
              | Ok c1 =>
                  cases third : row.frequency_factor (coordinate lengths 2) period with
                  | fail error => rfl
                  | div => rfl
                  | ok thirdReply => cases thirdReply <;> rfl

theorem frequency_factors_successful (lengths : Lengths) (period : I128)
    (scales : Array I64 3#usize) (positive : PositiveStored lengths)
    (periodPositive : 0 < period.val) (divides : ∀ i : Fin 3, (coordinate lengths i).n.val ∣ period.val)
    (called : row.frequency_factors lengths period = ok (.Ok scales)) :
    ∀ i : Fin 3, 0 < (coordinate scales i).val ∧
      (coordinate scales i).val * (coordinate lengths i).n.val = period.val * (coordinate lengths i).d.val := by
  rw [factors_normalize] at called
  obtain ⟨first, firstCall, rest⟩ := bind_successful _ _ _ called
  cases first with
  | Err error => cases rest
  | Ok c0 =>
      obtain ⟨second, secondCall, rest⟩ := bind_successful _ _ _ rest
      cases second with
      | Err error => cases rest
      | Ok c1 =>
          obtain ⟨third, thirdCall, rest⟩ := bind_successful _ _ _ rest
          cases third with
          | Err error => cases rest
          | Ok c2 =>
              have same : Array.make 3#usize [c0, c1, c2] = scales :=
                core.result.Result.Ok.inj (Result.ok.inj rest)
              rw [← same]
              intro i
              fin_cases i
              · exact frequency_factor_successful (coordinate lengths 0) period c0
                  (positive 0).1 (positive 0).2 periodPositive (divides 0) firstCall
              · exact frequency_factor_successful (coordinate lengths 1) period c1
                  (positive 1).1 (positive 1).2 periodPositive (divides 1) secondCall
              · exact frequency_factor_successful (coordinate lengths 2) period c2
                  (positive 2).1 (positive 2).2 periodPositive (divides 2) thirdCall

private theorem scale_normalize (lengths : Lengths) :
    row.frequency_scale lengths = (do
      let common ← row.common_period lengths
      match common with
      | .Err error => ok (.Err error)
      | .Ok period =>
        let factors ← row.frequency_factors lengths period
        match factors with
        | .Err error => ok (.Err error)
        | .Ok scales =>
          match IScalar.tryMkOpt .I64 period.val with
          | none => ok (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity)
          | some word => ok (.Ok (scales, word))) := by
  unfold row.frequency_scale
  cases common : row.common_period lengths with
  | fail error => rfl
  | div => rfl
  | ok commonReply =>
      cases commonReply with
      | Err error => rfl
      | Ok period =>
          simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
          cases factors : row.frequency_factors lengths period with
          | fail error => rfl
          | div => rfl
          | ok factorsReply =>
              cases factorsReply with
              | Err error => rfl
              | Ok scales =>
                  simp only [bind_tc_ok]
                  unfold I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from
                  cases cast : IScalar.tryMkOpt .I64 period.val <;> rfl

theorem frequency_scale_successful (lengths : Lengths) (scales : Array I64 3#usize) (period : I64)
    (positive : PositiveStored lengths)
    (called : row.frequency_scale lengths = ok (.Ok (scales, period))) :
    CommonScale lengths scales period := by
  rw [scale_normalize] at called
  obtain ⟨common, commonCall, rest⟩ := bind_successful _ _ _ called
  cases common with
  | Err error => cases rest
  | Ok p =>
      have commonMeaning := common_period_successful lengths p positive commonCall
      obtain ⟨factors, factorsCall, rest⟩ := bind_successful _ _ _ rest
      cases factors with
      | Err error => cases rest
      | Ok out =>
          have factorMeaning := frequency_factors_successful lengths p out positive
            commonMeaning.1 commonMeaning.2 factorsCall
          cases cast : IScalar.tryMkOpt .I64 p.val with
          | none => rw [cast] at rest; cases rest
          | some word =>
              rw [cast] at rest
              have same : (out, word) = (scales, period) :=
                core.result.Result.Ok.inj (Result.ok.inj rest)
              have scalesSame : out = scales := congrArg Prod.fst same
              have periodSame : word = period := congrArg Prod.snd same
              have castMeaning := IScalar.tryMkOpt_eq .I64 p.val
              rw [cast] at castMeaning
              rw [← scalesSame, ← periodSame]
              constructor
              · rw [castMeaning.1]
                exact commonMeaning.1
              · intro i
                rw [castMeaning.1]
                exact factorMeaning i

end Navier.Stokes3FrameInitCapture.Frequency

/-- info: 'Navier.Stokes3FrameInitCapture.Frequency.Internal.period_body_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Frequency.Internal.period_body_next

/-- info: 'Navier.Stokes3FrameInitCapture.Frequency.Internal.period_body_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Frequency.Internal.period_body_exhausted

/-- info: 'Navier.Stokes3FrameInitCapture.Frequency.common_period_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Frequency.common_period_spec

/-- info: 'Navier.Stokes3FrameInitCapture.Frequency.common_period_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Frequency.common_period_successful

/-- info: 'Navier.Stokes3FrameInitCapture.Frequency.frequency_factor_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Frequency.frequency_factor_successful

/-- info: 'Navier.Stokes3FrameInitCapture.Frequency.frequency_factors_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Frequency.frequency_factors_successful

/-- info: 'Navier.Stokes3FrameInitCapture.Frequency.frequency_scale_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.Frequency.frequency_scale_successful
