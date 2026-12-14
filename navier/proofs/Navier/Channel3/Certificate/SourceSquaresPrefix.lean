import Navier.Channel3.Certificate.SourceSquaresBridge

/-! Owner-specific canonical prefixes, initialized by the actual admission
call. Visits are proof-side ghosts derived from actual capture/evaluate/push
calls; the native producer retains only its owner borrow and exact sum. -/

open Aeneas Aeneas.Std Result WP
open Navier.SourceProofs.Arithmetic
open Navier.Channel3.Certificate.SourceSquaresBridge

namespace Navier.Channel3.Certificate.SourceSquaresPrefix

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 20000

def faceCount (prepared : Prepared) : Nat := prepared.state.current.pair.velocity.operator.layout.faces.val

def ActiveStage (prepared : Prepared) (stage : Usize) : Prop :=
  stage.val < (SourceTemporal.descriptor (SourceHost.method prepared)).stages.val

structure Visit where
  face : Usize
  captured : CapturedRow
  row : Row

def ValidVisit (prepared : Prepared) (stage : Usize) (visit : Visit) : Prop :=
  SourceHost.call prepared stage visit.face = ok (some visit.captured) ∧
    NavierQuarticSource.reference.quartic.evaluate (converted visit.captured) = ok (.Ok visit.row)

def Canonical (visits : List Visit) : Prop := visits.map (fun visit => visit.face.val) = List.range visits.length

structure OwnerPrefix (prepared : Prepared) (stage : Usize) (sum : Sum) : Prop where
  active : ActiveStage prepared stage
  admitted_count : sum.limit.val = faceCount prepared
  visits : ∃ visits : List Visit,
    QuarticSquares.Reachable sum.limit (visits.map Visit.row) sum ∧ Canonical visits ∧
      ∀ visit ∈ visits, ValidVisit prepared stage visit

theorem count_bound (prepared : Prepared) (stage : Usize) (sum : Sum)
    (prior : OwnerPrefix prepared stage sum) : sum.count.val ≤ sum.limit.val := by
  obtain ⟨visits, history, _, _⟩ := prior.visits
  exact (QuarticSquares.reachable_valid sum.limit (visits.map Visit.row) sum history).1

theorem arithmetic_valid (prepared : Prepared) (stage : Usize) (sum : Sum)
    (prior : OwnerPrefix prepared stage sum) : QuarticSquares.StateValid sum := by
  obtain ⟨visits, history, _, _⟩ := prior.visits
  exact QuarticSquares.reachable_valid sum.limit (visits.map Visit.row) sum history

private theorem checked_cast_total {source : UScalarTy} (target : UScalarTy)
    (value : UScalar source) :
    ∃ returned, core.num.tryFromUScalar target value = ok returned ∧
      match returned with
      | .Ok word => value.val ≤ UScalar.max target ∧ word.val = value.val
      | .Err _ => UScalar.max target < value.val := by
  by_cases within : value.val ≤ UScalar.max target
  · have cast := UScalar.cast_inBounds_spec (src_ty := source) (tgt_ty := target) value within
    refine ⟨.Ok (UScalar.cast target value), ?_, within, ?_⟩
    · simp only [core.num.tryFromUScalar, within, ↓reduceIte]
    · simpa only [lift, spec_ok] using cast
  · exact ⟨.Err (), by simp only [core.num.tryFromUScalar, within, ↓reduceIte], by omega⟩

theorem count_cast (value : Usize) :
    ∃ returned,
      NavierChannel3SquaresSource.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from value = ok returned ∧
      match returned with
      | .Ok limit => limit.val = value.val
      | .Err _ => U64.max < value.val := by
  obtain ⟨returned, called, meaning⟩ := checked_cast_total .U64 value
  refine ⟨returned, called, ?_⟩
  cases returned with
  | Ok limit => exact meaning.2
  | Err _ => simpa only [UScalar.max_UScalarTy_U64_eq] using meaning

theorem cursor_cast (value : U64) :
    ∃ returned,
      NavierChannel3SquaresSource.Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from value = ok returned ∧
      match returned with
      | .Ok face => face.val = value.val
      | .Err _ => Usize.max < value.val := by
  obtain ⟨returned, called, meaning⟩ := checked_cast_total .Usize value
  refine ⟨returned, called, ?_⟩
  cases returned with
  | Ok face => exact meaning.2
  | Err _ => simpa only [UScalar.max_USize_eq] using meaning

theorem new_prefix (prepared : Prepared) (stage : Usize) (limit : U64) (sum : Sum)
    (active : ActiveStage prepared stage) (admitted : limit.val = faceCount prepared)
    (actual : NavierQuarticSource.reference.quartic_squares.RowSquares.new limit = ok sum) :
    OwnerPrefix prepared stage sum := by
  have meaning := QuarticSquares.new_spec limit
  rw [actual, spec_ok] at meaning
  obtain ⟨retained, _, _⟩ := meaning
  refine ⟨active, by rw [retained]; exact admitted, [], ?_, rfl, ?_⟩
  · rw [retained]
    exact QuarticSquares.Reachable.new sum actual
  · intro visit inside
    cases inside

/-- Both the active stage and exact per-stage count come from this owner.
Ordinary range refusal cannot create an initialized prefix. -/
theorem begin_spec (prepared : Prepared) (stage : Usize) :
    Core.begin prepared stage ⦃ returned => match returned with
      | .Ok sum => OwnerPrefix prepared stage sum ∧ sum.count = 0#u64
      | .Err error =>
          (¬ActiveStage prepared stage ∧ error = .Stage stage (SourceTemporal.descriptor (SourceHost.method prepared)).stages) ∨
          (ActiveStage prepared stage ∧ U64.max < faceCount prepared ∧
            error = .FaceCount prepared.state.current.pair.velocity.operator.layout.faces) ⦄ := by
  unfold Core.begin
  rw [forcing_method, bind_tc_ok, temporal_descriptor, bind_tc_ok]
  simp only [NavierChannel3SquaresSource.cartesian.channel3.temporal.Temporal3.impl.stages,
    NavierChannel3SquaresSource.cartesian.channel3.layout.ChannelLayout3.face_count, bind_tc_ok]
  by_cases inactive : stage ≥ (SourceTemporal.descriptor (SourceHost.method prepared)).stages
  · rw [if_pos inactive, spec_ok]
    exact Or.inl ⟨by unfold ActiveStage; exact Nat.not_lt_of_ge inactive, rfl⟩
  · rw [if_neg inactive]
    have active : ActiveStage prepared stage := by unfold ActiveStage; exact Nat.lt_of_not_ge inactive
    obtain ⟨cast, called, value⟩ := count_cast prepared.state.current.pair.velocity.operator.layout.faces
    rw [called, bind_tc_ok]
    cases cast with
    | Err _ =>
      rw [spec_ok]
      exact Or.inr ⟨active, value, rfl⟩
    | Ok limit =>
      dsimp only at value ⊢
      obtain ⟨sum, allocated, retained, count, _⟩ := spec_imp_exists (QuarticSquares.new_spec limit)
      rw [sum_new_call, allocated, bind_tc_ok, spec_ok]
      exact ⟨new_prefix prepared stage limit sum active value allocated, count⟩

theorem initialized (prepared : Prepared) (stage : Usize) (sum : Sum)
    (actual : Core.begin prepared stage = ok (.Ok sum)) : OwnerPrefix prepared stage sum := by
  have meaning := begin_spec prepared stage
  rw [actual, spec_ok] at meaning
  exact meaning.1

theorem canonical_append (visits : List Visit) (visit : Visit) (prior : Canonical visits)
    (next : visit.face.val = visits.length) : Canonical (visits ++ [visit]) := by
  unfold Canonical at *
  simp only [List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_singleton]
  rw [prior, next, List.range_succ]

theorem append_prefix (prepared : Prepared) (stage : Usize) (sum next : Sum) (visit : Visit)
    (prior : OwnerPrefix prepared stage sum) (valid : ValidVisit prepared stage visit)
    (cursor : visit.face.val = sum.count.val)
    (actual : NavierQuarticSource.reference.quartic_squares.RowSquares.push sum visit.row = ok (.Ok (), next)) :
    OwnerPrefix prepared stage next ∧ next.count.val = sum.count.val + 1 ∧
      next.limit = sum.limit := by
  obtain ⟨visits, history, canonical, valid_visits⟩ := prior.visits
  have meaning := QuarticSquares.push_spec sum visit.row
  rw [actual, spec_ok] at meaning
  obtain ⟨_, limit, count, _⟩ := meaning
  have exact_prior := QuarticSquares.reachable_exact sum.limit (visits.map Visit.row) sum history
  have length : sum.count.val = visits.length := by simpa only [List.length_map] using exact_prior.2.1
  have evaluated := QuarticSquares.evaluated_valid (converted visit.captured) visit.row valid.2
  have extended := QuarticSquares.Reachable.push history evaluated actual
  refine ⟨⟨prior.active, by rw [limit]; exact prior.admitted_count, visits ++ [visit], ?_,
    canonical_append visits visit canonical (cursor.trans length), ?_⟩, count, limit⟩
  · rw [limit, List.map_append, List.map_cons, List.map_nil]
    exact extended
  · intro member inside
    rcases List.mem_append.mp inside with earlier | last
    · exact valid_visits member earlier
    · have same : member = visit := by simpa only [List.mem_singleton] using last
      simpa only [same] using valid

theorem complete_call (sum : Sum) : Core.complete sum = ok (decide (sum.count = sum.limit)) := rfl

theorem complete_count (prepared : Prepared) (stage : Usize) (sum : Sum)
    (prior : OwnerPrefix prepared stage sum) (actual : Core.complete sum = ok true) :
    sum.count.val = faceCount prepared := by
  rw [complete_call] at actual
  have equal : sum.count = sum.limit := of_decide_eq_true (Result.ok.inj actual)
  rw [equal, prior.admitted_count]

end Navier.Channel3.Certificate.SourceSquaresPrefix
