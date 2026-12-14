import Navier.FreeSurface.Word
import Navier.FreeSurface.EvolutionBounds

/-! Ordinary returns and numerical meanings of the emitted two-phase evolution. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceSource

namespace Navier.FreeSurface.Evolution

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def phaseWord (phase : free_surface.Q44Phase) (index : Fin 2) : Std.U64 :=
  phase.words.val[index.val]'(by rw [phase.words.property]; exact index.isLt)

theorem phaseWord_read (phase : free_surface.Q44Phase) (index : Std.Usize)
    (inside : index.val < 2) :
    Array.index_usize phase.words index = ok (phaseWord phase ⟨index.val, inside⟩) := by
  obtain ⟨entry, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec phase.words index (by simpa using inside))
  simpa only [phaseWord, same] using called

def HeightBound (phase : free_surface.Q44Phase) : Prop :=
  ∀ index, (Word.wordValue (phaseWord phase index)).natAbs ≤ 2 ^ 36

private theorem cast64_128 (word : Std.U64) :
    (core.convert.num.FromU128U64.from word).val = word.val := by
  simp only [core.convert.num.FromU128U64.from]
  change (BitVec.setWidth 128 word.bv).toNat = word.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by have := word.bv.isLt; omega)

theorem height_range_exact (phase : free_surface.Q44Phase) :
    ∃ reply, free_surface.evolution.height_range phase = ok reply ∧
      ((reply = .Ok () ∧ HeightBound phase) ∨
       (reply = .Err .InitialRange ∧ ¬HeightBound phase)) := by
  have read0 : Array.index_usize phase.words 0#usize = ok (phaseWord phase 0) :=
    phaseWord_read phase 0#usize (by decide)
  have read1 : Array.index_usize phase.words 1#usize = ok (phaseWord phase 1) :=
    phaseWord_read phase 1#usize (by decide)
  obtain ⟨decoded0, call0, value0, _, _⟩ := Word.decode_exact (phaseWord phase 0)
  obtain ⟨decoded1, call1, value1, _, _⟩ := Word.decode_exact (phaseWord phase 1)
  have magnitude0 : decoded0.magnitude.val = (Word.wordValue (phaseWord phase 0)).natAbs := by
    rw [← value0, Word.signedValue_abs]
  have magnitude1 : decoded1.magnitude.val = (Word.wordValue (phaseWord phase 1)).natAbs := by
    rw [← value1, Word.signedValue_abs]
  have limit : free_surface.profile.HEIGHT_COMPONENT = ok 68719476736#u64 := by
    unfold free_surface.profile.HEIGHT_COMPONENT
    rfl
  have castLimit : (core.convert.num.FromU128U64.from 68719476736#u64).val = 2 ^ 36 := by
    rw [cast64_128]
    rfl
  by_cases excess0 : 68719476736 < decoded0.magnitude.val
  · refine ⟨.Err .InitialRange, ?_, Or.inr ⟨rfl, ?_⟩⟩
    · simp [free_surface.evolution.height_range, read0, call0, limit, excess0, lift, bind_tc_ok]
    · intro bounded
      have bound := bounded 0
      have large : 2 ^ 36 < decoded0.magnitude.val := excess0
      omega
  · by_cases excess1 : 68719476736 < decoded1.magnitude.val
    · refine ⟨.Err .InitialRange, ?_, Or.inr ⟨rfl, ?_⟩⟩
      · simp [free_surface.evolution.height_range, read0, call0, limit, read1, call1,
          excess1, lift, bind_tc_ok]
      · intro bounded
        have bound := bounded 1
        have large : 2 ^ 36 < decoded1.magnitude.val := excess1
        omega
    · refine ⟨.Ok (), ?_, Or.inl ⟨rfl, ?_⟩⟩
      · simp [free_surface.evolution.height_range, read0, call0, limit, excess0, read1, call1,
          excess1, lift, bind_tc_ok]
      · intro index
        fin_cases index
        · change (Word.wordValue (phaseWord phase 0)).natAbs ≤ 2 ^ 36
          rw [← magnitude0]
          omega
        · change (Word.wordValue (phaseWord phase 1)).natAbs ≤ 2 ^ 36
          rw [← magnitude1]
          omega

theorem height_range_admitted (phase : free_surface.Q44Phase) (bounded : HeightBound phase) :
    free_surface.evolution.height_range phase = ok (.Ok ()) := by
  obtain ⟨reply, actual, success | refusal⟩ := height_range_exact phase
  · simpa only [success.1] using actual
  · exact False.elim (refusal.2 bounded)

theorem q_numerators_returns (parameters : free_surface.Parameters24)
    (force eta : free_surface.Q44Phase) :
    ∃ reply, free_surface.evolution.q_numerators parameters force eta = ok reply := by
  have f0 : Array.index_usize force.words 0#usize = ok (phaseWord force 0) :=
    phaseWord_read force 0#usize (by decide)
  have f1 : Array.index_usize force.words 1#usize = ok (phaseWord force 1) :=
    phaseWord_read force 1#usize (by decide)
  have h0 : Array.index_usize eta.words 0#usize = ok (phaseWord eta 0) :=
    phaseWord_read eta 0#usize (by decide)
  have h1 : Array.index_usize eta.words 1#usize = ok (phaseWord eta 1) :=
    phaseWord_read eta 1#usize (by decide)
  obtain ⟨reply0, call0⟩ := Word.q_numerator_returns (phaseWord force 0) (phaseWord eta 0)
    parameters.kappa_numerator parameters.kappa_denominator
  unfold free_surface.evolution.q_numerators
  simp! only [f0, h0, call0, bind_tc_ok]
  cases reply0 with
  | Err error => exact ⟨.Err .Arithmetic, rfl⟩
  | Ok q0 =>
    obtain ⟨reply1, call1⟩ := Word.q_numerator_returns (phaseWord force 1) (phaseWord eta 1)
      parameters.kappa_numerator parameters.kappa_denominator
    simp! only [f1, h1, call1, bind_tc_ok]
    cases reply1 with
    | Err error => exact ⟨.Err .Arithmetic, rfl⟩
    | Ok q1 =>
      obtain ⟨inside, checked, _⟩ := Word.within_q_exact (Array.make 2#usize [q0, q1])
        parameters.kappa_denominator
      simp! only [checked, bind_tc_ok]
      cases inside with
      | Err error => exact ⟨.Err .Arithmetic, rfl⟩
      | Ok within =>
        cases within
        · exact ⟨.Err .Invariant, rfl⟩
        · exact ⟨.Ok (Array.make 2#usize [q0, q1]), rfl⟩

theorem chart_after_total (chart : free_surface.Chart) (swap : Bool) :
    ∃ after, free_surface.evolution.chart_after chart swap = ok after := by
  cases chart <;> cases swap <;>
    simp [free_surface.evolution.chart_after, free_surface.profile.Chart.swapped]

theorem beta_total (chart : free_surface.Chart) :
    ∃ beta, free_surface.profile.Chart.beta_q48 chart = ok beta ∧ beta.val < 2 ^ 48 := by
  cases chart <;> simp [free_surface.profile.Chart.beta_q48]

theorem candidate_returns (owner : free_surface.Producer) (piece : free_surface.packet.Piece) :
    ∃ reply, free_surface.evolution.Producer.candidate owner piece = ok reply := by
  obtain ⟨chart, chartCall⟩ := chart_after_total owner.current.chart piece.swap
  obtain ⟨start, startCall⟩ := q_numerators_returns owner.parameters piece.force_start owner.current.eta
  unfold free_surface.evolution.Producer.candidate
  simp! only [chartCall, startCall, bind_tc_ok]
  cases start with
  | Err error => exact ⟨.Err error, rfl⟩
  | Ok q =>
    have h0 : Array.index_usize owner.current.eta.words 0#usize = ok (phaseWord owner.current.eta 0) :=
      phaseWord_read owner.current.eta 0#usize (by decide)
    have h1 : Array.index_usize owner.current.eta.words 1#usize = ok (phaseWord owner.current.eta 1) :=
      phaseWord_read owner.current.eta 1#usize (by decide)
    have q0 : Array.index_usize q 0#usize = ok (Word.component q 0) :=
      Word.component_read q 0#usize (by decide)
    have q1 : Array.index_usize q 1#usize = ok (Word.component q 1) :=
      Word.component_read q 1#usize (by decide)
    obtain ⟨beta, betaCall, _⟩ := beta_total chart
    obtain ⟨reply0, call0⟩ := Word.advance_returns (phaseWord owner.current.eta 0)
      (Word.component q 0) beta owner.parameters.kappa_denominator
    simp! only [core.result.Result.Insts.CoreOpsTry.branch, h0, q0, betaCall, call0, bind_tc_ok]
    cases reply0 with
    | Err error => exact ⟨.Err .Arithmetic, rfl⟩
    | Ok height0 =>
      obtain ⟨reply1, call1⟩ := Word.advance_returns (phaseWord owner.current.eta 1)
        (Word.component q 1) beta owner.parameters.kappa_denominator
      simp! only [h1, q1, call1, bind_tc_ok]
      cases reply1 with
      | Err error => exact ⟨.Err .Arithmetic, rfl⟩
      | Ok height1 =>
        let etaEnd : free_surface.Q44Phase := ⟨Array.make 2#usize [height0, height1]⟩
        obtain ⟨height, heightCall, _⟩ := height_range_exact etaEnd
        dsimp only [etaEnd] at heightCall
        simp! only [free_surface.Q44Phase.from_words, heightCall, bind_tc_ok]
        cases height with
        | Err error => exact ⟨.Err error, rfl⟩
        | Ok within =>
          obtain ⟨finish, finishCall⟩ := q_numerators_returns owner.parameters piece.force_end etaEnd
          dsimp only [etaEnd] at finishCall
          simp! only [core.result.Result.Insts.CoreOpsTry.branch, finishCall, bind_tc_ok]
          cases finish with
          | Err error => exact ⟨.Err error, rfl⟩
          | Ok finalQ =>
            refine ⟨.Ok ⟨owner.parameters, owner.origin, owner.current.eta, etaEnd,
              piece.force_start, piece.force_end, owner.current.chart, chart, owner.sequence⟩, ?_⟩
            rfl

def qNumerator (parameters : free_surface.Parameters24) (force eta : free_surface.Q44Phase)
    (index : Fin 2) : ℤ :=
  (parameters.kappa_denominator.val : ℤ) * Word.wordValue (phaseWord force index) -
    (parameters.kappa_numerator.val : ℤ) * Word.wordValue (phaseWord eta index)

def QBall (parameters : free_surface.Parameters24) (force eta : free_surface.Q44Phase) : Prop :=
  (qNumerator parameters force eta 0 ^ 2 + qNumerator parameters force eta 1 ^ 2) * 2 ^ 24 ≤
    ((parameters.kappa_denominator.val : ℤ) * 2 ^ 44) ^ 2 * 25

def QMeaning (parameters : free_surface.Parameters24) (force eta : free_surface.Q44Phase)
    (q : Word.Pair) : Prop :=
  ∀ index, Word.signedValue (Word.component q index) = qNumerator parameters force eta index ∧
    Word.Canonical (Word.component q index)

theorem q_numerators_admitted (parameters : free_surface.Parameters24)
    (force eta : free_surface.Q44Phase) (kn : parameters.kappa_numerator.val < 2 ^ 73)
    (kd : parameters.kappa_denominator.val < 2 ^ 72) (forceBound : HeightBound force)
    (heightBound : HeightBound eta) (ball : QBall parameters force eta) :
    ∃ q, free_surface.evolution.q_numerators parameters force eta = ok (.Ok q) ∧
      QMeaning parameters force eta q ∧
      (∀ index, (Word.component q index).magnitude.val < 2 ^ 110) := by
  obtain ⟨q0, call0, value0, canonical0, bound0⟩ :=
    Word.q_numerator_admitted_total (phaseWord force 0) (phaseWord eta 0)
      parameters.kappa_numerator parameters.kappa_denominator kn kd (forceBound 0) (heightBound 0)
  obtain ⟨q1, call1, value1, canonical1, bound1⟩ :=
    Word.q_numerator_admitted_total (phaseWord force 1) (phaseWord eta 1)
      parameters.kappa_numerator parameters.kappa_denominator kn kd (forceBound 1) (heightBound 1)
  let q : Word.Pair := Array.make 2#usize [q0, q1]
  have component0 : Word.component q 0 = q0 := rfl
  have component1 : Word.component q 1 = q1 := rfl
  have integerNorm : (Word.normSquared q : ℤ) =
      qNumerator parameters force eta 0 ^ 2 + qNumerator parameters force eta 1 ^ 2 := by
    rw [Word.normSquared_integer, component0, component1, value0, value1]
    rfl
  have within : Word.normSquared q * 2 ^ 24 ≤
      (parameters.kappa_denominator.val * 2 ^ 44) ^ 2 * 25 := by
    unfold QBall at ball
    rw [← integerNorm] at ball
    exact_mod_cast ball
  obtain ⟨accepted, checkCall, comparison⟩ := Word.within_q_total q parameters.kappa_denominator
    (Word.within_q_admitted_bounds q parameters.kappa_denominator
      (by simpa only [component0] using bound0) (by simpa only [component1] using bound1) kd)
  have acceptedValue : accepted = true := comparison.mpr within
  rw [acceptedValue] at checkCall
  have f0 : Array.index_usize force.words 0#usize = ok (phaseWord force 0) :=
    phaseWord_read force 0#usize (by decide)
  have f1 : Array.index_usize force.words 1#usize = ok (phaseWord force 1) :=
    phaseWord_read force 1#usize (by decide)
  have h0 : Array.index_usize eta.words 0#usize = ok (phaseWord eta 0) :=
    phaseWord_read eta 0#usize (by decide)
  have h1 : Array.index_usize eta.words 1#usize = ok (phaseWord eta 1) :=
    phaseWord_read eta 1#usize (by decide)
  refine ⟨q, ?_, ?_, ?_⟩
  · dsimp only [q] at checkCall
    simp! only [free_surface.evolution.q_numerators, f0, h0, call0, f1, h1, call1,
      checkCall, bind_tc_ok, Bool.true_eq, ↓reduceIte]
    rfl
  · intro index
    fin_cases index
    · exact ⟨value0, canonical0⟩
    · exact ⟨value1, canonical1⟩
  · intro index
    fin_cases index
    · exact bound0
    · exact bound1

private theorem bind_success {α β : Type} (call : Result α) (next : α → Result β)
    {returned : β} (actual : call >>= next = ok returned) :
    ∃ input, call = ok input ∧ next input = ok returned := by
  cases call <;> simp_all [bind_tc_ok, bind_tc_fail, bind_tc_div]

local macro "unpack_checked " input:ident called:ident rest:ident " from " actual:ident : tactic =>
  `(tactic|
    (obtain ⟨reply, $called, $rest⟩ := bind_success _ _ $actual
     have has_value : ∃ value, reply = core.result.Result.Ok value := by
       cases reply with
       | Ok value => exact ⟨value, rfl⟩
       | Err error =>
         simp! [core.result.Result.Insts.CoreOpsTry.branch,
           core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
           core.convert.FromSame.from] at $rest:ident
     obtain ⟨$input, reply_value⟩ := has_value
     rw [reply_value] at $called:ident $rest:ident
     dsimp only [core.result.Result.Insts.CoreOpsTry.branch] at $rest:ident))

theorem q_numerators_of_success (parameters : free_surface.Parameters24)
    (force eta : free_surface.Q44Phase) (q : Word.Pair)
    (actual : free_surface.evolution.q_numerators parameters force eta = ok (.Ok q)) :
    QMeaning parameters force eta q ∧ QBall parameters force eta := by
  have f0 : Array.index_usize force.words 0#usize = ok (phaseWord force 0) :=
    phaseWord_read force 0#usize (by decide)
  have f1 : Array.index_usize force.words 1#usize = ok (phaseWord force 1) :=
    phaseWord_read force 1#usize (by decide)
  have h0 : Array.index_usize eta.words 0#usize = ok (phaseWord eta 0) :=
    phaseWord_read eta 0#usize (by decide)
  have h1 : Array.index_usize eta.words 1#usize = ok (phaseWord eta 1) :=
    phaseWord_read eta 1#usize (by decide)
  unfold free_surface.evolution.q_numerators at actual
  simp! only [f0, h0, bind_tc_ok] at actual
  unpack_checked q0 call0 rest from actual
  simp! only [f1, h1, bind_tc_ok] at rest
  unpack_checked q1 call1 rest from rest
  obtain ⟨inside, checkCall, rest⟩ := bind_success _ _ rest
  cases inside with
  | Err error => cases rest
  | Ok accepted =>
    cases accepted with
    | false => cases rest
    | true =>
      cases rest
      let pair : Word.Pair := Array.make 2#usize [q0, q1]
      have component0 : Word.component pair 0 = q0 := rfl
      have component1 : Word.component pair 1 = q1 := rfl
      have value0 := Word.q_numerator_of_success (phaseWord force 0) (phaseWord eta 0)
        parameters.kappa_numerator parameters.kappa_denominator q0 call0
      have value1 := Word.q_numerator_of_success (phaseWord force 1) (phaseWord eta 1)
        parameters.kappa_numerator parameters.kappa_denominator q1 call1
      have within := (Word.within_q_of_success pair parameters.kappa_denominator true checkCall).mp rfl
      refine ⟨?_, ?_⟩
      · intro index
        fin_cases index
        · exact value0
        · exact value1
      · have integerNorm := Word.normSquared_integer pair
        rw [component0, component1, value0.1, value1.1] at integerNorm
        change (Word.normSquared pair : ℤ) = qNumerator parameters force eta 0 ^ 2 +
          qNumerator parameters force eta 1 ^ 2 at integerNorm
        unfold QBall
        rw [← integerNorm]
        exact_mod_cast within

noncomputable def phaseVector (phase : free_surface.Q44Phase) : EvolutionBounds.Vector :=
  EvolutionBounds.scaled (fun index => Word.wordValue (phaseWord phase index)) 1

noncomputable def kappa (parameters : free_surface.Parameters24) : ℝ :=
  (parameters.kappa_numerator.val : ℝ) / parameters.kappa_denominator.val

noncomputable def qVector (parameters : free_surface.Parameters24)
    (force eta : free_surface.Q44Phase) : EvolutionBounds.Vector :=
  EvolutionBounds.scaled (qNumerator parameters force eta) parameters.kappa_denominator.val

theorem qVector_relation (parameters : free_surface.Parameters24)
    (force eta : free_surface.Q44Phase) (positive : 0 < parameters.kappa_denominator.val) :
    qVector parameters force eta = phaseVector force - kappa parameters • phaseVector eta := by
  have nonzero : (parameters.kappa_denominator.val : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positive
  ext index
  simp only [qVector, phaseVector, kappa, EvolutionBounds.scaled, WithLp.ofLp_toLp,
    PiLp.sub_apply, PiLp.smul_apply, Nat.cast_one, div_one, smul_eq_mul,
    qNumerator, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  field_simp

theorem q_ball_iff_norm (parameters : free_surface.Parameters24)
    (force eta : free_surface.Q44Phase) (positive : 0 < parameters.kappa_denominator.val) :
    QBall parameters force eta ↔ ‖qVector parameters force eta‖ ≤ 5 * 2 ^ 32 := by
  exact EvolutionBounds.scaled_ball (qNumerator parameters force eta)
    parameters.kappa_denominator.val positive

theorem height_bound_of_ball (parameters : free_surface.Parameters24)
    (force eta : free_surface.Q44Phase) (positive : 0 < parameters.kappa_denominator.val)
    (lower : 3 / 2 ≤ kappa parameters) (amplitude : ‖phaseVector force‖ ≤ 23 * 2 ^ 31)
    (ball : QBall parameters force eta) : HeightBound eta := by
  have components := EvolutionBounds.height_components (phaseVector force) (phaseVector eta)
    (qVector parameters force eta) (kappa parameters) (qVector_relation parameters force eta positive)
    lower amplitude ((q_ball_iff_norm parameters force eta positive).mp ball)
  intro index
  have component := components index
  simp only [phaseVector, EvolutionBounds.scaled, WithLp.ofLp_toLp, Nat.cast_one, div_one] at component
  have realBound : ((Word.wordValue (phaseWord eta index)).natAbs : ℝ) ≤ 2 ^ 36 := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact component
  exact_mod_cast realBound

theorem phaseVector_apply (phase : free_surface.Q44Phase) (index : Fin 2) :
    phaseVector phase index = (Word.wordValue (phaseWord phase index) : ℝ) := by
  simp only [phaseVector, EvolutionBounds.scaled, WithLp.ofLp_toLp, Nat.cast_one, div_one]

theorem qVector_apply (parameters : free_surface.Parameters24)
    (force eta : free_surface.Q44Phase) (index : Fin 2) :
    qVector parameters force eta index =
      (qNumerator parameters force eta index : ℝ) / parameters.kappa_denominator.val := rfl

noncomputable def roundingError (parameters : free_surface.Parameters24)
    (force before after : free_surface.Q44Phase) (beta : Std.U64) : EvolutionBounds.Vector :=
  phaseVector after - phaseVector before -
    ((beta.val : ℝ) / 2 ^ 53) • qVector parameters force before

theorem rounding_error_norm (parameters : free_surface.Parameters24)
    (force before after : free_surface.Q44Phase) (q : Word.Pair) (beta : Std.U64)
    (positive : 0 < parameters.kappa_denominator.val) (meaning : QMeaning parameters force before q)
    (actual : ∀ index, reference.free_surface.advance (phaseWord before index)
      (Word.component q index) beta parameters.kappa_denominator = ok (.Ok (phaseWord after index))) :
    ‖roundingError parameters force before after beta‖ ≤ 1 := by
  apply EvolutionBounds.rounding_norm
  intro index
  have half := (Word.advance_half_unit (phaseWord before index) (phaseWord after index)
    (Word.component q index) beta parameters.kappa_denominator (actual index)).1
  rw [(meaning index).1] at half
  have bounded := EvolutionBounds.rounding_component
    (Word.wordValue (phaseWord before index)) (Word.wordValue (phaseWord after index))
    (qNumerator parameters force before index) beta.val parameters.kappa_denominator.val positive half
  have product : (beta.val : ℝ) / 2 ^ 53 *
      ((qNumerator parameters force before index : ℝ) / parameters.kappa_denominator.val) =
      (qNumerator parameters force before index : ℝ) * beta.val /
        ((parameters.kappa_denominator.val : ℝ) * 2 ^ 53) := by ring
  simpa only [roundingError, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    phaseVector_apply, qVector_apply, product] using bounded

theorem qVector_step (parameters : free_surface.Parameters24)
    (force0 force1 before after : free_surface.Q44Phase) (beta : Std.U64)
    (positive : 0 < parameters.kappa_denominator.val) :
    qVector parameters force1 after =
      (1 - kappa parameters * beta.val / 2 ^ 53) • qVector parameters force0 before +
        (phaseVector force1 - phaseVector force0) -
        kappa parameters • roundingError parameters force0 before after beta := by
  rw [qVector_relation parameters force1 after positive,
    qVector_relation parameters force0 before positive]
  ext index
  simp only [roundingError, qVector_relation parameters force0 before positive,
    PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem q_ball_preserved (parameters : free_surface.Parameters24)
    (force0 force1 before after : free_surface.Q44Phase) (q : Word.Pair) (beta : Std.U64)
    (positive : 0 < parameters.kappa_denominator.val)
    (kappaLower : ((199 : ℝ) / 200) ^ 2 + 199 / 200 ≤ kappa parameters)
    (kappaUpper : kappa parameters ≤ ((201 : ℝ) / 200) ^ 2 + 201 / 200)
    (betaLower : 33831096821131 ≤ beta.val) (betaUpper : beta.val ≤ 33858860199658)
    (ball : QBall parameters force0 before)
    (slew : ‖phaseVector force1 - phaseVector force0‖ ≤ 2 ^ 27)
    (meaning : QMeaning parameters force0 before q)
    (actual : ∀ index, reference.free_surface.advance (phaseWord before index)
      (Word.component q index) beta parameters.kappa_denominator = ok (.Ok (phaseWord after index))) :
    QBall parameters force1 after := by
  apply (q_ball_iff_norm parameters force1 after positive).mpr
  rw [qVector_step parameters force0 force1 before after beta positive]
  have coefficient := EvolutionBounds.coefficient_bounds (kappa parameters) beta.val
    kappaLower kappaUpper (by exact_mod_cast betaLower) (by exact_mod_cast betaUpper)
  exact EvolutionBounds.step_ball _ _ _ _ _
    ((q_ball_iff_norm parameters force0 before positive).mp ball) slew
    (rounding_error_norm parameters force0 before after q beta positive meaning actual)
    coefficient.1 coefficient.2 (by nlinarith only [kappaLower])
    (by norm_num at kappaUpper ⊢; linarith)

theorem height_bound_of_amplitude (phase : free_surface.Q44Phase)
    (amplitude : ‖phaseVector phase‖ ≤ 23 * 2 ^ 31) : HeightBound phase := by
  intro index
  have component : |phaseVector phase index| ≤ 23 * 2 ^ 31 :=
    (PiLp.norm_apply_le (phaseVector phase) index).trans amplitude
  rw [phaseVector_apply] at component
  have realBound : ((Word.wordValue (phaseWord phase index)).natAbs : ℝ) ≤ 2 ^ 36 := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    norm_num at component ⊢
    linarith
  exact_mod_cast realBound

theorem beta_bounds (chart : free_surface.Chart) :
    ∃ beta, free_surface.profile.Chart.beta_q48 chart = ok beta ∧
      33831096821131 ≤ beta.val ∧ beta.val ≤ 33858860199658 ∧ beta.val < 2 ^ 48 := by
  cases chart <;> simp [free_surface.profile.Chart.beta_q48]

theorem q_component_bound (parameters : free_surface.Parameters24)
    (force eta : free_surface.Q44Phase) (q : Word.Pair)
    (meaning : QMeaning parameters force eta q) (ball : QBall parameters force eta) :
    ∀ index, (Word.component q index).magnitude.val ≤ 5 * parameters.kappa_denominator.val * 2 ^ 32 := by
  have integerNorm := Word.normSquared_integer q
  rw [(meaning 0).1, (meaning 1).1] at integerNorm
  have within : Word.normSquared q * 2 ^ 24 ≤
      (parameters.kappa_denominator.val * 2 ^ 44) ^ 2 * 25 := by
    unfold QBall at ball
    rw [← integerNorm] at ball
    exact_mod_cast ball
  simp only [Word.normSquared, pow_two] at within
  have components : (Word.component q 0).magnitude.val ≤ 5 * parameters.kappa_denominator.val * 2 ^ 32 ∧
      (Word.component q 1).magnitude.val ≤ 5 * parameters.kappa_denominator.val * 2 ^ 32 := by
    constructor <;> nlinarith
  intro index
  fin_cases index
  · exact components.1
  · exact components.2

theorem candidate_total (owner : free_surface.Producer) (piece : free_surface.packet.Piece)
    (kn : owner.parameters.kappa_numerator.val < 2 ^ 73)
    (kd : owner.parameters.kappa_denominator.val < 2 ^ 72)
    (positive : 0 < owner.parameters.kappa_denominator.val)
    (kappaLower : ((199 : ℝ) / 200) ^ 2 + 199 / 200 ≤ kappa owner.parameters)
    (kappaUpper : kappa owner.parameters ≤ ((201 : ℝ) / 200) ^ 2 + 201 / 200)
    (amplitude0 : ‖phaseVector piece.force_start‖ ≤ 23 * 2 ^ 31)
    (amplitude1 : ‖phaseVector piece.force_end‖ ≤ 23 * 2 ^ 31)
    (ball : QBall owner.parameters piece.force_start owner.current.eta)
    (slew : ‖phaseVector piece.force_end - phaseVector piece.force_start‖ ≤ 2 ^ 27) :
    ∃ chart beta q etaEnd,
      free_surface.evolution.chart_after owner.current.chart piece.swap = ok chart ∧
      free_surface.profile.Chart.beta_q48 chart = ok beta ∧
      free_surface.evolution.q_numerators owner.parameters piece.force_start owner.current.eta = ok (.Ok q) ∧
      QMeaning owner.parameters piece.force_start owner.current.eta q ∧
      (∀ index, reference.free_surface.advance (phaseWord owner.current.eta index)
        (Word.component q index) beta owner.parameters.kappa_denominator = ok (.Ok (phaseWord etaEnd index))) ∧
      QBall owner.parameters piece.force_end etaEnd ∧ HeightBound etaEnd ∧
      free_surface.evolution.Producer.candidate owner piece = ok (.Ok
        ⟨owner.parameters, owner.origin, owner.current.eta, etaEnd, piece.force_start,
          piece.force_end, owner.current.chart, chart, owner.sequence⟩) := by
  obtain ⟨chart, chartCall⟩ := chart_after_total owner.current.chart piece.swap
  obtain ⟨beta, betaCall, betaLower, betaUpper, betaSmall⟩ := beta_bounds chart
  have kappaBound : 3 / 2 ≤ kappa owner.parameters := by nlinarith only [kappaLower]
  have heightBound := height_bound_of_ball owner.parameters piece.force_start owner.current.eta
    positive kappaBound amplitude0 ball
  obtain ⟨q, qCall, meaning, _⟩ := q_numerators_admitted owner.parameters piece.force_start
    owner.current.eta kn kd (height_bound_of_amplitude _ amplitude0) heightBound ball
  have qBound := q_component_bound owner.parameters piece.force_start owner.current.eta q meaning ball
  have ratioBound (index : Fin 2) :
      (Word.component q index).magnitude.val ≤ owner.parameters.kappa_denominator.val * 2 ^ 35 := by
    calc
      _ ≤ 5 * owner.parameters.kappa_denominator.val * 2 ^ 32 := qBound index
      _ = owner.parameters.kappa_denominator.val * (5 * 2 ^ 32) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by norm_num)
  obtain ⟨height0, call0, _⟩ := Word.advance_admitted_total (phaseWord owner.current.eta 0)
    (Word.component q 0) beta owner.parameters.kappa_denominator (heightBound 0) (ratioBound 0)
    betaSmall positive kd
  obtain ⟨height1, call1, _⟩ := Word.advance_admitted_total (phaseWord owner.current.eta 1)
    (Word.component q 1) beta owner.parameters.kappa_denominator (heightBound 1) (ratioBound 1)
    betaSmall positive kd
  let etaEnd : free_surface.Q44Phase := ⟨Array.make 2#usize [height0, height1]⟩
  have calls : ∀ index, reference.free_surface.advance (phaseWord owner.current.eta index)
      (Word.component q index) beta owner.parameters.kappa_denominator = ok (.Ok (phaseWord etaEnd index)) := by
    intro index
    fin_cases index
    · exact call0
    · exact call1
  have finalBall := q_ball_preserved owner.parameters piece.force_start piece.force_end
    owner.current.eta etaEnd q beta positive kappaLower kappaUpper betaLower betaUpper ball slew meaning calls
  have finalHeight := height_bound_of_ball owner.parameters piece.force_end etaEnd positive
    kappaBound amplitude1 finalBall
  have heightCall := height_range_admitted etaEnd finalHeight
  obtain ⟨finalQ, finalCall, _, _⟩ := q_numerators_admitted owner.parameters piece.force_end
    etaEnd kn kd (height_bound_of_amplitude _ amplitude1) finalHeight finalBall
  have h0 : Array.index_usize owner.current.eta.words 0#usize = ok (phaseWord owner.current.eta 0) :=
    phaseWord_read owner.current.eta 0#usize (by decide)
  have h1 : Array.index_usize owner.current.eta.words 1#usize = ok (phaseWord owner.current.eta 1) :=
    phaseWord_read owner.current.eta 1#usize (by decide)
  have q0 : Array.index_usize q 0#usize = ok (Word.component q 0) := Word.component_read q 0#usize (by decide)
  have q1 : Array.index_usize q 1#usize = ok (Word.component q 1) := Word.component_read q 1#usize (by decide)
  refine ⟨chart, beta, q, etaEnd, chartCall, betaCall, qCall, meaning, calls, finalBall, finalHeight, ?_⟩
  dsimp only [etaEnd] at heightCall finalCall ⊢
  simp! only [free_surface.evolution.Producer.candidate, chartCall, qCall,
    core.result.Result.Insts.CoreOpsTry.branch, h0, q0, betaCall, call0, h1, q1, call1,
    free_surface.Q44Phase.from_words, heightCall, finalCall, bind_tc_ok]

end Navier.FreeSurface.Evolution
