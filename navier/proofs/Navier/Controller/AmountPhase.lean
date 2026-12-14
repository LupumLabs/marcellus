import Navier.AmountPhaseSource.Funs

/-! The production marker advances only after a complete sample transaction. -/

open Aeneas Aeneas.Std Result WP NavierAmountPhaseSource
open hybrid.amount_controller.phase reference.observation

namespace Navier.SourceProofs.Controller.AmountPhase

def Valid (progress : Progress) : Prop :=
  0 < progress.samples.val ∧ progress.samples.val ≤ 64 ∧
    match progress.phase with
    | .Completed => progress.index.val = progress.samples.val
    | _ => progress.index.val < progress.samples.val

instance (progress : Progress) : Decidable (Valid progress) := by
  unfold Valid
  cases progress.phase <;> infer_instance

def rank (progress : Progress) : Nat :=
  3 * (progress.samples.val - progress.index.val) -
    match progress.phase with
    | .PendingDecision _ => 1
    | .NeedRelease => 2
    | .NeedFlow | .Completed => 0

theorem new_success (samples : Std.Usize) (positive : 0 < samples.val)
    (bounded : samples.val ≤ 64) :
    Progress.new samples = ok (.Ok ⟨0#usize, samples, .NeedFlow⟩) ∧
      Valid ⟨0#usize, samples, .NeedFlow⟩ := by
  constructor
  · simp only [Progress.new, MAX_SAMPLES]
    have nonzero : samples ≠ 0#usize := by scalar_tac
    have limited : ¬samples > 64#usize := by scalar_tac
    simp only [nonzero, limited, ↓reduceIte]
  · exact ⟨positive, bounded, positive⟩

theorem new_refusal (samples : Std.Usize) (outside : samples.val = 0 ∨ 64 < samples.val) :
    Progress.new samples = ok (.Err .InvalidProgress) := by
  rcases outside with zero | large
  · have empty : samples = 0#usize := by scalar_tac
    simp only [Progress.new, empty, ↓reduceIte]
  · have limited : samples > 64#usize := by scalar_tac
    have nonzero : samples ≠ 0#usize := by scalar_tac
    simp only [Progress.new, MAX_SAMPLES, nonzero, limited, ↓reduceIte]

theorem getters (progress : Progress) :
    Progress.impl.index progress = ok progress.index ∧
      Progress.impl.samples progress = ok progress.samples ∧
      Progress.impl.phase progress = ok progress.phase := ⟨rfl, rfl, rfl⟩

theorem valid_spec (progress : Progress) : valid progress = ok (decide (Valid progress)) := by
  rcases progress with ⟨index, samples, phase⟩
  cases phase <;> simp only [valid, Valid, MAX_SAMPLES] <;>
    split_ifs <;> simp_all <;> scalar_tac

theorem valid_true (progress : Progress) (admitted : Valid progress) : valid progress = ok true := by
  simp only [valid_spec, admitted, decide_true]

theorem invalid_refusal (progress : Progress) (event : Event) (invalid : ¬Valid progress) :
    transition progress event = ok (.Err .InvalidProgress) := by
  simp only [transition, valid_spec, invalid, decide_false, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]

theorem complete_spec (progress : Progress) (positive : 0 < progress.samples.val)
    (bounded : progress.samples.val ≤ 64) (live : progress.index.val < progress.samples.val) :
    complete progress ⦃ after =>
      Valid after ∧ after.samples = progress.samples ∧ after.index.val = progress.index.val + 1 ∧
        after.phase = (if after.index = progress.samples then .Completed else .NeedFlow) ⦄ := by
  obtain ⟨index, added, value⟩ := spec_imp_exists
    (Usize.add_spec (x := progress.index) (y := 1#usize) (by scalar_tac))
  have successor : index.val = progress.index.val + 1 := by simpa using value
  unfold complete
  rw [added, bind_tc_ok]
  split
  · rename_i equal
    simp only [spec_ok, Valid]
    refine ⟨⟨positive, bounded, ?_⟩, True.intro, successor, ?_⟩
    · scalar_tac
    · simp only [equal, ↓reduceIte]
  · rename_i unequal
    simp only [spec_ok, Valid]
    refine ⟨⟨positive, bounded, ?_⟩, True.intro, successor, ?_⟩
    · scalar_tac
    · simp only [unequal, ↓reduceIte]

theorem observation_ready (progress : Progress) (decision : ThresholdDecision)
    (admitted : Valid progress) (phase : progress.phase = .NeedFlow) :
    transition progress (.ObservationReady decision) =
      ok (.Ok { progress with phase := .PendingDecision decision }) := by
  simp only [transition, valid_true progress admitted, bind_tc_ok, ↓reduceIte, phase]

theorem unresolved_retained (progress : Progress) (admitted : Valid progress)
    (phase : progress.phase = .PendingDecision .Unresolved) :
    transition progress .Decide = ok (.Ok progress) := by
  simp only [transition, valid_true progress admitted, bind_tc_ok, ↓reduceIte, phase]

theorem at_or_above (progress : Progress) (admitted : Valid progress)
    (phase : progress.phase = .PendingDecision .AtOrAbove) :
    transition progress .Decide = ok (.Ok { progress with phase := .NeedRelease }) := by
  simp only [transition, valid_true progress admitted, bind_tc_ok, ↓reduceIte, phase]

theorem completed_refusal (progress : Progress) (event : Event) (admitted : Valid progress)
    (phase : progress.phase = .Completed) :
    transition progress event = ok (.Err .WrongPhase) := by
  simp only [transition, valid_true progress admitted, bind_tc_ok, ↓reduceIte, phase]

def Returned (progress : Progress) (event : Event)
    (returned : core.result.Result Progress TransitionError) : Prop :=
      match returned with
      | .Ok after => Valid after ∧ after.samples = progress.samples ∧
          progress.index.val ≤ after.index.val ∧ after.index.val ≤ progress.index.val + 1 ∧
          (after.index.val = progress.index.val + 1 ↔
            (progress.phase = .PendingDecision .Below ∧ event = .Decide) ∨
            (progress.phase = .NeedRelease ∧ event = .ReleaseInstalled))
      | .Err error => error = .WrongPhase

theorem transition_spec (progress : Progress) (event : Event) (admitted : Valid progress) :
    ∃ returned, transition progress event = ok returned ∧ Returned progress event returned := by
  have accepted := valid_true progress admitted
  rcases progress with ⟨index, samples, phase⟩
  cases phase with
  | NeedFlow =>
    cases event with
    | ObservationReady decision =>
      refine ⟨.Ok ⟨index, samples, .PendingDecision decision⟩, by simp [transition, accepted], ?_⟩
      simp [Returned, Valid]
      exact admitted
    | Decide => exact ⟨.Err .WrongPhase, by simp [transition, accepted], rfl⟩
    | ReleaseInstalled => exact ⟨.Err .WrongPhase, by simp [transition, accepted], rfl⟩
  | PendingDecision decision =>
    cases event with
    | ObservationReady _ => exact ⟨.Err .WrongPhase, by simp [transition, accepted], rfl⟩
    | ReleaseInstalled => exact ⟨.Err .WrongPhase, by simp [transition, accepted], rfl⟩
    | Decide =>
      cases decision with
      | Below =>
        obtain ⟨after, called, sound⟩ := spec_imp_exists
          (complete_spec ⟨index, samples, .PendingDecision .Below⟩ admitted.1 admitted.2.1 admitted.2.2)
        refine ⟨.Ok after, by simp [transition, accepted, called], ?_⟩
        simp only [Returned]
        have next_index : after.index.val = index.val + 1 := sound.2.2.1
        exact ⟨sound.1, sound.2.1, by omega, by omega, by simp [next_index]⟩
      | AtOrAbove =>
        refine ⟨.Ok ⟨index, samples, .NeedRelease⟩, by simp [transition, accepted], ?_⟩
        simp [Returned, Valid]
        exact admitted
      | Unresolved =>
        refine ⟨.Ok ⟨index, samples, .PendingDecision .Unresolved⟩, by simp [transition, accepted], ?_⟩
        simp [Returned, Valid]
        exact admitted
  | NeedRelease =>
    cases event with
    | ObservationReady _ => exact ⟨.Err .WrongPhase, by simp [transition, accepted], rfl⟩
    | Decide => exact ⟨.Err .WrongPhase, by simp [transition, accepted], rfl⟩
    | ReleaseInstalled =>
      obtain ⟨after, called, sound⟩ := spec_imp_exists
        (complete_spec ⟨index, samples, .NeedRelease⟩ admitted.1 admitted.2.1 admitted.2.2)
      refine ⟨.Ok after, by simp [transition, accepted, called], ?_⟩
      simp only [Returned]
      have next_index : after.index.val = index.val + 1 := sound.2.2.1
      exact ⟨sound.1, sound.2.1, by omega, by omega, by simp [next_index]⟩
  | Completed => exact ⟨.Err .WrongPhase, by simp [transition, accepted], rfl⟩

theorem rank_bound (progress : Progress) (admitted : Valid progress) : rank progress ≤ 192 := by
  unfold rank
  have bounded := admitted.2.1
  cases progress.phase <;> omega

theorem complete_rank (progress : Progress) (after : Progress) (positive : 0 < progress.samples.val)
    (bounded : progress.samples.val ≤ 64) (live : progress.index.val < progress.samples.val)
    (actual : complete progress = ok after) : rank after < rank progress := by
  have sound := complete_spec progress positive bounded live
  simp only [actual, spec_ok] at sound
  have samples := sound.2.1
  have index := sound.2.2.1
  have phase := sound.2.2.2
  unfold rank
  rw [samples, phase]
  split_ifs <;> cases progress.phase <;> simp_all only [↓reduceIte] <;> scalar_tac

theorem transition_rank (progress after : Progress) (event : Event) (admitted : Valid progress)
    (actual : transition progress event = ok (.Ok after)) :
    rank after ≤ rank progress ∧
      (rank after = rank progress ↔ progress.phase = .PendingDecision .Unresolved ∧ event = .Decide) := by
  have accepted := valid_true progress admitted
  rcases progress with ⟨index, samples, phase⟩
  cases phase with
  | NeedFlow =>
    cases event with
    | ObservationReady decision =>
      have same : { index := index, samples := samples, phase := Phase.PendingDecision decision } = after := by
        simpa [transition, accepted] using actual
      subst after
      simp [rank]
      have live : index.val < samples.val := admitted.2.2
      omega
    | Decide => simp [transition, accepted] at actual
    | ReleaseInstalled => simp [transition, accepted] at actual
  | PendingDecision decision =>
    cases event with
    | ObservationReady _ => simp [transition, accepted] at actual
    | ReleaseInstalled => simp [transition, accepted] at actual
    | Decide =>
      cases decision with
      | Below =>
        obtain ⟨next, called, _⟩ := spec_imp_exists
          (complete_spec ⟨index, samples, .PendingDecision .Below⟩ admitted.1 admitted.2.1 admitted.2.2)
        have same : next = after := by simpa [transition, accepted, called] using actual
        subst after
        have less := complete_rank _ next admitted.1 admitted.2.1 admitted.2.2 called
        simpa using ⟨Nat.le_of_lt less, Nat.ne_of_lt less⟩
      | AtOrAbove =>
        have same : { index := index, samples := samples, phase := Phase.NeedRelease } = after := by
          simpa [transition, accepted] using actual
        subst after
        simp only [rank]
        have live : index.val < samples.val := admitted.2.2
        simp
        omega
      | Unresolved =>
        have same : { index := index, samples := samples, phase := Phase.PendingDecision .Unresolved } = after := by
          simpa [transition, accepted] using actual
        subst after
        simp
  | NeedRelease =>
    cases event with
    | ObservationReady _ => simp [transition, accepted] at actual
    | Decide => simp [transition, accepted] at actual
    | ReleaseInstalled =>
      obtain ⟨next, called, _⟩ := spec_imp_exists
        (complete_spec ⟨index, samples, .NeedRelease⟩ admitted.1 admitted.2.1 admitted.2.2)
      have same : next = after := by simpa [transition, accepted, called] using actual
      subst after
      have less := complete_rank _ next admitted.1 admitted.2.1 admitted.2.2 called
      simpa using ⟨Nat.le_of_lt less, Nat.ne_of_lt less⟩
  | Completed => simp [transition, accepted] at actual

theorem release_cannot_replay (progress after : Progress) (admitted : Valid progress)
    (actual : transition progress .ReleaseInstalled = ok (.Ok after)) :
    transition after .ReleaseInstalled = ok (.Err .WrongPhase) := by
  have accepted := valid_true progress admitted
  cases phase : progress.phase <;> simp [transition, accepted, phase] at actual
  case NeedRelease =>
    have live : progress.index.val < progress.samples.val := by
      simpa only [phase] using admitted.2.2
    obtain ⟨next, called, sound⟩ := spec_imp_exists
      (complete_spec progress admitted.1 admitted.2.1 live)
    have same : next = after := by simpa [called] using actual
    subst after
    have selected := sound.2.2.2
    by_cases equal : next.index = progress.samples <;>
      simp only [equal, ↓reduceIte] at selected <;>
      simp [transition, valid_true next sound.1, selected]

end Navier.SourceProofs.Controller.AmountPhase

/-- info: 'Navier.SourceProofs.Controller.AmountPhase.transition_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Controller.AmountPhase.transition_spec

/-- info: 'Navier.SourceProofs.Controller.AmountPhase.transition_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Controller.AmountPhase.transition_rank

/--
info: 'Navier.SourceProofs.Controller.AmountPhase.release_cannot_replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.SourceProofs.Controller.AmountPhase.release_cannot_replay
