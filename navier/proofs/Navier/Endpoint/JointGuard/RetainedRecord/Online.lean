import Navier.Endpoint.JointGuard.Isolation

/-! The episode declares the physical histories, guards and observation schedule.
Each accepted record covers every declared history that agrees with the designated
history on all guard readings published by its cut. Admission also revalidates
carried facts before an order check runs. -/

namespace Navier.Endpoint.JointGuard.RetainedRecord

open Set
open scoped NNReal

set_option autoImplicit false

noncomputable section

/-- Each retained fact has an interpretation on a single full history at absolute times. -/
inductive HistoryFact (History Label : Type*) where
  | absence (cut : ℝ) (ending : PrefixEnd)
  | firstBracket (lower upper : ℝ)
  | crossing (time : ℝ) (label : Label)
  | firstSet (lower upper : ℝ) (labels : Set Label)
  | historyProperty (histories : Set History)

def HistoryFact.Holds {History Label : Type*} (guard : History → ℝ → Label → ℝ)
    (origin : ℝ) (history : History) : HistoryFact History Label → Prop
  | .absence cut ending => ∀ t ∈ ending.times origin cut, ∀ label, guard history t label < 0
  | .firstBracket lower upper => ∃ t ∈ Icc lower upper, FirstContact (guard history) origin t
  | .crossing time label => 0 ≤ guard history time label
  | .firstSet lower upper labels => ∃ t ∈ Icc lower upper,
      FirstContact (guard history) origin t ∧ contactLabels (guard history) t = labels
  | .historyProperty histories => history ∈ histories

/-- The proposed family describes full histories, including their admitted continuations. -/
structure Record (History Label : Type*) where
  cut : ℝ
  histories : Set History
  facts : List (HistoryFact History Label)

def Record.absoluteTime {History Label : Type*} (record : Record History Label) (offset : ℝ) : ℝ :=
  record.cut + offset

/-- A guard reading can be published at or after its physical sample time. -/
structure GuardObservation (Label : Type*) (origin : ℝ) where
  label : Label
  sampledAt : ℝ
  publishedAt : ℝ
  afterOrigin : origin ≤ sampledAt
  sample_le_publish : sampledAt ≤ publishedAt

/-- The physical model and its history-independent observation schedule are fixed for
the entire lineage. Both observation and contact use the same guard. -/
structure Episode (History Label : Type*) where
  admissible : Set History
  reference : History
  reference_admissible : reference ∈ admissible
  guard : History → ℝ → Label → ℝ
  origin : ℝ
  schedule : Set (GuardObservation Label origin)

variable {History Label : Type*} {episode : Episode History Label}

/-- Compare the actual guard readings published through the inclusive cut. -/
def compatibleHistories (episode : Episode History Label) (cut : ℝ) : Set History :=
  {h | ∀ reading ∈ episode.schedule, reading.publishedAt ≤ cut →
    episode.guard h reading.sampledAt reading.label =
      episode.guard episode.reference reading.sampledAt reading.label}

theorem reference_mem_compatibleHistories (cut : ℝ) :
    episode.reference ∈ compatibleHistories episode cut :=
  fun _ _ _ => rfl

theorem compatibleHistories_antitone : Antitone (compatibleHistories episode) :=
  fun _ _ ordered _ compatible reading scheduled published =>
    compatible reading scheduled (published.trans ordered)

/-- A record may cover extra histories, with its facts checked on the entire family. -/
structure AcceptedRecord (episode : Episode History Label) where
  record : Record History Label
  afterOrigin : episode.origin ≤ record.cut
  covers_physical : episode.admissible ∩ compatibleHistories episode record.cut ⊆ record.histories
  facts_hold : ∀ fact ∈ record.facts, ∀ history ∈ record.histories,
    fact.Holds episode.guard episode.origin history

theorem AcceptedRecord.reference_mem (accepted : AcceptedRecord episode) :
    episode.reference ∈ accepted.record.histories :=
  accepted.covers_physical ⟨episode.reference_admissible, reference_mem_compatibleHistories _⟩

def AcceptedRecord.family (accepted : AcceptedRecord episode) :
    ReferenceFamily History episode.reference :=
  ⟨accepted.record.histories, accepted.reference_mem⟩

theorem AcceptedRecord.absence (accepted : AcceptedRecord episode)
    {cut : ℝ} {ending : PrefixEnd} (contains : .absence cut ending ∈ accepted.record.facts) :
    AbsencePrefix episode.guard accepted.family episode.origin cut ending :=
  fun h member => accepted.facts_hold _ contains h member

theorem AcceptedRecord.firstBracket (accepted : AcceptedRecord episode)
    {lower upper : ℝ} (contains : .firstBracket lower upper ∈ accepted.record.facts) :
    ∀ h ∈ accepted.family.members, ∃ t ∈ Icc lower upper,
      FirstContact (episode.guard h) episode.origin t :=
  fun h member => accepted.facts_hold _ contains h member

/-- Admission checks coverage of all survivors and revalidates facts on the full proposed set. -/
structure Admission (old : AcceptedRecord episode) (candidate : Record History Label) where
  elapsed : ℝ≥0
  clock : candidate.cut = old.record.cut + elapsed
  survivors : old.record.histories ∩ compatibleHistories episode candidate.cut ⊆ candidate.histories
  retainsFacts : ∀ fact ∈ old.record.facts, fact ∈ candidate.facts
  checkedFacts : ∀ fact ∈ candidate.facts, ∀ h ∈ candidate.histories,
    fact.Holds episode.guard episode.origin h

namespace Admission

variable {old : AcceptedRecord episode} {candidate : Record History Label}

theorem cut_le (checked : Admission old candidate) : old.record.cut ≤ candidate.cut := by
  rw [checked.clock]
  exact le_add_of_nonneg_right checked.elapsed.property

theorem covers_without_elapsed (checked : Admission old candidate) (same : checked.elapsed = 0) :
    old.record.histories ∩ compatibleHistories episode old.record.cut ⊆ candidate.histories := by
  have sameCut : candidate.cut = old.record.cut := by
    simpa [same] using checked.clock
  simpa only [sameCut] using checked.survivors

def adopt (checked : Admission old candidate) : AcceptedRecord episode where
  record := candidate
  afterOrigin := old.afterOrigin.trans checked.cut_le
  covers_physical := fun _ compatible => checked.survivors
    ⟨old.covers_physical ⟨compatible.1, compatibleHistories_antitone checked.cut_le compatible.2⟩,
      compatible.2⟩
  facts_hold := checked.checkedFacts

/-- A local offset at the new cut denotes the same absolute time from the old cut. -/
theorem absoluteTime_eq (checked : Admission old candidate) (offset : ℝ) :
    checked.adopt.record.absoluteTime offset = old.record.absoluteTime (checked.elapsed + offset) := by
  change candidate.cut + offset = old.record.cut + (checked.elapsed + offset)
  rw [checked.clock, add_assoc]

end Admission

/-- Closed conditional isolation binds its cover, reserve and attained bracket to this record. -/
structure FirstLabelCertificate (accepted : AcceptedRecord episode) (label : Label) where
  lower : ℝ
  upper : ℝ
  bracket_known : .firstBracket lower upper ∈ accepted.record.facts
  cells : ℕ
  cover : ClosedCover cells lower upper
  reserve : Fin cells → Label → ℝ
  isolation : ConditionalIsolation accepted.family episode.guard label cover reserve
  initial : ∀ h ∈ accepted.family.members, episode.guard h episode.origin label < 0
  continuous : ∀ h ∈ accepted.family.members,
    ContinuousOn (fun t => episode.guard h t label) (Icc episode.origin upper)

theorem FirstLabelCertificate.sound {accepted : AcceptedRecord episode} {label : Label}
    (certificate : FirstLabelCertificate accepted label) :
    ∀ h ∈ accepted.family.members, ∃ t ∈ Icc certificate.lower certificate.upper,
      FirstContact (episode.guard h) episode.origin t ∧
        FirstReach.IsFirstReach (fun s => episode.guard h s label) episode.origin t ∧
        episode.guard h t label = 0 ∧ contactLabels (episode.guard h) t = {label} :=
  refineBracket certificate.isolation (accepted.firstBracket certificate.bracket_known)
    certificate.initial certificate.continuous

theorem FirstLabelCertificate.sound_physical {accepted : AcceptedRecord episode} {label : Label}
    (certificate : FirstLabelCertificate accepted label) :
    ∀ h ∈ episode.admissible ∩ compatibleHistories episode accepted.record.cut,
      (HistoryFact.firstSet certificate.lower certificate.upper {label}).Holds
        episode.guard episode.origin h := by
  intro h compatible
  obtain ⟨t, within, first, _, _, labels⟩ :=
    certificate.sound h (accepted.covers_physical compatible)
  exact ⟨t, within, first, labels⟩

/-- The optional unresolved label set covers realized first sets. Membership in the
outer set alone supplies no realizing history. -/
structure OuterCandidates (accepted : AcceptedRecord episode) where
  labels : Set Label
  covers : ∀ h ∈ accepted.family.members, ∀ t, FirstContact (episode.guard h) episode.origin t →
    contactLabels (episode.guard h) t ⊆ labels

inductive AdmissionPremise
  | interpretation
  | referenceEvidence
  | survivorCoverage
  | inheritance
  | clock
  | conservation

inductive OrderPremise
  | attainedBracket
  | closedCover
  | physicalLift
  | strictReserve

/-- All outcomes after admission refer to one already checked record. -/
inductive OrderDecision (accepted : AcceptedRecord episode) where
  | unresolved (missing : OrderPremise) (outer : Option (OuterCandidates accepted))
  | exhausted (missing : OrderPremise) (outer : Option (OuterCandidates accepted))
  | unique (label : Label) (certificate : FirstLabelCertificate accepted label)
  | noContact (horizon : ℝ) (ordered : episode.origin ≤ horizon)
      (absence : .absence horizon .closedCut ∈ accepted.record.facts)

namespace OrderDecision

variable {accepted : AcceptedRecord episode}

private def storeFact (fact : HistoryFact History Label)
    (sound : ∀ h ∈ accepted.record.histories, fact.Holds episode.guard episode.origin h) :
    AcceptedRecord episode := by
  classical
  refine { accepted with
    record := { accepted.record with facts :=
      if fact ∈ accepted.record.facts then accepted.record.facts else fact :: accepted.record.facts }
    facts_hold := ?_ }
  intro carried listed h member
  split_ifs at listed
  · exact accepted.facts_hold carried listed h member
  · rcases List.mem_cons.mp listed with rfl | earlier
    · exact sound h member
    · exact accepted.facts_hold carried earlier h member

/-- A returned singleton becomes a carried fact of the adopted family. -/
def retained : OrderDecision accepted → AcceptedRecord episode
  | .unique label cert => storeFact (.firstSet cert.lower cert.upper {label}) fun h member => by
    obtain ⟨t, within, first, _, _, labels⟩ := cert.sound h member
    exact ⟨t, within, first, labels⟩
  | .unresolved .. => accepted
  | .exhausted .. => accepted
  | .noContact .. => accepted

@[simp] theorem retained_cut (decision : OrderDecision accepted) :
    decision.retained.record.cut = accepted.record.cut := by cases decision <;> rfl

@[simp] theorem retained_histories (decision : OrderDecision accepted) :
    decision.retained.record.histories = accepted.record.histories := by cases decision <;> rfl

theorem preserves_fact (decision : OrderDecision accepted) {fact : HistoryFact History Label}
    (listed : fact ∈ accepted.record.facts) : fact ∈ decision.retained.record.facts := by
  cases decision
  case unique label cert =>
    classical
    change fact ∈ (if _ then accepted.record.facts else _ :: accepted.record.facts)
    split_ifs
    · exact listed
    · exact List.mem_cons_of_mem _ listed
  all_goals exact listed

theorem retained_unique {label : Label} (certificate : FirstLabelCertificate accepted label) :
    (HistoryFact.firstSet certificate.lower certificate.upper {label}) ∈
      (OrderDecision.unique label certificate).retained.record.facts := by
  classical
  unfold retained storeFact
  dsimp only
  split_ifs with existing
  · exact existing
  · exact List.mem_cons_self

theorem retained_unique_if_known {label : Label} (cert : FirstLabelCertificate accepted label)
    (existing : (HistoryFact.firstSet cert.lower cert.upper {label}) ∈ accepted.record.facts) :
    (OrderDecision.unique label cert).retained = accepted := by
  classical
  simp [retained, storeFact, existing]

end OrderDecision

/-- An incomplete admission returns the predecessor. A decision is made only after adoption. -/
inductive Attempt (old : AcceptedRecord episode) where
  | rejected (failed : AdmissionPremise)
  | admissionExhausted (pending : AdmissionPremise)
  | admitted {candidate : Record History Label} (checked : Admission old candidate)
      (decision : OrderDecision checked.adopt)

namespace Attempt

variable {old : AcceptedRecord episode}

def retained : Attempt old → AcceptedRecord episode
  | .rejected _ => old
  | .admissionExhausted _ => old
  | .admitted _ decision => decision.retained

@[simp] theorem retained_rejected (failed : AdmissionPremise) :
    (Attempt.rejected (old := old) failed).retained = old := rfl

@[simp] theorem retained_admissionExhausted (pending : AdmissionPremise) :
    (Attempt.admissionExhausted (old := old) pending).retained = old := rfl

@[simp] theorem retained_admitted {candidate : Record History Label} (checked : Admission old candidate)
    (decision : OrderDecision checked.adopt) :
    (Attempt.admitted checked decision).retained = decision.retained := rfl

/-- Evidence from a rejected or unfinished admission does not narrow the interpretation. -/
def admittedEvidence : Attempt old → Set History
  | .rejected _ => univ
  | .admissionExhausted _ => univ
  | .admitted (candidate := candidate) _ _ => compatibleHistories episode candidate.cut

theorem reference_mem_admittedEvidence (attempt : Attempt old) :
    episode.reference ∈ attempt.admittedEvidence := by
  cases attempt with
  | rejected => exact mem_univ _
  | admissionExhausted => exact mem_univ _
  | admitted _ _ => exact reference_mem_compatibleHistories _

theorem covers_survivors (attempt : Attempt old) :
    old.record.histories ∩ attempt.admittedEvidence ⊆ attempt.retained.record.histories := by
  cases attempt with
  | rejected => exact fun _ member => member.1
  | admissionExhausted => exact fun _ member => member.1
  | admitted checked decision =>
    change _ ⊆ decision.retained.record.histories
    rw [decision.retained_histories]
    exact checked.survivors

theorem covers_compatible (attempt : Attempt old) :
    old.record.histories ∩ compatibleHistories episode attempt.retained.record.cut ⊆
      attempt.retained.record.histories := by
  intro h member
  refine attempt.covers_survivors ⟨member.1, ?_⟩
  cases attempt with
  | rejected | admissionExhausted => exact mem_univ _
  | admitted _ decision =>
    simpa only [retained, OrderDecision.retained_cut, admittedEvidence, Admission.adopt] using member.2

theorem preserves_fact (attempt : Attempt old) {fact : HistoryFact History Label}
    (member : fact ∈ old.record.facts) : fact ∈ attempt.retained.record.facts := by
  cases attempt with
  | rejected => exact member
  | admissionExhausted => exact member
  | admitted checked decision => exact decision.preserves_fact (checked.retainsFacts fact member)

theorem cut_le (attempt : Attempt old) : old.record.cut ≤ attempt.retained.record.cut := by
  cases attempt with
  | rejected => exact le_rfl
  | admissionExhausted => exact le_rfl
  | admitted checked decision =>
    change old.record.cut ≤ decision.retained.record.cut
    rw [decision.retained_cut]
    exact checked.cut_le

end Attempt

/-- Every finite sequence of outcomes is indexed by the exact record each attempt retains. -/
inductive Lineage (initial : AcceptedRecord episode) : AcceptedRecord episode → Type _
  | start : Lineage initial initial
  | step {previous : AcceptedRecord episode} (earlier : Lineage initial previous)
      (attempt : Attempt previous) : Lineage initial attempt.retained

namespace Lineage

variable {initial final : AcceptedRecord episode}

/-- The intersection is a logical summary of the evidence admitted on the finite lineage. -/
def admittedEvidence : {final : AcceptedRecord episode} → Lineage initial final → Set History
  | _, .start => univ
  | _, .step earlier attempt => earlier.admittedEvidence ∩ attempt.admittedEvidence

theorem reference_mem_admittedEvidence (lineage : Lineage initial final) :
    episode.reference ∈ lineage.admittedEvidence := by
  induction lineage with
  | start => exact mem_univ _
  | step earlier attempt ih => exact ⟨ih, attempt.reference_mem_admittedEvidence⟩

theorem covers_survivors (lineage : Lineage initial final) :
    initial.record.histories ∩ lineage.admittedEvidence ⊆ final.record.histories := by
  induction lineage with
  | start => exact fun _ member => member.1
  | step earlier attempt ih =>
    intro h member
    exact attempt.covers_survivors ⟨ih ⟨member.1, member.2.1⟩, member.2.2⟩

/-- Compatibility through the final cut implies compatibility at every earlier cut. -/
theorem covers_compatible (lineage : Lineage initial final) :
    initial.record.histories ∩ compatibleHistories episode final.record.cut ⊆
      final.record.histories := by
  induction lineage with
  | start => exact inter_subset_left
  | step earlier attempt ih =>
    intro h member
    exact attempt.covers_compatible
      ⟨ih ⟨member.1, compatibleHistories_antitone attempt.cut_le member.2⟩, member.2⟩

theorem preserves_fact (lineage : Lineage initial final) {fact : HistoryFact History Label}
    (member : fact ∈ initial.record.facts) : fact ∈ final.record.facts := by
  induction lineage with
  | start => exact member
  | step earlier attempt ih => exact attempt.preserves_fact ih

theorem cut_le (lineage : Lineage initial final) : initial.record.cut ≤ final.record.cut := by
  induction lineage with
  | start => exact le_rfl
  | step earlier attempt ih => exact ih.trans attempt.cut_le

/-- Every admissible history compatible at the final cut belongs to both records. -/
theorem covers_physical (lineage : Lineage initial final) :
    episode.admissible ∩ compatibleHistories episode final.record.cut ⊆
      initial.record.histories ∩ final.record.histories := by
  intro h compatible
  have present := initial.covers_physical
    ⟨compatible.1, compatibleHistories_antitone lineage.cut_le compatible.2⟩
  exact ⟨present, lineage.covers_compatible ⟨present, compatible.2⟩⟩

/-- The final record contains the fixed reference and validates every initially retained
fact even on histories that were added later. -/
theorem invariant (lineage : Lineage initial final) :
    episode.reference ∈ final.record.histories ∧
      (∀ fact ∈ initial.record.facts, ∀ h ∈ final.record.histories,
        fact.Holds episode.guard episode.origin h) :=
  ⟨lineage.covers_survivors ⟨initial.reference_mem, lineage.reference_mem_admittedEvidence⟩,
    fun fact member => final.facts_hold fact (lineage.preserves_fact member)⟩

end Lineage

namespace OnlineControls

/-- The second history agrees at the two endpoints but its companion guard crosses inside. -/
private def controlGuard (other : Bool) (t : ℝ) (label : Bool) : ℝ :=
  if label then
    if other then -1 + 8 * t * (1 - t) else -1
  else t - 1

private def controlRead : GuardObservation Bool 0 :=
  ⟨true, 1 / 2, 1 / 2, by norm_num, le_rfl⟩

private def controlEpisode : Episode Bool Bool where
  admissible := univ
  reference := false
  reference_admissible := mem_univ _
  guard := controlGuard
  origin := 0
  schedule := {controlRead}

private def startSnapshot : Record Bool Bool :=
  ⟨1, {false}, [.absence 1 .openCut, .firstBracket 1 1]⟩

private theorem reference_clear {t : ℝ} (before : t < 1) (label : Bool) :
    controlGuard false t label < 0 := by
  cases label
  · exact sub_neg.mpr before
  · norm_num [controlGuard]

private def starting : AcceptedRecord controlEpisode where
  record := startSnapshot
  afterOrigin := by norm_num [controlEpisode, startSnapshot]
  covers_physical := by
    intro h compatible
    cases h
    · exact mem_singleton _
    · have reading := compatible.2 controlRead (mem_singleton _) (by norm_num [controlRead, startSnapshot])
      norm_num [controlEpisode, controlRead, controlGuard] at reading
  facts_hold := by
    intro fact factMem h historyMem
    have href : h = false := mem_singleton_iff.mp historyMem
    subst h
    simp [startSnapshot] at factMem
    rcases factMem with rfl | rfl
    · intro t within label
      exact reference_clear within.2 label
    · refine ⟨1, by simp, by norm_num [controlEpisode], ⟨false, ?_⟩, ?_⟩
      · norm_num [contactLabels, controlEpisode, controlGuard]
      · exact fun t within label => reference_clear within.2 label

private def enlarged : Record Bool Bool :=
  { startSnapshot with histories := univ }

/-- Endpoint agreement and survivor inclusion can hold while an added full history
invalidates a retained absence fact. -/
theorem endpoint_agreement_fails_inheritance :
    (∀ label, controlGuard false 0 label = controlGuard true 0 label ∧
      controlGuard false 1 label = controlGuard true 1 label) ∧
    starting.record.histories ∩ compatibleHistories controlEpisode enlarged.cut ⊆
      enlarged.histories ∧
    ¬ Nonempty (Admission starting enlarged) := by
  refine ⟨?_, subset_univ _, ?_⟩
  · intro label
    cases label <;> norm_num [controlGuard]
  · rintro ⟨admitted⟩
    have fact := admitted.checkedFacts (.absence 1 .openCut) (by simp [enlarged, startSnapshot])
      true (mem_univ _)
    have invalid := fact (1 / 2) (by norm_num [PrefixEnd.times, controlEpisode]) true
    norm_num [controlEpisode, controlGuard] at invalid

private def advanceSnapshot : Record Bool Bool :=
  { startSnapshot with cut := 2 }

private def admittedAdvance : Admission starting advanceSnapshot where
  elapsed := 1
  clock := by norm_num [advanceSnapshot, starting, startSnapshot]
  survivors := fun _ member => member.1
  retainsFacts := fun _ member => member
  checkedFacts := starting.facts_hold

/-- A failed or exhausted sign search keeps the changed cut and its facts. The same
exhaustion during admission, or an admission rejection, returns the old record. -/
theorem order_failure_retains_adopted :
    let unresolved := Attempt.admitted admittedAdvance (.unresolved .strictReserve none)
    let signExhausted := Attempt.admitted admittedAdvance (.exhausted .strictReserve none)
    let beforeAdmission := Attempt.admissionExhausted (old := starting) .survivorCoverage
    let rejected := Attempt.rejected (old := starting) .inheritance
    unresolved.retained.record = advanceSnapshot ∧ signExhausted.retained.record = advanceSnapshot ∧
      beforeAdmission.retained = starting ∧ rejected.retained = starting ∧
      unresolved.retained ≠ starting ∧
      (HistoryFact.firstBracket 1 1 : HistoryFact Bool Bool) ∈ unresolved.retained.record.facts := by
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro equal
    have cuts := congrArg (fun (r : AcceptedRecord controlEpisode) => r.record.cut) equal
    change (2 : ℝ) = 1 at cuts
    norm_num at cuts
  · change _ ∈ startSnapshot.facts
    simp [startSnapshot]

private def alternate (history : Bool) (t : ℝ) (label : Bool) : ℝ :=
  if label = history then t - 1 else -1

private def initialRead (label : Bool) : GuardObservation Bool 0 :=
  ⟨label, 0, 0, le_rfl, le_rfl⟩

private def lateRead : GuardObservation Bool 0 :=
  ⟨false, 1, 1, zero_le_one, le_rfl⟩

private def alternateEpisode : Episode Bool Bool where
  admissible := univ
  reference := false
  reference_admissible := mem_univ _
  guard := alternate
  origin := 0
  schedule := range initialRead ∪ {lateRead}

private theorem alternate_first (h : Bool) : FirstContact (alternate h) 0 1 where
  after_origin := zero_le_one
  reached := ⟨h, by norm_num [contactLabels, alternate]⟩
  earlier t before i := by
    by_cases same : i = h
    · simpa [alternate, same] using sub_neg.mpr before.2
    · norm_num [alternate, same]

private theorem alternate_first_labels (h : Bool) :
    contactLabels (alternate h) 1 = {h} := by
  ext i
  by_cases same : i = h <;> norm_num [contactLabels, alternate, same]

private theorem alternate_compatible_at_origin : true ∈ compatibleHistories alternateEpisode 0 := by
  intro reading _ published
  have atZero : reading.sampledAt = 0 :=
    (reading.sample_le_publish.trans published).antisymm reading.afterOrigin
  change alternate true reading.sampledAt reading.label = alternate false reading.sampledAt reading.label
  rw [atZero]
  cases reading.label <;> norm_num [alternate]

private theorem alternate_revealed : true ∉ compatibleHistories alternateEpisode 1 := by
  intro compatible
  have reading := compatible lateRead (Or.inr (mem_singleton _)) le_rfl
  norm_num [alternateEpisode, lateRead, alternate] at reading

private def alternateRecord (cut : ℝ) (afterOrigin : 0 ≤ cut) (histories : Set Bool)
    (coverage : alternateEpisode.admissible ∩ compatibleHistories alternateEpisode cut ⊆ histories) :
    AcceptedRecord alternateEpisode where
  record := ⟨cut, histories, [.firstBracket 1 1]⟩
  afterOrigin := afterOrigin
  covers_physical := coverage
  facts_hold := by
    intro fact listed h _
    have chosen := List.mem_singleton.mp listed
    rw [chosen]
    exact ⟨1, by simp, alternate_first h⟩

private def atOrigin : AcceptedRecord alternateEpisode :=
  alternateRecord 0 le_rfl univ (subset_univ _)

private def bracketOnly : AcceptedRecord alternateEpisode :=
  alternateRecord 1 zero_le_one {false} (by
    intro h compatible
    cases h
    · exact mem_singleton _
    · exact (alternate_revealed compatible.2).elim)

private def premature : Record Bool Bool :=
  { bracketOnly.record with cut := 0 }

/-- Both histories are physically admissible and have the same readings at time zero. -/
theorem singleton_initializer_rejected :
    ¬ ∃ accepted : AcceptedRecord alternateEpisode,
      accepted.record.cut = 0 ∧ accepted.record.histories = {false} := by
  rintro ⟨accepted, atZero, singleton⟩
  have compatible : true ∈ compatibleHistories alternateEpisode accepted.record.cut := by
    rw [atZero]
    exact alternate_compatible_at_origin
  have retained := accepted.covers_physical ⟨mem_univ true, compatible⟩
  rw [singleton] at retained
  simp at retained

/-- A sample taken at time one is unavailable through the time zero cut. -/
theorem time_one_read_unavailable_at_zero :
    ¬ ∃ reading : GuardObservation Bool 0, reading.sampledAt = 1 ∧ reading.publishedAt ≤ 0 := by
  rintro ⟨reading, sampled, published⟩
  have impossible := reading.sample_le_publish.trans published
  rw [sampled] at impossible
  norm_num at impossible

/-- The actual guard readings agree throughout the prefix at time zero. The histories
have opposite unique first labels later, so admission cannot narrow to the reference
at time zero. -/
theorem zero_elapsed_cannot_drop_compatible :
    true ∈ compatibleHistories alternateEpisode 0 ∧
      (∀ h, FirstContact (alternate h) 0 1 ∧ contactLabels (alternate h) 1 = {h}) ∧
      ¬ Nonempty (Admission atOrigin premature) := by
  refine ⟨alternate_compatible_at_origin, fun h => ⟨alternate_first h, alternate_first_labels h⟩, ?_⟩
  rintro ⟨admitted⟩
  have retained := admitted.survivors ⟨mem_univ true, alternate_compatible_at_origin⟩
  simp [premature, bracketOnly, alternateRecord] at retained

private def revealingRead : Admission atOrigin bracketOnly.record where
  elapsed := 1
  clock := by norm_num [bracketOnly, atOrigin, alternateRecord]
  survivors := by
    intro h member
    cases h
    · exact mem_singleton _
    · exact (alternate_revealed member.2).elim
  retainsFacts := fun _ listed => listed
  checkedFacts := bracketOnly.facts_hold

/-- The published reading at time one distinguishes the two histories and justifies
the same narrowing at that later cut. -/
theorem later_read_allows_narrowing :
    ∃ admitted : Admission atOrigin bracketOnly.record,
      true ∈ atOrigin.record.histories ∧ admitted.adopt.record.histories = {false} ∧
      true ∉ compatibleHistories alternateEpisode admitted.adopt.record.cut :=
  ⟨revealingRead, mem_univ _, rfl, alternate_revealed⟩

private def labelKnown : FirstLabelCertificate bracketOnly false where
  lower := 1
  upper := 1
  bracket_known := List.mem_cons_self
  cells := 1
  cover := ⟨fun _ => 1, fun _ => 1, fun _ mem => ⟨0, mem⟩⟩
  reserve _ _ := 1
  isolation := ⟨fun _ _ _ => zero_lt_one, fun _ h member _ _ _ i different => by
    have same : h = false := mem_singleton_iff.mp member
    subst h
    simp [alternateEpisode, alternate, different]⟩
  initial h member := by
    have same : h = false := mem_singleton_iff.mp member
    subst h
    norm_num [alternateEpisode, alternate]
  continuous h member := by
    have same : h = false := mem_singleton_iff.mp member
    subst h
    simpa [alternateEpisode, alternate] using (continuous_id.sub continuous_const).continuousOn

/-- A later history may satisfy the existing bracket while violating the certified first set. -/
theorem returned_label_prevents_wrong_enlargement :
    let decided := (OrderDecision.unique false labelKnown).retained
    let enlarged := { decided.record with histories := univ }
    (HistoryFact.firstBracket 1 1 : HistoryFact Bool Bool).Holds alternate 0 true ∧
      ¬ Nonempty (Admission decided enlarged) := by
  refine ⟨⟨1, by simp, alternate_first true⟩, ?_⟩
  rintro ⟨admitted⟩
  obtain ⟨t, within, _, labels⟩ := admitted.checkedFacts _ (OrderDecision.retained_unique labelKnown)
    true (mem_univ _)
  change t ∈ Icc (1 : ℝ) 1 at within
  have time : t = 1 := within.2.antisymm within.1
  have wrong : true ∈ contactLabels (alternate true) t := by norm_num [contactLabels, alternate, time]
  change contactLabels (alternate true) t = {false} at labels
  rw [labels] at wrong
  simp at wrong

end OnlineControls

end

end Navier.Endpoint.JointGuard.RetainedRecord
