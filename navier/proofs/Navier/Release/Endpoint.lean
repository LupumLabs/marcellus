import Navier.Release.Committed
import Navier.Rhs.Meaning

/-! Release and delay reports use one signed field interpretation and a physical reset. -/

open Aeneas Aeneas.Std Result
open NavierAuditedSource NavierAuditedSource.hybrid.audit
open scoped NNReal

namespace Navier.SourceProofs.ReleaseEndpoint

noncomputable def radius (report : ReleaseAudit) : ℝ≥0 :=
  ⟨(Arithmetic.denote report.numerator : ℝ) /
      ((2 : ℝ) ^ 1074 * Arithmetic.denote report.scaled_length), by positivity⟩

theorem radius_coe (report : ReleaseAudit) (words : reference.release.audit.Words) :
    (radius report : ℝ) =
      (ReleaseAudit.residualValue ⟨words, report.scaled_length, report.numerator⟩ : ℝ) := by
  change (Arithmetic.denote report.numerator : ℝ) /
    ((2 : ℝ) ^ 1074 * Arithmetic.denote report.scaled_length) = _
  simp only [ReleaseAudit.residualValue, Endpoint.Uniformization.wordDenominator, Rat.cast_div, Rat.cast_natCast, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]

noncomputable def amounts (words : reference.release.audit.Words) (valid : ReleaseAudit.InputAdmitted words) :
    Fin words.source.val.length → ℝ :=
  let subject := ReleaseAudit.wordSubject words valid
  fun cell => ((subject.lattice.grid.barycentric subject.lattice.point).amounts
    (subject.lattice.stockValue (Word.magnitude words.stock)) cell : ℝ)

theorem signed_nonnegative (word : Std.U64) (valid : Word.Admitted word) :
    (Arithmetic.Signed.signedWord word : ℝ) / (2 : ℝ) ^ 1074 = (Endpoint.decode word : ℝ) := by
  rw [Endpoint.Uniformization.decode_fraction, Rat.cast_div, Rat.cast_natCast]
  unfold Arithmetic.Signed.signedWord
  rcases valid.2 with sign | ⟨exponent, fraction⟩
  · simp only [sign, ↓reduceIte, Int.cast_natCast]
    simp only [Endpoint.Uniformization.wordDenominator, Nat.cast_pow, Nat.cast_ofNat, Rat.cast_pow, Rat.cast_ofNat]
  · have zero : Word.magnitude word = 0 := by simp only [Word.magnitude, exponent, fraction, ↓reduceIte]
    simp only [zero, neg_zero, ite_self, Int.cast_zero, zero_div, Nat.cast_zero]

theorem source_field (words : reference.release.audit.Words) (valid : ReleaseAudit.InputAdmitted words) :
    RhsAudit.storedField words.source words.source.val.length =
      fun cell => (Endpoint.decode ((ReleaseAudit.wordSubject words valid).source cell).val : ℝ) := by
  funext cell
  exact signed_nonnegative _ (valid.fields cell.val cell.isLt).1

theorem candidate_field (words : reference.release.audit.Words) (valid : ReleaseAudit.InputAdmitted words) :
    RhsAudit.storedField words.candidate words.source.val.length =
      fun cell => (Endpoint.decode ((ReleaseAudit.wordSubject words valid).candidate cell).val : ℝ) := by
  funext cell
  exact signed_nonnegative _ (valid.fields cell.val cell.isLt).2

theorem distance_cast {source target : Nat} (dimension : source = target)
    (first second : Fin source → ℝ) :
    Navier.Endpoint.distance (fun cell => first (Fin.cast dimension.symm cell))
      (fun cell => second (Fin.cast dimension.symm cell)) = Navier.Endpoint.distance first second := by
  cases dimension
  rfl

variable [NavierSource.PublicTypes] [NavierReleaseCallerSource.Operations]

theorem bound_error (source target : NavierSource.hybrid.Simulation) (budget next : PublicRelease.Budget)
    (receipt : CommittedRelease.Receipt)
    (actual : NavierReleaseCallerSource.hybrid.audit.Simulation.release_audited source budget =
      ok (.Ok receipt, target, next)) :
    ∃ (particle : hybrid.Particle) (words : reference.release.audit.Words)
      (valid : ReleaseAudit.InputAdmitted words),
      source.state.particle = some particle ∧
      words = AuditedRelease.inputWords (alloc.vec.Vec.deref source.state.dissolved)
        (alloc.vec.Vec.deref target.state.dissolved) source.model.length particle ∧
      ReleaseAudit.words receipt.2.2 = ok words ∧
      Navier.Endpoint.distance (RhsAudit.storedField words.candidate words.source.val.length)
        (RhsAudit.storedField words.source words.source.val.length + amounts words valid) =
          (radius receipt.2.2 : ℝ) := by
  obtain ⟨pending, back, prepared, receipt_eq, installed, _, _, _, _⟩ :=
    CommittedRelease.installed source target budget next receipt actual
  obtain ⟨execution⟩ := PublicRelease.returned source budget pending back next prepared
  obtain ⟨preparation⟩ := PublicRelease.prepare_returned source execution.prepared execution.prepareBack execution.prepared_call
  have source_eq : execution.prepared.state = source.state := congrArg (fun value : hybrid.PreparedRelease => value.state) preparation.owner
  have audited := execution.audit_call
  rw [PublicRelease.audit_shared] at audited
  obtain ⟨_, same, _⟩ := AuditedRelease.prepare_evidence _ _ _ _ _ _ audited
  obtain ⟨particle, words, valid, present, bound, read, distance⟩ := AuditedRelease.prepare_distance _ _ _ _ _ _ audited
  refine ⟨particle, words, valid, by simpa only [source_eq] using present,
    by simpa only [same, source_eq, installed] using bound, by simpa only [receipt_eq] using read, ?_⟩
  rw [radius_coe _ words, receipt_eq, distance, source_field words valid, candidate_field words valid]
  rfl

theorem bound_words (source target : NavierSource.hybrid.Simulation) (budget next : PublicRelease.Budget)
    (receipt : CommittedRelease.Receipt)
    (actual : NavierReleaseCallerSource.hybrid.audit.Simulation.release_audited source budget = ok (.Ok receipt, target, next))
    (words : reference.release.audit.Words) (valid : ReleaseAudit.InputAdmitted words)
    (read : ReleaseAudit.words receipt.2.2 = ok words) :
    Navier.Endpoint.distance (RhsAudit.storedField words.candidate words.source.val.length)
      (RhsAudit.storedField words.source words.source.val.length + amounts words valid) = (radius receipt.2.2 : ℝ) := by
  obtain ⟨_, other, admitted, _, _, observed, bound⟩ := bound_error source target budget next receipt actual
  have same : other = words := Result.ok.inj (observed.symm.trans read)
  cases same
  exact bound

end Navier.SourceProofs.ReleaseEndpoint

/-- info: 'Navier.SourceProofs.ReleaseEndpoint.radius_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.ReleaseEndpoint.radius_coe

/-- info: 'Navier.SourceProofs.ReleaseEndpoint.signed_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.ReleaseEndpoint.signed_nonnegative

/-- info: 'Navier.SourceProofs.ReleaseEndpoint.source_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.ReleaseEndpoint.source_field

/-- info: 'Navier.SourceProofs.ReleaseEndpoint.candidate_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.ReleaseEndpoint.candidate_field

/-- info: 'Navier.SourceProofs.ReleaseEndpoint.distance_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.ReleaseEndpoint.distance_cast

/-- info: 'Navier.SourceProofs.ReleaseEndpoint.bound_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.ReleaseEndpoint.bound_error

/-- info: 'Navier.SourceProofs.ReleaseEndpoint.bound_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.ReleaseEndpoint.bound_words
