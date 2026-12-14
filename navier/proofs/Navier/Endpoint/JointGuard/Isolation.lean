import Navier.Endpoint.FirstReach
import Navier.Endpoint.JointGuard.History

/-! Conditional isolation of an inclusive first contact on fixed physical histories.
The finite cells may overlap. Each cell, including both of its endpoints, must have
its own interpretation of the retained histories and the same physical guards. -/

namespace Navier.Endpoint.JointGuard

set_option autoImplicit false

open Set
open scoped NNReal

variable {History Label : Type*}

/-- Every label satisfying its closed guard at the indicated physical time. -/
def contactLabels (guard : ℝ → Label → ℝ) (time : ℝ) : Set Label :=
  {i | 0 ≤ guard time i}

/-- An attained contact of some label, preceded by strict absence of every label. -/
structure FirstContact (guard : ℝ → Label → ℝ) (origin time : ℝ) : Prop where
  after_origin : origin ≤ time
  reached : (contactLabels guard time).Nonempty
  earlier : ∀ t ∈ Ico origin time, ∀ i, guard t i < 0

/-- Initial negativity and physical continuity recover the inclusive antecedent
at an accepted first event, even when its label has yet to be determined. -/
theorem FirstContact.nonpositive {guard : ℝ → Label → ℝ} {origin time : ℝ} {k : Label}
    (first : FirstContact guard origin time) (initial : guard origin k < 0)
    (continuous : ContinuousOn (fun t => guard t k) (Icc origin time)) : guard time k ≤ 0 := by
  by_contra! positive
  obtain ⟨t, within, zero⟩ := intermediate_value_Icc first.after_origin continuous
    (show (0 : ℝ) ∈ Icc (guard origin k) (guard time k) from ⟨initial.le, positive.le⟩)
  have before : t < time := within.2.lt_of_ne fun equal => positive.ne' (equal ▸ zero)
  exact (first.earlier t ⟨within.1, before⟩ k).ne zero

/-- An already interpreted sign at the event suffices to refine that same event time. -/
theorem FirstContact.isolate {guard : ℝ → Label → ℝ} {origin time : ℝ} {k : Label}
    (first : FirstContact guard origin time) (nonpositive : guard time k ≤ 0)
    (excluded : ∀ i, i ≠ k → guard time i < 0) :
    FirstReach.IsFirstReach (fun t => guard t k) origin time ∧ guard time k = 0 ∧
      contactLabels guard time = {k} := by
  have onlyLabel (i : Label) (active : i ∈ contactLabels guard time) : i = k := by
    by_contra different
    exact (excluded i different).not_ge active
  obtain ⟨i, active⟩ := first.reached
  have hit : k ∈ contactLabels guard time := onlyLabel i active ▸ active
  exact ⟨⟨first.after_origin, hit, fun t ht => first.earlier t ht k⟩,
    nonpositive.antisymm hit, eq_singleton_iff_unique_mem.mpr ⟨hit, onlyLabel⟩⟩

/-- A finite cover of the closed bracket, including a possible point bracket. -/
structure ClosedCover (n : ℕ) (lower upper : ℝ) where
  left : Fin n → ℝ
  right : Fin n → ℝ
  covers : ∀ t ∈ Icc lower upper, ∃ c, t ∈ Icc (left c) (right c)

variable {reference : History} {family : ReferenceFamily History reference}
variable {guard : History → ℝ → Label → ℝ} {k : Label} {n : ℕ} {origin lower upper : ℝ}
variable {cover : ClosedCover n lower upper} {reserve : Fin n → Label → ℝ}

/-- A positive reserve for each companion on each cell while the physical guard is nonpositive. -/
structure ConditionalIsolation (family : ReferenceFamily History reference)
    (guard : History → ℝ → Label → ℝ) (k : Label) (cover : ClosedCover n lower upper)
    (reserve : Fin n → Label → ℝ) : Prop where
  positive : ∀ c i, i ≠ k → 0 < reserve c i
  companion : ∀ c, ∀ h ∈ family.members, ∀ t ∈ Icc (cover.left c) (cover.right c),
    guard h t k ≤ 0 → ∀ i, i ≠ k → guard h t i ≤ -reserve c i

theorem ConditionalIsolation.refineAt (isolation : ConditionalIsolation family guard k cover reserve)
    {h : History} (member : h ∈ family.members) {time : ℝ} (inside : time ∈ Icc lower upper)
    (first : FirstContact (guard h) origin time) (nonpositive : guard h time k ≤ 0) :
    FirstReach.IsFirstReach (fun t => guard h t k) origin time ∧ guard h time k = 0 ∧
      contactLabels (guard h) time = {k} := by
  obtain ⟨c, inCell⟩ := cover.covers time inside
  exact first.isolate nonpositive fun i different =>
    (isolation.companion c h member time inCell nonpositive i different).trans_lt
      (neg_neg_of_pos (isolation.positive c i different))

/-- A record can supply the boundary sign with the attained event. No new sign at
either bracket cut is needed to refine the label for every history, including the reference. -/
theorem refineAttainedBracket (isolation : ConditionalIsolation family guard k cover reserve)
    (accepted : ∀ h ∈ family.members, ∃ time ∈ Icc lower upper,
      FirstContact (guard h) origin time ∧ guard h time k ≤ 0) :
    ∀ h ∈ family.members, ∃ time ∈ Icc lower upper, FirstContact (guard h) origin time ∧
      FirstReach.IsFirstReach (fun t => guard h t k) origin time ∧ guard h time k = 0 ∧
      contactLabels (guard h) time = {k} := by
  intro h member
  obtain ⟨time, inside, first, nonpositive⟩ := accepted h member
  exact ⟨time, inside, first, isolation.refineAt member inside first nonpositive⟩

/-- Physical continuity supplies the boundary sign when the accepted bracket only
records attainment and earlier absence. Both interval flags and the attained event are preserved. -/
theorem refineBracket (isolation : ConditionalIsolation family guard k cover reserve)
    (accepted : ∀ h ∈ family.members, ∃ time ∈ Icc lower upper, FirstContact (guard h) origin time)
    (initial : ∀ h ∈ family.members, guard h origin k < 0)
    (continuous : ∀ h ∈ family.members, ContinuousOn (fun t => guard h t k) (Icc origin upper)) :
    ∀ h ∈ family.members, ∃ time ∈ Icc lower upper, FirstContact (guard h) origin time ∧
      FirstReach.IsFirstReach (fun t => guard h t k) origin time ∧ guard h time k = 0 ∧
      contactLabels (guard h) time = {k} := by
  apply refineAttainedBracket isolation
  intro h member
  obtain ⟨time, inside, first⟩ := accepted h member
  exact ⟨time, inside, first, first.nonpositive (initial h member)
    ((continuous h member).mono (Icc_subset_Icc_right inside.2))⟩

/-- A row is a joint outer state on its cell. The same interpreted row supplies the
antecedent error and every outward signed-difference error for a physical pair. -/
structure StoredGapCertificate (family : ReferenceFamily History reference)
    (guard : History → ℝ → Label → ℝ) (k : Label) (cover : ClosedCover n lower upper)
    (reserve : Fin n → Label → ℝ) where
  Row : Fin n → Type*
  storedK : (c : Fin n) → Row c → ℝ
  storedGap : (c : Fin n) → Row c → Label → ℝ
  etaK : Fin n → ℝ≥0
  etaGap : Fin n → Label → ℝ≥0
  positive : ∀ c i, i ≠ k → 0 < reserve c i
  interpreted : ∀ c, ∀ h ∈ family.members, ∀ t ∈ Icc (cover.left c) (cover.right c),
    ∃ row : Row c, |guard h t k - storedK c row| ≤ etaK c ∧ ∀ i, i ≠ k →
      storedGap c row i - etaGap c i ≤ guard h t k - guard h t i
  checked : ∀ c (row : Row c), storedK c row ≤ etaK c → ∀ i, i ≠ k →
    reserve c i + etaGap c i ≤ storedGap c row i

/-- The same row bounds numerical overstatement of the leading guard and of
each companion gap on its closed cell. -/
theorem ConditionalIsolation.of_signedRows (Row : Fin n → Type*)
    (storedK : (c : Fin n) → Row c → ℝ) (storedGap : (c : Fin n) → Row c → Label → ℝ)
    (etaK : Fin n → ℝ≥0) (etaGap : Fin n → Label → ℝ≥0)
    (positive : ∀ c i, i ≠ k → 0 < reserve c i)
    (interpreted : ∀ c, ∀ h ∈ family.members, ∀ t ∈ Icc (cover.left c) (cover.right c),
      ∃ row : Row c, storedK c row - guard h t k ≤ etaK c ∧
        ∀ i, i ≠ k → storedGap c row i - etaGap c i ≤ guard h t k - guard h t i)
    (checked : ∀ c (row : Row c), storedK c row ≤ etaK c →
      ∀ i, i ≠ k → reserve c i + etaGap c i ≤ storedGap c row i) :
    ConditionalIsolation family guard k cover reserve where
  positive := positive
  companion := by
    intro c h member t inCell antecedent i different
    obtain ⟨row, leading, outward⟩ := interpreted c h member t inCell
    have expanded : storedK c row ≤ etaK c := by linarith only [leading, antecedent]
    linarith only [antecedent, checked c row expanded i different, outward i different]

/-- Charge the directional error on the enlarged stored antecedent, including equality. -/
theorem StoredGapCertificate.isolates (certificate : StoredGapCertificate family guard k cover reserve) :
    ConditionalIsolation family guard k cover reserve := by
  refine ConditionalIsolation.of_signedRows certificate.Row certificate.storedK certificate.storedGap
    certificate.etaK certificate.etaGap certificate.positive ?_ certificate.checked
  intro c h member t inCell
  obtain ⟨row, accuracy, outward⟩ := certificate.interpreted c h member t inCell
  exact ⟨row, by linarith only [(abs_le.mp accuracy).1], outward⟩

/-- A common inclusive upper witness can also build the bracket from an open absence
prefix. The distinguished guard's zero and all companion exclusions use the same history. -/
theorem firstContactAtCommonCut (isolation : ConditionalIsolation family guard k cover reserve)
    (ordered : origin ≤ lower) (cuts : lower ≤ upper)
    (initial : ∀ h ∈ family.members, guard h origin k < 0)
    (continuous : ∀ h ∈ family.members, ContinuousOn (fun t => guard h t k) (Icc origin upper))
    (earlierAbsence : AbsencePrefix guard family origin lower .openCut) {eligible : ℝ → Prop}
    (cut : FirstReach.CommonCut eligible (fun h t => guard h t k) family.members upper) :
    ∀ h ∈ family.members, ∃ time ∈ Icc lower upper, FirstContact (guard h) origin time ∧
      FirstReach.IsFirstReach (fun t => guard h t k) origin time ∧ guard h time k = 0 ∧
      contactLabels (guard h) time = {k} := by
  intro h member
  have start := initial h member
  have finish := cut.nonnegative h member
  have advances : origin < upper := (ordered.trans cuts).lt_of_ne fun same =>
    start.not_ge (same.symm ▸ finish)
  obtain ⟨time, within, reach, zero⟩ := FirstReach.firstReach_of_prefix (guard := fun t => guard h t k)
    le_rfl advances (continuous h member) (fun t ht => (ht.2.antisymm ht.1).symm ▸ start) finish
  have inside : time ∈ Icc lower upper := ⟨le_of_not_gt fun before =>
    (earlierAbsence h member time ⟨reach.after_origin, before⟩ k).ne zero, within.2⟩
  have first : FirstContact (guard h) origin time := by
    refine ⟨reach.after_origin, ⟨k, zero.ge⟩, ?_⟩
    intro t earlier i
    by_cases before : t < lower
    · exact earlierAbsence h member t ⟨earlier.1, before⟩ i
    · obtain ⟨c, inCell⟩ := cover.covers t ⟨le_of_not_gt before, earlier.2.le.trans within.2⟩
      have below := reach.earlier t earlier
      by_cases same : i = k
      · exact same.symm ▸ below
      · exact (isolation.companion c h member t inCell below.le i same).trans_lt
          (neg_neg_of_pos (isolation.positive c i same))
  exact ⟨time, inside, first, isolation.refineAt member inside first zero.le⟩

/-- A companion's later contact consumes at least its reserve in one-sided growth.
For a uniform modulus this excludes every later offset where the modulus is strictly smaller. -/
theorem ConditionalIsolation.laterContact_requires_growth
    (isolation : ConditionalIsolation family guard k cover reserve) {h : History}
    (member : h ∈ family.members) {c : Fin n} {time horizon : ℝ}
    (inCell : time ∈ Icc (cover.left c) (cover.right c)) (antecedent : guard h time k ≤ 0)
    {i : Label} (different : i ≠ k) {ω : ℝ → ℝ}
    (growth : ∀ t ∈ Icc time horizon, guard h t i - guard h time i ≤ ω (t - time))
    {t : ℝ} (later : t ∈ Icc time horizon) (contact : 0 ≤ guard h t i) :
    reserve c i ≤ ω (t - time) := by
  linarith only [contact, growth t later, isolation.companion c h member time inCell antecedent i different]

namespace IsolationControls

private noncomputable def tiedGuard (t : ℝ) (_ : Bool) : ℝ := t - 1 / 2
private noncomputable def stored (t : ℝ) : ℝ := t - 2 / 5

/-- The restricted direct companion check passes with the exact antecedent error. At
the physical first event both labels contact and the stored guard equals the error. -/
theorem restrictedAntecedent_tie :
    (∀ t, |tiedGuard t true - stored t| = 1 / 10) ∧
    (∀ t, stored t ≤ 0 → tiedGuard t false ≤ -(1 / 10)) ∧
    FirstContact tiedGuard 0 (1 / 2) ∧ contactLabels tiedGuard (1 / 2) = univ ∧
    stored (1 / 2) = 1 / 10 ∧
    ¬ (∀ t, stored t ≤ 1 / 10 → tiedGuard t false ≤ -(1 / 10)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [show tiedGuard t true - stored t = -(1 / 10) by unfold tiedGuard stored; ring, abs_neg]
    norm_num
  · intro t ht
    unfold tiedGuard stored at *
    linarith
  · refine ⟨by norm_num, ⟨true, by norm_num [contactLabels, tiedGuard]⟩, ?_⟩
    exact fun t within _ => sub_neg.mpr within.2
  · ext i
    simp [contactLabels, tiedGuard]
  · norm_num [stored]
  · intro expanded
    have rejected := expanded (1 / 2) (by norm_num [stored])
    norm_num [tiedGuard] at rejected

end IsolationControls
end Navier.Endpoint.JointGuard
