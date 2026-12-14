import Max.Geometry.RotationPolygonRegistration
import Max.Geometry.RotationPolygonReplayRows
import Max.Geometry.RotationPolygonScan

/-! Composition from captured registration and verification to the physical gain. -/

namespace Max.RotationPolygonSound

open Aeneas Aeneas.Std Result
open MaxRotationPolygonSource.rotation_polygon
open NeutralQuadraticEnvelope (State Label)
open AttenuatedPolygonCertificate
open RotationPolygonRegistration RotationPolygonScan RotationPolygonReplay
open RotationPolygonWords (wordValue)

noncomputable section
set_option autoImplicit false

private def decodedRat (x : PolygonInteger) (d : words.PolygonWord) : EncodedRat :=
  ⟨integerValue x, wordValue d⟩

/-- The original vertex order and the used prefix of each decoded row. -/
def decodedCandidate (w : PolygonWitness) : Candidate where
  precision := w.precision.val
  vertices := w.vertices.val.toArray.map fun v =>
    (decodedRat v.x v.denominator, decodedRat v.y v.denominator)
  rotation := w.rotation.val.toArray.map fun r =>
    (r.terms.val.take r.term_count.val).toArray.map fun t =>
      ⟨t.vertex.val, decodedRat t.numerator r.denominator⟩

@[simp] theorem decoded_coordinates (w : PolygonWitness) :
    (decodedCandidate w).coordinates = vertexCoordinates w.vertices := by
  simp [decodedCandidate, Candidate.coordinates, vertexCoordinates,
    decodedRat, EncodedRat.value, vertexValue, rationalVertex, Function.comp_def]

structure Accepted (p : RotationResetPolygon) (r : PolygonRegistration) (l : PolygonLimits)
    (w : PolygonWitness) : Prop where
  admitted : Admitted p r l
  scans : VerifyScans p w
  vertices : ∀ v ∈ w.vertices.val, VertexWordsValid v l.coordinate_words.val
  rows : ∀ i : Fin w.rotation.length, RowWordsValid w.vertices (rowAt w.rotation i) l.weight_words.val
  geometry : ExactReplay (decodedCandidate w).coordinates r.precision.val

private theorem member_index {vertices : Slice PolygonVertex} {v : Vertex}
    (hv : v ∈ vertexCoordinates vertices) :
    ∃ i : Fin vertices.length, vertexValue (vertexAt vertices i) = v := by
  simp only [vertexCoordinates, Array.mem_map, List.mem_toArray] at hv
  obtain ⟨native, inList, decoded⟩ := hv
  obtain ⟨i, hi, same⟩ := List.mem_iff_getElem.mp inList
  exact ⟨⟨i, hi⟩, by simpa only [vertexAt, same] using decoded⟩

/-- Both public calls bind the witness and its resource profile to the registered original model. -/
theorem accepted {p : RotationResetPolygon} {r : PolygonRegistration} {l : PolygonLimits}
    {w : PolygonWitness} (registration : RotationResetPolygon.register r l = ok (.Ok p))
    (verification : RotationResetPolygon.verify p w = ok (.Ok ())) : Accepted p r l w := by
  have admission := register_sound registration
  have scans := verify_scans verification
  have vertexWords : ∀ v ∈ w.vertices.val, VertexWordsValid v l.coordinate_words.val := by
    intro v mem
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
    have h := vertex_words_valid_sound _ _ (scans.geometry.checked ⟨i, hi⟩).1
    simpa [vertexAt, eq, admission.limits_eq] using h
  let source (i : Fin w.rotation.length) : Fin w.vertices.length :=
    ⟨i.val, scans.row_count ▸ i.isLt⟩
  have rowLimit : w.rotation.length ≤ 4096 := by
    rw [scans.row_count]
    exact scans.vertex_count.2.trans (admission.limits_eq ▸ admission.profile.vertices.2)
  have rowChecks (i : Fin w.rotation.length) :
      RowWordsValid w.vertices (rowAt w.rotation i) l.weight_words.val ∧
      ExactRow (vertexCoordinates w.vertices)
        (transform (damping r.precision.val) (vertexValue (vertexAt w.vertices (source i))))
        (rowTerms w.vertices (rowAt w.rotation i)) := by
    let idx := Usize.ofNat i.val (i.isLt.le.trans (rowLimit.trans (by decide)))
    have hv : idx.val = i.val := UScalar.ofNatCore_val_eq _
    have inRows : idx.val < w.rotation.length := by rw [hv]; exact i.isLt
    have inVertices : idx.val < w.vertices.length := scans.row_count ▸ inRows
    have pos : ∀ v ∈ w.vertices.val, 0 < wordValue v.denominator :=
      fun v hv => (vertexWords v hv).denominator_pos
    have checked := check_row_sound w.vertices idx (rowAt w.rotation ⟨idx.val, inRows⟩)
      p.limits.weight_words p.damping r.precision.val inVertices pos
      admission.numerator admission.rotation_denominator (scans.rows idx inRows)
    simpa [hv, source, vertexAt, admission.limits_eq] using checked
  refine ⟨admission, scans, vertexWords, fun i => (rowChecks i).1, ?_⟩
  rw [decoded_coordinates]
  constructor
  · intro v hv
    obtain ⟨i, rfl⟩ := member_index hv
    have pos := vertexWords (vertexAt w.vertices i) (List.getElem_mem i.isLt)
    exact within_disk_sound _ pos.denominator_pos (scans.geometry.checked i).2
  · obtain ⟨i, hit⟩ := scans.geometry.anchor
    have vmem : vertexAt w.vertices i ∈ w.vertices.val := List.getElem_mem i.isLt
    have eq := is_anchor_sound _ (vertexWords _ vmem).denominator_pos hit
    simpa only [eq] using vertexValue_mem vmem
  · intro v hv
    obtain ⟨i, rfl⟩ := member_index hv
    let j : Fin w.rotation.length := ⟨i.val, scans.row_count.symm ▸ i.isLt⟩
    exact ⟨_, (rowChecks j).2⟩

/-- The admitted polygon envelope descends for every finite word in the registered actions. -/
theorem accepted_descent {p : RotationResetPolygon} {r : PolygonRegistration} {l : PolygonLimits}
    {w : PolygonWitness} (registration : RotationResetPolygon.register r l = ok (.Ok p))
    (verification : RotationResetPolygon.verify p w = ok (.Ok ()))
    (labels : List Label) (x : State) :
    registeredEnergy r (registeredRun r labels x) ≤
      envelope (decodedCandidate w) (registeredRun r labels x) ∧
    envelope (decodedCandidate w) (registeredRun r labels x) ≤ envelope (decodedCandidate w) x ∧
    envelope (decodedCandidate w) x ≤ (17 / 16) * registeredEnergy r x := by
  have h := accepted registration verification
  rw [h.admitted.run, h.admitted.energy, h.admitted.energy]
  exact exact_replay_sound h.geometry labels x

/-- The physical squared gain is exactly 17/16, attained by the single reset. -/
theorem accepted_sharp_gain {p : RotationResetPolygon} {r : PolygonRegistration} {l : PolygonLimits}
    {w : PolygonWitness} (registration : RotationResetPolygon.register r l = ok (.Ok p))
    (verification : RotationResetPolygon.verify p w = ok (.Ok ())) (g : ℝ) :
    (∀ labels x, registeredEnergy r (registeredRun r labels x) ≤ g * registeredEnergy r x) ↔
      17 / 16 ≤ g := by
  have h := accepted registration verification
  constructor
  · intro bound
    have dampingAbs : |(damping r.precision.val : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by exact_mod_cast (damping_bounds r.precision.val).1)]
      exact_mod_cast (damping_bounds r.precision.val).2
    apply (AttenuatedRotationReset.sharp_squared_gain _ dampingAbs g).mp
    intro labels x
    simpa only [h.admitted.run, h.admitted.energy] using bound labels x
  · intro gain labels x
    obtain ⟨physical, descends, comparison⟩ :=
      accepted_descent registration verification labels x
    refine physical.trans (descends.trans (comparison.trans ?_))
    apply mul_le_mul_of_nonneg_right gain
    rw [h.admitted.energy]
    unfold NeutralQuadraticEnvelope.energy
    positivity

end
end Max.RotationPolygonSound

/-- info: 'Max.RotationPolygonSound.accepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonSound.accepted

/-- info: 'Max.RotationPolygonSound.accepted_descent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonSound.accepted_descent

/-- info: 'Max.RotationPolygonSound.accepted_sharp_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RotationPolygonSound.accepted_sharp_gain
