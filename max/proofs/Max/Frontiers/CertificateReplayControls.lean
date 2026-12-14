import Max.Frontiers.CertificateReplayDense
import Max.Frontiers.CertificateReplayFeedback

/-! Exact controls for the scale-4512 dense replay and the scale-96 singular feedback replay. -/

namespace Max.CertificateReplayControls

open Aeneas Aeneas.Std Result
open MaxCertificateReplaySource.certificate_replay
open CertificateReplayDense CertificateReplayFeedback

set_option autoImplicit false

private def two {α : Type} (a b : α) : Slice α := ⟨[a, b], by simp only [Usize.max]; scalar_tac⟩
private def four {α : Type} (a b c d : α) : Slice α :=
  ⟨[a, b, c, d], by simp only [Usize.max]; scalar_tac⟩

private def operator := four 4512#i32 1692#i32 0#i32 4512#i32
private def mass := four 9024#i32 4512#i32 4512#i32 9024#i32

private def inverse : InverseDefect where
  preconditioner := four 4512#i32 0#i32 0#i32 3384#i32
  mass_floor := 4512#u32
  mass_slack := ⟨four 4512#i32 4512#i32 0#i32 4512#i32, two 4512#u32 0#u32⟩
  defect := ⟨four 0#i32 (-1692)#i32 0#i32 1128#i32, four 0#i32 (-2256)#i32 0#i32 564#i32,
    ⟨four 4512#i32 2256#i32 0#i32 4512#i32, two 2256#u32 705#u32⟩, 2256#u32⟩
  inverse := ⟨four 9024#i32 4512#i32 3384#i32 6768#i32, four 21432#i32 15792#i32 15792#i32 18048#i32,
    ⟨four 4512#i32 (-768)#i32 0#i32 4512#i32, two 26508#u32 37584#u32⟩, 13536#u32⟩
  margin := 752#u32

private def badMargin : InverseDefect := {inverse with margin := 753#u32}
private def badImage : InverseDefect :=
  {inverse with defect := {inverse.defect with mass_image := four 0#i32 (-2256)#i32 0#i32 0#i32}}
private def badGram : InverseDefect :=
  {inverse with inverse := {inverse.inverse with slack :=
    {inverse.inverse.slack with weights := two 26508#u32 37585#u32}}}

private theorem entries_two {p : Nat → Nat → Prop} (h : ∀ i j : Fin 2, p i.val j.val) :
    entries 2 p := fun i hi j hj => h ⟨i, hi⟩ ⟨j, hj⟩

private theorem dense_equations : WitnessEquations 2 4512 operator mass inverse := by
  constructor
  all_goals first | decide +kernel | apply entries_two
  all_goals first | unfold productEntry | unfold massEntry | unfold normEntry
  all_goals decide +kernel

private theorem margin_fails : ¬ WitnessEquations 2 4512 operator mass badMargin := by
  intro h
  exact (by decide +kernel : ¬ ((badMargin.margin.val : Int) * badMargin.inverse.limit.val ≤
    (4512 - badMargin.defect.limit.val) * 4512)) h.threshold

private theorem image_fails : ¬ WitnessEquations 2 4512 operator mass badImage := by
  intro h
  have entry := h.defectImage 1 (by decide) 1 (by decide)
  exact (by unfold productEntry; decide +kernel : ¬ productEntry 2 4512 mass badImage.defect.map
    badImage.defect.mass_image false 1 1) entry

private theorem gram_fails : ¬ WitnessEquations 2 4512 operator mass badGram := by
  intro h
  have entry := h.inverseNorm 1 (by decide) 1 (by decide)
  exact (by unfold normEntry; decide +kernel : ¬ normEntry 2 4512 mass badGram.inverse 1 1) entry

private theorem dense_shape : inverseShape 2 operator mass inverse := by
  repeat' constructor

private abbrev runDense (w : InverseDefect) := check_inverse_defect 2#usize 4512#u32 operator mass w

open scoped Classical in
private theorem dense_run (w : InverseDefect) (shape : inverseShape 2 operator mass w) :
    runDense w = ok (if WitnessEquations 2 4512 operator mass w then .Ok () else .Err .InvalidWitness) := by
  have spec := check_inverse_defect_spec 2#usize 4512#u32 operator mass w
  change runDense w = ok (if (2 : Nat) = 0 ∨ 64 < 2 then .Err .Width else if (4512 : Nat) = 0
    then .Err .InvalidWitness else if ¬ inverseShape 2 operator mass w then .Err .Shape
    else if WitnessEquations 2 4512 operator mass w then .Ok () else .Err .InvalidWitness) at spec
  simpa [shape] using spec

/-- The cleared (0,1) entries for `RA` and `RM` differ from those of `AR` and `MR`. -/
theorem dense_product_order :
    (product 2 inverse.preconditioner operator 0 1, product 2 operator inverse.preconditioner 0 1) =
      (7634304, 5725728) ∧
    (product 2 inverse.preconditioner mass 0 1, product 2 mass inverse.preconditioner 0 1) =
      (20358144, 15268608) := by decide +kernel

/-- The nonsymmetric operator and noncommuting preconditioner meet the scalar margin
threshold at equality. -/
theorem dense_at_threshold :
    (inverse.margin.val : Int) * inverse.inverse.limit.val = (4512 - inverse.defect.limit.val) * 4512 ∧
      runDense inverse = ok (.Ok ()) := by
  refine ⟨by decide +kernel, ?_⟩
  rw [dense_run inverse dense_shape, if_pos dense_equations]

/-- Increasing the margin, corrupting the mass image, and changing a Gram weight each
reject the witness. Every mutation preserves the slice dimensions. -/
theorem dense_mutations_rejected :
    runDense badMargin = ok (.Err .InvalidWitness) ∧ runDense badImage = ok (.Err .InvalidWitness) ∧
      runDense badGram = ok (.Err .InvalidWitness) := by
  rw [dense_run badMargin dense_shape, dense_run badImage dense_shape, dense_run badGram dense_shape,
    if_neg margin_fails, if_neg image_fails, if_neg gram_fails]
  exact ⟨rfl, rfl, rfl⟩

private def feedback := four 96#i32 (-96)#i32 0#i32 0#i32
private def target := two 144#i32 (-144)#i32
private def load := two 64#i32 0#i32
private def badLoad := two 64#i32 1#i32
private def badTarget := two 144#i32 144#i32
private def witness (reported : I32) (tolerance : U32) : FeedbackWitness :=
  ⟨two 112#i32 48#i32, two 144#i32 (-192)#i32, reported, tolerance⟩

private theorem identities : FeedbackIdentities 2 96 feedback target load (witness 84#i32 12#u32) := by
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> constructor
  all_goals first | unfold CompatibleRow | unfold FactorColumn
  all_goals decide +kernel

private theorem bad_load :
    ¬ FeedbackIdentities 2 96 feedback target badLoad (witness 84#i32 11#u32) := by
  intro h
  exact (by unfold CompatibleRow; decide +kernel :
    ¬ CompatibleRow 2 96 feedback badLoad (witness 84#i32 11#u32) 1) (h 1 (by decide)).1

private theorem bad_target :
    ¬ FeedbackIdentities 2 96 feedback badTarget load (witness 84#i32 11#u32) := by
  intro h
  exact (by unfold FactorColumn; decide +kernel :
    ¬ FactorColumn 2 96 feedback badTarget (witness 84#i32 11#u32) 1) (h 1 (by decide)).2

private abbrev runFeedback (target load : Slice I32) (reported : I32) (tolerance : U32) :=
  check_feedback_target 2#usize 96#u32 feedback target load (-24)#i32 (witness reported tolerance)

private theorem feedback_run (t b : Slice I32) (reported : I32) (tol : U32)
    (ht : t.length = 2) (hb : b.length = 2) :
    runFeedback t b reported tol =
      ok (exactVerdict 2 96 feedback t b (-24)#i32 (witness reported tol)) :=
  check_feedback_target_spec _ _ _ _ _ _ _ (by decide) (by decide) (by decide) ⟨rfl, ht, hb, rfl, rfl⟩

/-- The singular compatible load meets the inclusive upper tolerance endpoint. -/
theorem singular_feedback_accepted : runFeedback target load 84#i32 12#u32 = ok (.Ok ()) := by
  have within : WithinTolerance 2 96 load (-24)#i32 (witness 84#i32 12#u32) := by
    unfold WithinTolerance
    decide +kernel
  rw [feedback_run _ _ _ _ rfl rfl]
  simp [exactVerdict, identities, within]

/-- Narrowing tolerance excludes reports on either side of the exact value. -/
theorem singular_feedback_tolerance :
    runFeedback target load 84#i32 11#u32 = ok (.Err .OutsideTolerance) ∧
    runFeedback target load 60#i32 11#u32 = ok (.Err .OutsideTolerance) := by
  have upper : ¬ WithinTolerance 2 96 load (-24)#i32 (witness 84#i32 11#u32) := by
    unfold WithinTolerance
    decide +kernel
  have lower : ¬ WithinTolerance 2 96 load (-24)#i32 (witness 60#i32 11#u32) := by
    unfold WithinTolerance
    decide +kernel
  have idUpper : FeedbackIdentities 2 96 feedback target load (witness 84#i32 11#u32) := identities
  have idLower : FeedbackIdentities 2 96 feedback target load (witness 60#i32 11#u32) := identities
  rw [feedback_run _ _ _ _ rfl rfl, feedback_run _ _ _ _ rfl rfl]
  simp [exactVerdict, idUpper, idLower, upper, lower]

/-- An incompatible load and a factor for the wrong target both fail before tolerance. -/
theorem singular_feedback_invalid :
    runFeedback target badLoad 84#i32 11#u32 = ok (.Err .InvalidWitness) ∧
    runFeedback badTarget load 84#i32 11#u32 = ok (.Err .InvalidWitness) := by
  rw [feedback_run _ _ _ _ rfl rfl, feedback_run _ _ _ _ rfl rfl]
  simp [exactVerdict, bad_load, bad_target]

open CertificateReplayArithmetic

/-- At width 64, repeated minimum signed words and maximum unsigned weights
produce the largest attainable weighted prefix. -/
theorem maximum_weighted_prefix :
    let l : Span := ⟨⟨[(-2147483648)#i32], by simp only [Usize.max]; scalar_tac⟩, 0#usize, 0#usize⟩
    let w : Slice U32 := ⟨List.replicate 64 4294967295#u32,
      by simp only [Usize.max, List.length_replicate]; scalar_tac⟩
    ∃ o : I128, dot l l (some w) 64#usize = ok o ∧ o.val = 2 ^ 100 - 2 ^ 68 := by
  intro l w
  have valid (i : Nat) (_ : i < 64) : 0 + i * 0 < 1 := by simp
  obtain ⟨o, run, value, _⟩ := dot_spec l l (some w) 64#usize (by decide) valid valid
    (by change 64 ≤ (List.replicate 64 (4294967295#u32 : U32)).length; simp)
  exact ⟨o, run, value.trans (by decide +kernel)⟩

/-- info: 'Max.CertificateReplayControls.dense_product_order' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dense_product_order

/-- info: 'Max.CertificateReplayControls.dense_at_threshold' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dense_at_threshold

/-- info: 'Max.CertificateReplayControls.dense_mutations_rejected' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dense_mutations_rejected

/-- info: 'Max.CertificateReplayControls.singular_feedback_accepted' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms singular_feedback_accepted

/-- info: 'Max.CertificateReplayControls.singular_feedback_tolerance' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms singular_feedback_tolerance

/-- info: 'Max.CertificateReplayControls.singular_feedback_invalid' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms singular_feedback_invalid

/-- info: 'Max.CertificateReplayControls.maximum_weighted_prefix' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms maximum_weighted_prefix

end Max.CertificateReplayControls
