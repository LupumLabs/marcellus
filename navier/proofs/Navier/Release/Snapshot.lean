import Navier.AuditedSource.Funs
import Navier.Adapter

/-! Snapshot words come from the actual checked conversion loop and visible prefixes. -/

open Aeneas Aeneas.Std Result WP
open NavierAuditedSource NavierAuditedSource.hybrid.audit
open Navier.SourceProofs.Adapter (words Copied copied_prefix)

namespace Navier.SourceProofs.AuditedRelease

/-- Equality checks the generated loop, including both reads and both writes. -/
theorem conversion_shared : Snapshot.capture_loop = NavierSource.inventory.InventoryPolicy.check_loop := rfl

def inputWords (source candidate : Slice F64) (length : F64) (particle : hybrid.Particle) :
    reference.release.audit.Words :=
  ⟨words source, words candidate, length.bits, particle.position.bits, particle.salt_amount.bits⟩

def Captured (source candidate : Slice F64) (length : F64) (particle : hybrid.Particle)
    (snapshot : Snapshot) : Prop :=
  snapshot.cells = Slice.len source ∧
  Copied source snapshot.source source.val.length ∧
  Copied candidate snapshot.candidate source.val.length ∧
  snapshot.length = length.bits ∧ snapshot.position = particle.position.bits ∧
  snapshot.stock = particle.salt_amount.bits

theorem capture_admitted (source candidate : Slice F64) (length : F64) (particle : hybrid.Particle)
    (lower : 3 ≤ source.val.length) (upper : source.val.length ≤ 64)
    (shape : candidate.val.length = source.val.length) :
    ∃ snapshot, Snapshot.capture source candidate length (some particle) = ok (.Ok snapshot) ∧
      Captured source candidate length particle snapshot := by
  obtain ⟨⟨left, right⟩, converted, left_words, right_words⟩ := spec_imp_exists
    (Adapter.conversion_spec (Slice.len source) source candidate rfl shape upper)
  have lo : ¬Slice.len source < 3#usize := by scalar_tac
  have hi : ¬Slice.len source > 64#usize := by scalar_tac
  have same : Slice.len candidate = Slice.len source := by scalar_tac
  refine ⟨⟨left, right, Slice.len source, length.bits, particle.position.bits,
    particle.salt_amount.bits⟩, ?_, rfl, left_words, right_words, rfl, rfl, rfl⟩
  simp! only [Snapshot.capture, lo, hi, same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits, bind_tc_ok,
    conversion_shared, converted]

theorem capture_dimension (source candidate : Slice F64) (length : F64)
    (particle : Option hybrid.Particle) (invalid : source.val.length < 3 ∨ 64 < source.val.length) :
    Snapshot.capture source candidate length particle =
      ok (.Err (.Audit (.Dimension (Slice.len source)))) := by
  rcases invalid with lower | upper
  · have small : Slice.len source < 3#usize := by scalar_tac
    simp [Snapshot.capture, small, core.convert.IntoFrom.into,
      AuditedReleaseError.Insts.CoreConvertFromAuditError.from]
  · have large : Slice.len source > 64#usize := by scalar_tac
    have small : ¬Slice.len source < 3#usize := by scalar_tac
    simp [Snapshot.capture, small, large, core.convert.IntoFrom.into,
      AuditedReleaseError.Insts.CoreConvertFromAuditError.from]

theorem capture_shape (source candidate : Slice F64) (length : F64)
    (particle : Option hybrid.Particle) (lower : 3 ≤ source.val.length)
    (upper : source.val.length ≤ 64) (shape : candidate.val.length ≠ source.val.length) :
    Snapshot.capture source candidate length particle =
      ok (.Err (.Audit (.Shape (Slice.len source) (Slice.len candidate)))) := by
  have lo : ¬Slice.len source < 3#usize := by scalar_tac
  have hi : ¬Slice.len source > 64#usize := by scalar_tac
  have different : Slice.len candidate ≠ Slice.len source := by scalar_tac
  simp [Snapshot.capture, lo, hi, different, core.convert.IntoFrom.into,
    AuditedReleaseError.Insts.CoreConvertFromAuditError.from]

theorem capture_missing (source candidate : Slice F64) (length : F64)
    (lower : 3 ≤ source.val.length) (upper : source.val.length ≤ 64)
    (shape : candidate.val.length = source.val.length) :
    Snapshot.capture source candidate length none = ok (.Err (.Preparation .NoParticle)) := by
  have lo : ¬Slice.len source < 3#usize := by scalar_tac
  have hi : ¬Slice.len source > 64#usize := by scalar_tac
  have same : Slice.len candidate = Slice.len source := by scalar_tac
  simp [Snapshot.capture, lo, hi, same, core.convert.IntoFrom.into,
    AuditedReleaseError.Insts.CoreConvertFromHybridError.from]

theorem captured_words (source candidate : Slice F64) (length : F64) (particle : hybrid.Particle)
    (snapshot : Snapshot) (upper : source.val.length ≤ 64)
    (shape : candidate.val.length = source.val.length)
    (captured : Captured source candidate length particle snapshot) :
    Snapshot.words snapshot = ok (inputWords source candidate length particle) := by
  rcases captured with ⟨cells, left, right, domain, position, stock⟩
  have left_prefix := copied_prefix source snapshot.source (Slice.len source) rfl upper left
  have right_prefix := copied_prefix candidate snapshot.candidate (Slice.len source) shape upper right
  simp only [Snapshot.words, cells, left_prefix, right_prefix, bind_tc_ok,
    domain, position, stock, inputWords]

theorem capture_returned (source candidate : Slice F64) (length : F64)
    (particle : Option hybrid.Particle) (snapshot : Snapshot)
    (actual : Snapshot.capture source candidate length particle = ok (.Ok snapshot)) :
    3 ≤ source.val.length ∧ source.val.length ≤ 64 ∧
    candidate.val.length = source.val.length ∧
    ∃ retained, particle = some retained ∧ Captured source candidate length retained snapshot ∧
      Snapshot.words snapshot = ok (inputWords source candidate length retained) := by
  have bounds : 3 ≤ source.val.length ∧ source.val.length ≤ 64 := by
    by_contra invalid
    have refusal := capture_dimension source candidate length particle (by omega)
    rw [refusal] at actual
    cases actual
  have shape : candidate.val.length = source.val.length := by
    by_contra different
    rw [capture_shape source candidate length particle bounds.1 bounds.2 different] at actual
    cases actual
  refine ⟨bounds.1, bounds.2, shape, ?_⟩
  cases particle with
  | none =>
    rw [capture_missing source candidate length bounds.1 bounds.2 shape] at actual
    cases actual
  | some particle =>
    obtain ⟨captured, call, content⟩ := capture_admitted source candidate length particle bounds.1 bounds.2 shape
    rw [call] at actual
    cases actual
    exact ⟨particle, rfl, content, captured_words source candidate length particle snapshot bounds.2 shape content⟩

end Navier.SourceProofs.AuditedRelease

/-- info: 'Navier.SourceProofs.AuditedRelease.conversion_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.conversion_shared

/-- info: 'Navier.SourceProofs.AuditedRelease.inputWords' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.inputWords

/-- info: 'Navier.SourceProofs.AuditedRelease.Captured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.Captured

/-- info: 'Navier.SourceProofs.AuditedRelease.capture_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.capture_admitted

/-- info: 'Navier.SourceProofs.AuditedRelease.capture_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.capture_dimension

/-- info: 'Navier.SourceProofs.AuditedRelease.capture_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.capture_shape

/-- info: 'Navier.SourceProofs.AuditedRelease.capture_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.capture_missing

/-- info: 'Navier.SourceProofs.AuditedRelease.captured_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.captured_words

/-- info: 'Navier.SourceProofs.AuditedRelease.capture_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.AuditedRelease.capture_returned
