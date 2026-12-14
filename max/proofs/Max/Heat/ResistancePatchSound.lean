import Max.Heat.ResistancePatchVerifyTotal

/-! End-to-end soundness on the original stored circuit. -/

namespace Max.ResistancePatchSound

open Aeneas Aeneas.Std Result
open MaxResistancePatchSource.resistance_patch
open ResistancePatchAdmission ResistancePatchCircuit ResistancePatchCoupled
open Max.CompactBinary64 (FiniteWord valueUnits)

set_option autoImplicit false

abbrev OriginalAdmission (original : MaxResistancePatchSource.circuit.Circuit)
    (p : PreparedResistancePatch) : Prop :=
  Admitted p (alloc.vec.Vec.len original.volumes) original.electrodes
    (alloc.vec.Vec.deref original.conductance)

/-- The original face order, stored conductances and cell and electrode counts supply admission. -/
theorem admit_original_sound (original : MaxResistancePatchSource.circuit.Circuit)
    (load : ResistanceReplayLoad) (units : ResistanceUnitResponses) (scratch final : Slice I128)
    (p : PreparedResistancePatch) (run : admit_original original load units scratch = ok (.Ok p, final)) :
    p = ⟨alloc.vec.Vec.deref original.faces, load, units⟩ ∧ OriginalAdmission original p := by
  simp only [admit_original, MaxResistancePatchSource.circuit.Circuit.impl.faces,
    MaxResistancePatchSource.circuit.Circuit.electrode_count, bind_tc_ok] at run
  exact admit_sound run

/-- A rejected input shape or scale takes precedence over any scratch allocation outcome. -/
theorem prepare_preflight_refused (original : MaxResistancePatchSource.circuit.Circuit)
    (allocation : core.result.Result (alloc.vec.Vec I128) MaxResistancePatchSource.error.Error)
    (load : ResistanceReplayLoad) (units : ResistanceUnitResponses) (error : ResistancePatchError)
    (refused : kernel.preflight (alloc.vec.Vec.len original.faces) (alloc.vec.Vec.len original.volumes)
      original.electrodes load units = ok (.Err error)) :
    MaxResistancePatchSource.circuit.Circuit.prepare_resistance_patch allocation original load units =
      ok (.Err error) := by
  simp [MaxResistancePatchSource.circuit.Circuit.prepare_resistance_patch, refused]

/-- The actual public constructor yields the original binding after scratch allocation. -/
theorem prepare_sound (original : MaxResistancePatchSource.circuit.Circuit)
    (allocation : core.result.Result (alloc.vec.Vec I128) MaxResistancePatchSource.error.Error)
    (load : ResistanceReplayLoad) (units : ResistanceUnitResponses) (p : PreparedResistancePatch)
    (run : MaxResistancePatchSource.circuit.Circuit.prepare_resistance_patch allocation original load units =
      ok (.Ok p)) :
    p = ⟨alloc.vec.Vec.deref original.faces, load, units⟩ ∧ OriginalAdmission original p := by
  unfold MaxResistancePatchSource.circuit.Circuit.prepare_resistance_patch at run
  cases preflight : kernel.preflight (alloc.vec.Vec.len original.faces)
      (alloc.vec.Vec.len original.volumes) original.electrodes load units with
  | fail _ => simp [preflight] at run
  | div => simp [preflight] at run
  | ok status =>
    cases status with
    | Err _ => simp [preflight] at run
    | Ok supplied =>
      cases supplied
      cases allocation with
      | Err _ => simp [preflight] at run
      | Ok rows =>
        simp only [preflight, bind_tc_ok, lift] at run
        let scratch := (alloc.vec.Vec.deref_mut rows).1
        change (do
          let (prepared, _) ← admit_original original load units scratch
          ok prepared) = ok (.Ok p) at run
        cases step : admit_original original load units scratch with
        | fail _ => simp [step] at run
        | div => simp [step] at run
        | ok pair =>
          obtain ⟨prepared, final⟩ := pair
          simp [step] at run
          exact admit_original_sound original load units scratch final p (run ▸ step)

/-- Every original conductance represents the exact positive rational used in the old replay. -/
theorem original_conductance {original : MaxResistancePatchSource.circuit.Circuit}
    {p : PreparedResistancePatch} (h : OriginalAdmission original p) (f : Fin p.faces.length) :
    ∃ inside : f.val < original.conductance.val.length,
      let word := original.conductance.val[f.val]'inside
      FiniteWord word ∧ (circuit h).conductance f = (valueUnits word : ℚ) / 2 ^ 1074 := by
  have shape := h.bits_shape
  change original.conductance.val.length = p.faces.length at shape
  have inside : f.val < original.conductance.val.length := by rw [shape]; exact f.isLt
  obtain ⟨finite, eq⟩ := ResistancePatchConductance.matches_sound _ _ _ (h.matched f)
  have word : u64At (alloc.vec.Vec.deref original.conductance) f.val =
      original.conductance.val[f.val]'inside := by
    simp [u64At, alloc.vec.Vec.deref, List.getElem?_eq_getElem inside]
  rw [word] at finite eq
  exact ⟨inside, finite, by
    simpa only [circuit, conductanceScale, Int.cast_pow, Int.cast_ofNat] using eq.symm⟩

/-- Successful admission and coupled verification return the exact edited steady replay.
Every in-range public read returns its original coordinate with a positive denominator. -/
theorem acceptance_sound (original : MaxResistancePatchSource.circuit.Circuit)
    (allocation : core.result.Result (alloc.vec.Vec I128) MaxResistancePatchSource.error.Error)
    (load : ResistanceReplayLoad) (units : ResistanceUnitResponses)
    (p : PreparedResistancePatch) (w : ResistancePatchWitness) (v : VerifiedResistancePatch)
    (admitted : MaxResistancePatchSource.circuit.Circuit.prepare_resistance_patch
      allocation original load units = ok (.Ok p))
    (verified : p.verify w = ok (.Ok v)) :
    p = ⟨alloc.vec.Vec.deref original.faces, load, units⟩ ∧
    ∃ (h : OriginalAdmission original p) (checked : Checked h w),
      let phi := checked.patch.potential (base p) (column p) (editedCurrent w)
      let current := checked.patch.circuit.replay phi
      checked.patch.circuit.Steady phi ∧
      (∀ i, current (index h i) = editedCurrent w i) ∧
      (∀ f, 0 < checked.patch.resistanceAt f) ∧
      (∀ f, ∃ inside : f.val < original.conductance.val.length,
        let word := original.conductance.val[f.val]'inside
        FiniteWord word ∧ (circuit h).conductance f = (valueUnits word : ℚ) / 2 ^ 1074) ∧
      (∀ (face : Usize) (inside : face.val < p.faces.length), ∃ out,
        v.current face = ok (.Ok out) ∧ 0 < out.denominator.val ∧
        value out = current ⟨face.val, inside⟩) ∧
      (∀ (cell : Usize) (inside : cell.val < (alloc.vec.Vec.len original.volumes).val), ∃ out,
        v.potential cell = ok (.Ok out) ∧ 0 < out.denominator.val ∧ value out = phi ⟨cell.val, inside⟩) := by
  obtain ⟨binding, old⟩ := prepare_sound original allocation load units p admitted
  obtain ⟨rfl, checked, steady, _, edited⟩ := verify_sound old w v verified
  exact ⟨binding, old, checked, steady, edited, checked.patch.resistanceAt_pos, original_conductance old,
    ResistancePatchReadout.current checked, ResistancePatchReadout.potential checked⟩

end Max.ResistancePatchSound

/-- info: 'Max.ResistancePatchSound.prepare_preflight_refused' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ResistancePatchSound.prepare_preflight_refused

/-- info: 'Max.ResistancePatchSound.acceptance_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ResistancePatchSound.acceptance_sound
