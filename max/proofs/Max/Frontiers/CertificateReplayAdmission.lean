import Max.Frontiers.CertificateReplayArithmetic

/-! Exact dimension and denominator admission for the captured certificate replays. -/

namespace Max.CertificateReplayAdmission

open Aeneas Aeneas.Std Result WP
open MaxCertificateReplaySource.certificate_replay
open Max.CertificateReplayArithmetic

set_option autoImplicit false

theorem square_fits {width : Nat} (small : width ≤ 64) : width * width ≤ Usize.max := by
  have bound := (show 4096 ≤ UScalar.cMax .Usize by decide).trans (UScalar.cMax_le_rMax .Usize)
  have fits : 4096 ≤ Usize.max := by
    simpa [UScalar.rMax, Usize.rMax, Usize.max, Usize.numBits] using bound
  exact (Nat.mul_le_mul small small).trans fits

/-- Admission returns the original width, its exact square, and the exact positive denominator. -/
theorem admit_spec (width : Usize) (denominator : U32) (positive : 0 < width.val)
    (small : width.val ≤ 64) (denominatorPositive : 0 < denominator.val) :
    ∃ profile : Profile, admit width denominator = ok (.Ok profile) ∧ profile.width = width ∧
      profile.square.val = width.val * width.val ∧ profile.scale.val = (denominator.val : Int) := by
  obtain ⟨square, squareRun, squareVal⟩ :=
    spec_imp_exists (Usize.mul_spec (x := width) (y := width) (square_fits small))
  refine ⟨⟨width, square, UScalar.hcast .I128 denominator⟩, ?_, rfl, squareVal,
    widen_u32 denominator⟩
  have widthNe : width ≠ 0#usize := by
    rw [ne_eq, UScalar.eq_equiv]
    exact Nat.ne_of_gt positive
  have widthMax : ¬ MAX_WIDTH < width := by
    rw [UScalar.lt_equiv, MAX_WIDTH]
    exact Nat.not_lt.mpr small
  have denominatorNe : denominator ≠ 0#u32 := by
    rw [ne_eq, UScalar.eq_equiv]
    exact Nat.ne_of_gt denominatorPositive
  simp [admit, widthNe, widthMax, denominatorNe, squareRun, lift]

/-- Width takes precedence over the denominator check. -/
theorem admit_width_refused (width : Usize) (denominator : U32)
    (invalid : width.val = 0 ∨ 64 < width.val) :
    admit width denominator = ok (.Err .Width) := by
  rcases invalid with zero | large
  · have hz : width = 0#usize := UScalar.eq_of_val_eq zero
    simp [admit, hz]
  · have hn : width ≠ 0#usize := by
      rw [ne_eq, UScalar.eq_equiv]
      exact Nat.ne_of_gt (show 0 < width.val by omega)
    have hw : MAX_WIDTH < width := by
      rw [UScalar.lt_equiv, MAX_WIDTH]
      exact large
    simp [admit, hn, hw]

/-- An admitted width with a zero common denominator refuses the witness. -/
theorem admit_denominator_refused (width : Usize) (denominator : U32)
    (positive : 0 < width.val) (small : width.val ≤ 64) (zero : denominator.val = 0) :
    admit width denominator = ok (.Err .InvalidWitness) := by
  have hn : width ≠ 0#usize := by
    rw [ne_eq, UScalar.eq_equiv]
    exact Nat.ne_of_gt positive
  have hw : ¬ MAX_WIDTH < width := by
    rw [UScalar.lt_equiv, MAX_WIDTH]
    exact Nat.not_lt.mpr small
  have hz : denominator = 0#u32 := UScalar.eq_of_val_eq zero
  simp [admit, hn, hw, hz]

end Max.CertificateReplayAdmission

/-- info: 'Max.CertificateReplayAdmission.admit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CertificateReplayAdmission.admit_spec

/-- info: 'Max.CertificateReplayAdmission.admit_width_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CertificateReplayAdmission.admit_width_refused

/-- info: 'Max.CertificateReplayAdmission.admit_denominator_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CertificateReplayAdmission.admit_denominator_refused
