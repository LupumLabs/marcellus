import Navier.Stokes3Analytic.FiniteAmplitude.EndpointDecision
import Navier.Stokes3Analytic.FiniteAmplitude.EndpointSource.Funs

/-! The actual extracted Rust decision implements the dimensionless endpoint check. -/

namespace Navier.Stokes3Analytic.FiniteAmplitude.EndpointAeneas

open Aeneas Aeneas.Std Result WP NavierFiniteAmplitudeGainSource

theorem check_matches (lower error : Std.U32) (target : Std.U64) :
    check_finite_amplitude_gain lower error target =
      ok (EndpointUnits.accepts ⟨lower.val, error.val, target.val⟩) := by
  by_cases horder : lower ≤ error
  · have hnat := (UScalar.le_equiv lower error).mp horder
    have hfalse : Nat.blt error.val lower.val = false := by
      rw [Bool.eq_false_iff]
      intro htrue
      exact (not_lt_of_ge hnat) (by simpa only [Nat.blt_eq] using htrue)
    simp only [check_finite_amplitude_gain, if_pos horder, EndpointUnits.accepts,
      hfalse, Bool.false_and]
  · have hnat : error.val < lower.val := by simpa only [UScalar.le_equiv, not_le] using horder
    have horderBool : Nat.blt error.val lower.val = true := by simpa only [Nat.blt_eq] using hnat
    obtain ⟨delta, hsub, hdelta, _⟩ :=
      spec_imp_exists (Std.U32.sub_spec (x := lower) (y := error) hnat.le)
    let wide := UScalar.cast .U64 delta
    have hwide : wide.val = delta.val := U32.cast_U64_val_eq delta
    have hcapacity : wide.val * wide.val ≤ U64.max := by
      have hbound : delta.val ≤ 4294967295 := by scalar_tac
      rw [hwide, U64.max_eq]
      exact (Nat.mul_le_mul hbound hbound).trans (by decide +kernel)
    obtain ⟨energy, hprod, henergy⟩ :=
      spec_imp_exists (Std.U64.mul_spec (x := wide) (y := wide) hcapacity)
    have hcall : UScalar.cast .U64 delta * UScalar.cast .U64 delta = ok energy := hprod
    have hcompare : decide (target < energy) =
        Nat.blt target.val ((lower.val - error.val) * (lower.val - error.val)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, UScalar.lt_equiv, Nat.blt_eq, henergy, hwide, hdelta]
    change check_finite_amplitude_gain lower error target =
      ok (Nat.blt error.val lower.val &&
        Nat.blt target.val ((lower.val - error.val) * (lower.val - error.val)))
    simp only [check_finite_amplitude_gain, if_neg horder, hsub, bind_tc_ok, lift,
      hcall, hcompare, horderBool, Bool.true_and, gt_iff_lt]

theorem endpoint_check :
    check_finite_amplitude_gain 1353121126#u32 6957771#u32 1812150000000000000#u64 = ok true := by
  rw [check_matches]
  exact congrArg ok endpointCertificate_accepts

theorem rejects_equality_and_nonpositive_slack :
    check_finite_amplitude_gain 1353121126#u32 6957771#u32 1812155778344856025#u64 = ok false ∧
    check_finite_amplitude_gain 100000000#u32 2000000000#u32 0#u64 = ok false ∧
    check_finite_amplitude_gain 4294967295#u32 4294967295#u32 0#u64 = ok false := by
  simp only [check_matches]
  exact ⟨rfl, rfl, rfl⟩

theorem maximum_slack :
    check_finite_amplitude_gain 4294967295#u32 0#u32 18446744065119617024#u64 = ok true ∧
    check_finite_amplitude_gain 4294967295#u32 0#u32 18446744065119617025#u64 = ok false := by
  simp only [check_matches]
  exact ⟨rfl, rfl⟩

end Navier.Stokes3Analytic.FiniteAmplitude.EndpointAeneas

/-- info: 'Navier.Stokes3Analytic.FiniteAmplitude.EndpointAeneas.check_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.FiniteAmplitude.EndpointAeneas.check_matches

/-- info: 'Navier.Stokes3Analytic.FiniteAmplitude.EndpointAeneas.endpoint_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.FiniteAmplitude.EndpointAeneas.endpoint_check
