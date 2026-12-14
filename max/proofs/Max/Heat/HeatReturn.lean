import Max.Heat.HeatFace

/-! The certificate exports the captured bounds and subtracts the exact steady
heat from the measured binary64 heat word with outward rounding. -/

namespace Max.HeatReturn

open Aeneas Aeneas.Std Result Max.CompactBinary64 Max.RootOrder
open MaxHeatEnclosureSource MaxHeatEnclosureSource.heat.enclosure
open Max.EnclosureArithmetic Max.HeatWord Max.HeatFold Max.HeatFace

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
  core.convert.FromSame bind_tc_ok

def watts (interval : heat.WattInterval) : Bounds := ⟨interval.lower, interval.upper⟩

structure Returned (certificate : heat.HeatCertificate) (replay : Bounds) (gap reported : U64)
    (H : ℝ) : Prop where
  replayHeat : watts certificate.replay_heat = replay
  gapUpper : certificate.gap_upper = gap
  reportedHeat : certificate.reported_heat = reported
  steadyHeat : Contains (watts certificate.steady_heat) H
  reportedError : Contains (watts certificate.reported_error) (wordValue reported - H)

theorem finish_certificate_sound {available : Allocation} {replay steady : Bounds}
    {gap reported : U64} {H : ℝ} {certificate : heat.HeatCertificate}
    (steadyInside : Contains steady H)
    (ran : finish_certificate available replay steady gap reported = ok (.Ok certificate)) :
    Returned certificate replay gap reported H := by
  simp only [finish_certificate, lift, bind_tc_ok] at ran
  let lowerWords := (Array.make 2#usize [reported, steady.upper ^^^ 9223372036854775808#u64]).to_slice
  let upperWords := (Array.make 2#usize [reported, steady.lower ^^^ 9223372036854775808#u64]).to_slice
  change (do let r ← add_bounds available lowerWords none; _) = _ at ran
  cases lower : add_bounds available lowerWords none <;> simp [lower] at ran
  rename_i lowerResult
  cases lowerOk : lowerResult <;> simp [lowerOk, lift] at ran
  rename_i lo
  change (do let r ← add_bounds available upperWords none; _) = _ at ran
  cases upper : add_bounds available upperWords none <;> simp [upper] at ran
  rename_i upperResult
  cases upperOk : upperResult <;> simp [upperOk, Bounds.watts, lift] at ran
  rename_i hi
  subst certificate
  have lowerBound : Contains lo (wordValue reported - wordValue steady.upper) := by
    simpa only [lowerWords, sum_pair, value_opposite, sub_eq_add_neg] using
      add_bounds_sound (lower.trans (congrArg ok lowerOk))
  have upperBound : Contains hi (wordValue reported - wordValue steady.lower) := by
    simpa only [upperWords, sum_pair, value_opposite, sub_eq_add_neg] using
      add_bounds_sound (upper.trans (congrArg ok upperOk))
  cases replay
  cases steady
  exact ⟨rfl, rfl, rfl, steadyInside,
    ⟨lowerBound.lowerFinite, upperBound.upperFinite,
      lowerBound.lower_le.trans (sub_le_sub_left steadyInside.le_upper _),
      (sub_le_sub_left steadyInside.lower_le _).trans upperBound.le_upper⟩⟩

theorem finish_zero_port_certificate_sound {available : Allocation} {replay : Bounds}
    {gap reported : U64} {H : ℝ} {certificate : heat.HeatCertificate}
    (upperFinite : FiniteWord replay.upper)
    (steadyLower : max 0 (wordValue replay.lower - wordValue gap) ≤ H)
    (steadyUpper : H ≤ wordValue replay.upper)
    (ran : finish_zero_port_certificate available replay gap reported = ok (.Ok certificate)) :
    Returned certificate replay gap reported H := by
  simp only [finish_zero_port_certificate, lift, bind_tc_ok] at ran
  let lowerWords := (Array.make 2#usize [replay.lower, gap ^^^ 9223372036854775808#u64]).to_slice
  change (do let r ← add_bounds available lowerWords none; _) = _ at ran
  cases lower : add_bounds available lowerWords none <;> simp [lower] at ran
  rename_i lowerResult
  cases lowerOk : lowerResult <;> simp [lowerOk, binary64.max] at ran
  rename_i lo
  have lowerBound : Contains lo (wordValue replay.lower - wordValue gap) := by
    simpa only [lowerWords, sum_pair, value_opposite, sub_eq_add_neg] using
      add_bounds_sound (lower.trans (congrArg ok lowerOk))
  apply finish_certificate_sound _ ran
  refine ⟨max_finite lowerBound.lowerFinite zero_finite, upperFinite, ?_, steadyUpper⟩
  rw [max_value, value_zero, max_comm]
  exact (max_le_max_left _ lowerBound.lower_le).trans steadyLower

end Max.HeatReturn
