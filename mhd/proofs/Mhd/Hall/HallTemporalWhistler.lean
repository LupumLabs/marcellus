import Mhd.Hall.HallTemporalCertificate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A zero-residual midpoint step with nonzero whistler phase error

The four-site mode from `examples/hall_temporal.rs` is closed under the
native Hall rate. Its two transverse amplitudes rotate at unit speed for a
unit axial field. A duration-two midpoint step rotates through a quarter
turn while the semidiscrete equation rotates through two radians.
-/

namespace Mhd.HallTemporalWhistler

open HallMidpoint NativeHallGuide
open HallAdjoint (dot hallCross)
open HallAdjoint.Periodic (Field pair)

noncomputable section

/-- The singleton transverse axes have identity wraps. -/
def grid : Grid (Fin 4) where
  wraps := ⟨1, 1, finRotate 4, Commute.one_left _, Commute.one_left _, Commute.one_left _⟩
  spacing := (1, 1, 1)
  spacing_pos := by norm_num

/-- Successive sites advance the transverse components by a quarter turn. -/
def wave (u v b : ℝ) : Density (Fin 4) :=
  ![(u, v, b), (-v, u, b), (-u, -v, b), (v, -u, b)]

private theorem symm_id (q : Fin 4) : (1 : Equiv.Perm (Fin 4)).symm q = q := rfl

private theorem wave_next (u v b : ℝ) (q : Fin 4) :
    wave u v b (q + 1) = wave (-v) u b q := by
  fin_cases q <;> simp [wave]

private theorem wave_prev (u v b : ℝ) (q : Fin 4) :
    wave u v b (q - 1) = wave v (-u) b q := by
  fin_cases q <;> simp [wave]

private theorem gathered_current (u v b : ℝ) :
    gatherEdges grid (current grid (wave u v b)) = wave (-u) (-v) 0 := by
  funext q
  simp [grid, gatherEdges, current, Field.ofComponents, Field.x, Field.y, Field.z,
      Module.End.mul_apply, Prod.ext_iff, symm_id, wave_next, wave_prev]
  fin_cases q <;> simp [wave]
  all_goals (repeat' apply And.intro) <;> ring

private theorem gathered_field (u v b : ℝ) :
    gatherEdges grid (pairing grid (wave u v b)) = wave (u / 2) (v / 2) b := by
  funext q
  simp [grid, gatherEdges, pairing, scatter, gatherFaces, Field.ofComponents, Field.x,
      Field.y, Field.z, Module.End.mul_apply, Prod.ext_iff, symm_id, wave_next, wave_prev]
  fin_cases q <;> simp [wave]
  all_goals (repeat' apply And.intro) <;> ring

private theorem curl_scatter (u v b : ℝ) :
    curl grid (scatter grid (wave u v b)) = wave (-u) (-v) 0 := by
  funext q
  simp [grid, curl, scatter, Field.ofComponents, Field.x, Field.y, Field.z,
      Module.End.mul_apply, Prod.ext_iff, symm_id, wave_next, wave_prev]
  fin_cases q <;> simp [wave]
  all_goals (repeat' apply And.intro) <;> ring

/-- The two transverse amplitudes have angular velocity equal to the axial field. -/
theorem rate_wave (u v b : ℝ) :
    rate grid (fun _ ↦ 1) (wave u v b) = wave (-v * b) (u * b) 0 := by
  have hc : (fun q ↦ hallCross 1 (wave (-u) (-v) 0 q) (wave (u / 2) (v / 2) b q)) =
      wave (-v * b) (u * b) 0 := by
    funext q
    fin_cases q <;> simp [wave, hallCross, Prod.ext_iff] <;> ring
  rw [rate, electricField, gathered_current, gathered_field, hc, curl_scatter]
  funext q
  fin_cases q <;> simp [wave]

/-- The physical endpoint at any signed duration is a rotation by that many radians. -/
theorem flowEndpoint (A h : ℝ) :
    FlowEndpoint grid (fun _ ↦ 1) h (wave A 0 1)
      (wave (A * Real.cos h) (A * Real.sin h) 1) := by
  refine ⟨fun t ↦ wave (A * Real.cos (h * t)) (A * Real.sin (h * t)) 1,
    by simp, by simp, fun t _ q ↦ ?_⟩
  have hθ : HasDerivAt (fun s : ℝ ↦ h * s) h t := by
    simpa using (hasDerivAt_id' t).const_mul h
  have hx := hθ.cos.const_mul A
  have hy := hθ.sin.const_mul A
  have hz := hasDerivAt_const t (1 : ℝ)
  rw [rate_wave]
  fin_cases q
  · refine (hx.prodMk (hy.prodMk hz)).congr_deriv ?_
    simp [wave, Prod.ext_iff, smul_eq_mul]
    constructor <;> ring
  · refine (hy.neg.prodMk (hx.prodMk hz)).congr_deriv ?_
    simp [wave, Prod.ext_iff, smul_eq_mul]
    constructor <;> ring
  · refine (hx.neg.prodMk (hy.neg.prodMk hz)).congr_deriv ?_
    simp [wave, Prod.ext_iff, smul_eq_mul]
    constructor <;> ring
  · refine (hy.prodMk (hx.neg.prodMk hz)).congr_deriv ?_
    simp [wave, Prod.ext_iff, smul_eq_mul]
    constructor <;> ring

theorem flowEndpoint_iff (A h : ℝ) (y : Density (Fin 4)) :
    FlowEndpoint grid (fun _ ↦ 1) h (wave A 0 1) y ↔
      y = wave (A * Real.cos h) (A * Real.sin h) 1 :=
  ⟨fun hy ↦ (flowEndpoint_unique ..).unique hy (flowEndpoint A h),
    fun he ↦ he.symm ▸ flowEndpoint A h⟩

/-- The midpoint equation at duration two is solved by a quarter turn. -/
theorem quarter_turn_residual (A : ℝ) :
    faradayResidual grid (fun _ ↦ 1) 2 (wave A 0 1) (wave 0 A 1) = 0 := by
  have hm : NativeHallGuide.midpoint (wave A 0 1) (wave 0 A 1) = wave (A / 2) (A / 2) 1 := by
    funext q
    fin_cases q <;> simp [NativeHallGuide.midpoint, wave, smul_eq_mul, Prod.ext_iff]
    all_goals (repeat' apply And.intro) <;> ring
  rw [faradayResidual, hm, rate_wave]
  funext q
  fin_cases q <;> simp [wave, smul_eq_mul, Prod.ext_iff]
  all_goals (repeat' apply And.intro) <;> ring

private theorem cos_two_bound : Real.cos 2 ≤ -(31 / 81) := by
  have hc := Real.cos_two_mul 1
  rw [mul_one] at hc
  rw [hc]
  nlinarith [Real.cos_one_le, Real.cos_one_pos]

/-- All four sites contribute equally to the squared density error. -/
theorem wave_error (A u v : ℝ) :
    pair (wave 0 A 1 - wave u v 1) (wave 0 A 1 - wave u v 1) =
      4 * (u ^ 2 + (A - v) ^ 2) := by
  simp [pair, Fin.sum_univ_succ, wave, dot]
  ring

/-- A vanishing full Faraday residual coexists with a strict density error
above 0.02 for the amplitude and largest time step in the example. -/
theorem zero_residual_phase_gap :
    faradayResidual grid (fun _ ↦ 1) 2 (wave (1 / 32) 0 1) (wave 0 (1 / 32) 1) = 0 ∧
    ∀ y, FlowEndpoint grid (fun _ ↦ 1) 2 (wave (1 / 32) 0 1) y →
      1 / 50 < densityL2 (wave 0 (1 / 32) 1 - y) := by
  refine ⟨quarter_turn_residual _, fun y hy ↦ ?_⟩
  rw [(flowEndpoint_iff ..).mp hy, densityL2, wave_error]
  apply Real.lt_sqrt_of_sq_lt
  have hc : (31 / 81 : ℝ) ^ 2 ≤ Real.cos 2 ^ 2 := by
    nlinarith [cos_two_bound]
  nlinarith [sq_nonneg (1 / 32 - 1 / 32 * Real.sin 2)]

end

/-- info: 'Mhd.HallTemporalWhistler.rate_wave' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rate_wave

/-- info: 'Mhd.HallTemporalWhistler.flowEndpoint_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flowEndpoint_iff

/-- info: 'Mhd.HallTemporalWhistler.quarter_turn_residual' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quarter_turn_residual

/-- info: 'Mhd.HallTemporalWhistler.zero_residual_phase_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_residual_phase_gap

end Mhd.HallTemporalWhistler
