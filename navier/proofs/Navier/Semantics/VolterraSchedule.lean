import Navier.Semantics.VolterraPartition
import Navier.Semantics.CyclicSmoothing

/-! Mesh-independent uniform schedules with a fixed contraction margin. -/

namespace Navier.Semantics.VolterraDiffusion

open DissolutionKinetics CyclicSpectrum
open scoped NNReal

noncomputable section

namespace Window

/-- The linear and square-root contributions each receive a quarter of the gain budget. -/
def smoothingStep (law : Law) (stocks : StockRange) (d : ℝ) (C : ℝ≥0) : ℝ≥0 :=
  let a := law.stockLip stocks + law.sampleLip stocks * C
  let b := 2 * law.sampleLip stocks * C * ⟨Real.sqrt (Real.pi / (8 * d)), Real.sqrt_nonneg _⟩
  min (1 / (4 * (a + 1))) ((1 / (4 * (b + 1))) ^ 2)

theorem smoothingStep_positive (law : Law) (stocks : StockRange) (d : ℝ) (C : ℝ≥0) :
    0 < smoothingStep law stocks d C := by
  unfold smoothingStep
  positivity

theorem smoothing_gain_le_half (law : Law) (stocks : StockRange) (d : ℝ) (C : ℝ≥0)
    (t : ℝ≥0) (small : t ≤ smoothingStep law stocks d C) :
    (law.stockLip stocks : ℝ) * t + law.sampleLip stocks * smoothingMass d C t ≤ 1 / 2 := by
  let a : ℝ := law.stockLip stocks + law.sampleLip stocks * C
  let b : ℝ := 2 * law.sampleLip stocks * C * Real.sqrt (Real.pi / (8 * d))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have bounds : (t : ℝ) ≤ min (1 / (4 * (a + 1))) ((1 / (4 * (b + 1))) ^ 2) := by
    exact_mod_cast small
  have linear : (4 * (a + 1)) * t ≤ 1 := by
    have bound := bounds.trans (min_le_left _ _)
    nlinarith [(le_div_iff₀ (by positivity : 0 < 4 * (a + 1))).mp bound]
  have root : Real.sqrt (t : ℝ) ≤ 1 / (4 * (b + 1)) := by
    exact (Real.sqrt_le_left (by positivity)).mpr (bounds.trans (min_le_right _ _))
  have radical : (4 * (b + 1)) * Real.sqrt (t : ℝ) ≤ 1 := by
    nlinarith [(le_div_iff₀ (by positivity : 0 < 4 * (b + 1))).mp root]
  have formula : (law.stockLip stocks : ℝ) * t + law.sampleLip stocks * smoothingMass d C t =
      a * t + b * Real.sqrt (t : ℝ) := by
    dsimp [a, b, smoothingMass]
    ring
  rw [formula]
  nlinarith [t.coe_nonneg, Real.sqrt_nonneg (t : ℝ)]

end Window

/-- Coverage and kernel budgets belong to the same uniform schedule. -/
structure SmoothingSchedule (law : Law) (stocks : StockRange) (d : ℝ) (C T : ℝ≥0) where
  count : ℕ
  positive : 0 < count
  window : Window law stocks
  covers : (count : ℝ≥0) * window.duration = T
  kernel_mass : smoothingMass d C window.duration ≤ window.kernelMass
  gain_margin : (law.stockLip stocks : ℝ) * window.duration +
    law.sampleLip stocks * window.kernelMass ≤ 1 / 2

namespace SmoothingSchedule

variable {law : Law} {stocks : StockRange} {d : ℝ} {C T : ℝ≥0}

def windows (s : SmoothingSchedule law stocks d C T) : List (Window law stocks) :=
  List.replicate s.count s.window

theorem endTime (s : SmoothingSchedule law stocks d C T) : Window.endTime 0 s.windows = T := by
  simpa [Window.endTime_eq_sum, windows, nsmul_eq_mul] using s.covers

theorem mass (s : SmoothingSchedule law stocks d C T) (w : Window law stocks) (hw : w ∈ s.windows) :
    smoothingMass d C w.duration ≤ w.kernelMass := by
  have same : w = s.window := (List.mem_replicate.mp hw).2
  subst w
  exact s.kernel_mass

theorem gain (s : SmoothingSchedule law stocks d C T) (w : Window law stocks) (hw : w ∈ s.windows) :
    (law.stockLip stocks : ℝ) * w.duration + law.sampleLip stocks * w.kernelMass ≤ 1 / 2 := by
  have same : w = s.window := (List.mem_replicate.mp hw).2
  subst w
  exact s.gain_margin

/-- The count uses only the horizon and smoothing coefficients, never the spatial mesh. -/
def ofHorizon (law : Law) (stocks : StockRange) (d : ℝ) (C T : ℝ≥0) :
    SmoothingSchedule law stocks d C T := by
  let step := Window.smoothingStep law stocks d C
  let count := Nat.ceil (T / step) + 1
  have positive : 0 < count := Nat.succ_pos _
  have count_pos : (0 : ℝ≥0) < count := by exact_mod_cast positive
  have step_pos : 0 < step := Window.smoothingStep_positive law stocks d C
  have quotient : T / step ≤ (count : ℝ≥0) := by
    exact (Nat.le_ceil (T / step)).trans (by exact_mod_cast Nat.le_succ (Nat.ceil (T / step)))
  let duration := T / (count : ℝ≥0)
  have small : duration ≤ step := by
    apply (div_le_iff₀ count_pos).mpr
    simpa [mul_comm] using (div_le_iff₀ step_pos).mp quotient
  have gain := Window.smoothing_gain_le_half law stocks d C duration small
  let w : Window law stocks := {
    duration := duration
    kernelMass := ⟨smoothingMass d C duration, smoothingMass_nonnegative _ _ duration.coe_nonneg⟩
    gain := gain.trans_lt (by norm_num) }
  exact {
    count := count
    positive := positive
    window := w
    covers := mul_div_cancel₀ T (ne_of_gt count_pos)
    kernel_mass := le_rfl
    gain_margin := gain }

theorem ofHorizon_count (law : Law) (stocks : StockRange) (d : ℝ) (C T : ℝ≥0) :
    (ofHorizon law stocks d C T).count = Nat.ceil (T / Window.smoothingStep law stocks d C) + 1 := rfl

theorem zero_horizon (law : Law) (stocks : StockRange) (d : ℝ) (C : ℝ≥0) :
    (ofHorizon law stocks d C 0).count = 1 ∧
    (ofHorizon law stocks d C 0).window.duration = 0 ∧
    (ofHorizon law stocks d C 0).window.kernelMass = 0 := by
  simp [ofHorizon, smoothingMass_zero]
  rfl

end SmoothingSchedule
end
end Navier.Semantics.VolterraDiffusion

/-- info: 'Navier.Semantics.VolterraDiffusion.Window.smoothingStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Window.smoothingStep

/-- info: 'Navier.Semantics.VolterraDiffusion.Window.smoothingStep_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Window.smoothingStep_positive

/-- info: 'Navier.Semantics.VolterraDiffusion.Window.smoothing_gain_le_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.Window.smoothing_gain_le_half

/-- info: 'Navier.Semantics.VolterraDiffusion.SmoothingSchedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.SmoothingSchedule

/-- info: 'Navier.Semantics.VolterraDiffusion.SmoothingSchedule.windows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.SmoothingSchedule.windows

/-- info: 'Navier.Semantics.VolterraDiffusion.SmoothingSchedule.endTime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.SmoothingSchedule.endTime

/-- info: 'Navier.Semantics.VolterraDiffusion.SmoothingSchedule.mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.SmoothingSchedule.mass

/-- info: 'Navier.Semantics.VolterraDiffusion.SmoothingSchedule.gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.SmoothingSchedule.gain

/-- info: 'Navier.Semantics.VolterraDiffusion.SmoothingSchedule.ofHorizon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.SmoothingSchedule.ofHorizon

/-- info: 'Navier.Semantics.VolterraDiffusion.SmoothingSchedule.ofHorizon_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.SmoothingSchedule.ofHorizon_count

/-- info: 'Navier.Semantics.VolterraDiffusion.SmoothingSchedule.zero_horizon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.VolterraDiffusion.SmoothingSchedule.zero_horizon
