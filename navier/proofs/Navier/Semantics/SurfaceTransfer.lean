import Navier.Semantics.FixedDiffusion
import Mathlib.Tactic.Positivity

/-! Eliminate a nonnegative cell-to-surface resistance without adding material storage. -/

namespace Navier.Semantics.FixedDiffusion

open Finset
open scoped NNReal

noncomputable section

/-- The factor is uniform surface kinetics times per-area diffusion resistance. -/
structure SurfaceTransfer {cells faces : ℕ} (m : Model cells faces) where
  resistanceFactor : Fin cells → ℝ≥0

namespace SurfaceTransfer

variable {cells faces : ℕ} {m : Model cells faces} (t : SurfaceTransfer m)

def effective : Model cells faces :=
  { m with
    surface := fun i => m.surface i / (1 + t.resistanceFactor i)
    surface_positive := by
      obtain ⟨i, hi, positive⟩ := (sum_pos_iff_of_nonneg
        (fun j (_ : j ∈ (univ : Finset (Fin cells))) => (m.surface j).property)).mp m.surface_positive
      apply (sum_pos_iff_of_nonneg (fun j _ => NNReal.coe_nonneg _)).mpr
      refine ⟨i, hi, ?_⟩
      simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_one]
      exact div_pos positive (by positivity) }

def trace (saturation : ℝ) (c : Fin cells → ℝ) (i : Fin cells) : ℝ :=
  (c i + (t.resistanceFactor i : ℝ) * saturation) / (1 + (t.resistanceFactor i : ℝ))

theorem trace_balance (saturation : ℝ) (c : Fin cells → ℝ) (i : Fin cells) :
    t.trace saturation c i - c i =
      (t.resistanceFactor i : ℝ) * (saturation - t.trace saturation c i) := by
  unfold trace
  have denominator : (1 + (t.resistanceFactor i : ℝ)) ≠ 0 := ne_of_gt (by positivity)
  field_simp
  ring

theorem trace_unique (saturation : ℝ) (c : Fin cells → ℝ) (i : Fin cells) {surface : ℝ}
    (balance : surface - c i = (t.resistanceFactor i : ℝ) * (saturation - surface)) :
    surface = t.trace saturation c i := by
  unfold trace
  apply (eq_div_iff (ne_of_gt (show 0 < 1 + (t.resistanceFactor i : ℝ) by positivity))).mpr
  nlinarith

theorem trace_range {saturation : ℝ} {c : Fin cells → ℝ}
    (sat : 0 ≤ saturation) (range : ∀ i, 0 ≤ c i ∧ c i ≤ saturation) :
    ∀ i, 0 ≤ t.trace saturation c i ∧ t.trace saturation c i ≤ saturation := by
  intro i
  have denominator : 0 < 1 + (t.resistanceFactor i : ℝ) := by positivity
  constructor
  · exact div_nonneg (add_nonneg (range i).1
      (mul_nonneg (t.resistanceFactor i).property sat)) (le_of_lt denominator)
  · apply (div_le_iff₀ denominator).mpr
    nlinarith [(range i).2]

theorem flux_eq (saturation : ℝ) (c : Fin cells → ℝ) (i : Fin cells) :
    (m.surface i : ℝ) * (saturation - t.trace saturation c i) =
      (t.effective.surface i : ℝ) * (saturation - c i) := by
  simp only [trace, effective, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one]
  have denominator : (1 + (t.resistanceFactor i : ℝ)) ≠ 0 := ne_of_gt (by positivity)
  field_simp
  ring

theorem physical_release (saturation : ℝ) (c : Fin cells → ℝ) :
    m.release saturation (t.trace saturation c) = t.effective.release saturation c := by
  apply sum_congr rfl
  intro i _
  exact t.flux_eq saturation c i

theorem release_from_trace (saturation : ℝ) (c : Fin cells → ℝ) :
    t.effective.release saturation c =
      (∑ i, (m.surface i : ℝ)) * (saturation - m.reactionMean (t.trace saturation c)) := by
  rw [← t.physical_release, m.release_eq]
  unfold Model.reactionMean
  have nonzero := ne_of_gt m.surface_positive
  field_simp

theorem implicit_physical_ledger {dt saturation : ℝ} {old next : Fin cells → ℝ}
    (step : t.effective.ImplicitStep dt saturation old next) :
    ∑ i, (m.volume i : ℝ) * (next i - old i) =
      dt * m.release saturation (t.trace saturation next) := by
  rw [t.physical_release]
  exact t.effective.implicit_ledger step

theorem implicit_range [NeZero cells] {dt saturation : ℝ} {old next : Fin cells → ℝ}
    (time : 0 ≤ dt) (sat : 0 ≤ saturation) (initial : ∀ i, 0 ≤ old i ∧ old i ≤ saturation)
    (step : t.effective.ImplicitStep dt saturation old next) :
    ∀ i, (0 ≤ next i ∧ next i ≤ saturation) ∧
      (0 ≤ t.trace saturation next i ∧ t.trace saturation next i ≤ saturation) := by
  have range := t.effective.implicit_range time sat initial step
  exact fun i => ⟨range i, t.trace_range sat range i⟩

def drive (c : Fin cells → ℝ) (rate : ℝ) : ℝ :=
  rate / (∑ i, (t.effective.surface i : ℝ)) + t.effective.reactionMean c

def portTrace (c : Fin cells → ℝ) (rate : ℝ) : Fin cells → ℝ :=
  t.trace (t.drive c rate) c

theorem drive_release (c : Fin cells → ℝ) (rate : ℝ) :
    t.effective.release (t.drive c rate) c = rate := by
  rw [← t.effective.robin_total]
  exact t.effective.port_total c rate

theorem drive_from_trace (c : Fin cells → ℝ) (rate : ℝ) :
    t.drive c rate = rate / (∑ i, (m.surface i : ℝ)) + m.reactionMean (t.portTrace c rate) := by
  have identity := t.release_from_trace (t.drive c rate) c
  rw [t.drive_release] at identity
  unfold portTrace
  have nonzero := ne_of_gt m.surface_positive
  field_simp
  nlinarith

theorem physical_port (c : Fin cells → ℝ) (rate : ℝ) (i : Fin cells) :
    t.effective.port c rate i = m.diffusion c i + (m.surface i : ℝ) *
      (rate / (∑ j, (m.surface j : ℝ)) + m.reactionMean (t.portTrace c rate) - t.portTrace c rate i) := by
  calc
    _ = m.diffusion c i + (m.surface i : ℝ) * (t.drive c rate - t.portTrace c rate i) := by
      rw [portTrace, t.flux_eq]
      rfl
    _ = _ := by rw [t.drive_from_trace c rate]

theorem portTrace_robin (saturation : ℝ) (c : Fin cells → ℝ) :
    t.portTrace c (t.effective.release saturation c) = t.trace saturation c := by
  have identity : t.drive c (t.effective.release saturation c) = saturation := by
    unfold drive Model.reactionMean
    rw [t.effective.release_eq]
    have nonzero := ne_of_gt t.effective.surface_positive
    field_simp
    ring
  simp only [portTrace, identity]

end SurfaceTransfer
end
end Navier.Semantics.FixedDiffusion

/-- info: 'Navier.Semantics.FixedDiffusion.SurfaceTransfer.trace_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.SurfaceTransfer.trace_balance

/-- info: 'Navier.Semantics.FixedDiffusion.SurfaceTransfer.trace_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.SurfaceTransfer.trace_unique

/-- info: 'Navier.Semantics.FixedDiffusion.SurfaceTransfer.trace_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.SurfaceTransfer.trace_range

/-- info: 'Navier.Semantics.FixedDiffusion.SurfaceTransfer.flux_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.SurfaceTransfer.flux_eq

/-- info: 'Navier.Semantics.FixedDiffusion.SurfaceTransfer.physical_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.SurfaceTransfer.physical_release

/-- info: 'Navier.Semantics.FixedDiffusion.SurfaceTransfer.release_from_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.SurfaceTransfer.release_from_trace

/-- info: 'Navier.Semantics.FixedDiffusion.SurfaceTransfer.implicit_physical_ledger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.SurfaceTransfer.implicit_physical_ledger

/-- info: 'Navier.Semantics.FixedDiffusion.SurfaceTransfer.implicit_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.SurfaceTransfer.implicit_range

/-- info: 'Navier.Semantics.FixedDiffusion.SurfaceTransfer.drive_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.SurfaceTransfer.drive_release

/-- info: 'Navier.Semantics.FixedDiffusion.SurfaceTransfer.drive_from_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.SurfaceTransfer.drive_from_trace

/-- info: 'Navier.Semantics.FixedDiffusion.SurfaceTransfer.physical_port' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.SurfaceTransfer.physical_port

/-- info: 'Navier.Semantics.FixedDiffusion.SurfaceTransfer.portTrace_robin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FixedDiffusion.SurfaceTransfer.portTrace_robin
