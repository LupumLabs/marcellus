import Navier.CyclicTail.FrequencyResponse
import Navier.CyclicTail.RelaxationSector
import Navier.CyclicTail.SectorReplay

/-! Bind all twelve accepted Gram pairs to one common metric. -/

namespace Navier.CyclicTail.Lattice.Relaxation

open Five

set_option autoImplicit false

/-- Fix one operator for all twelve Gram pairs. -/
def CandidateReplay (M : Lattice →L[ℝ] Lattice) (m b ρ : ℝ) : Prop :=
  ∀ t σ (h : representative σ),
    Replayed (layout σ h).order (candidateEntry M m b ρ t σ)

theorem SectorCandidate.of_replay {M : Lattice →L[ℝ] Lattice} {m b ρ : ℝ}
    (candidate : SectorCandidate M) (checks : CandidateReplay M m b ρ)
    (gap : ρ < 43 / 75) (hm : 0 < m) (hm' : m ≤ 1) (hb : 1 ≤ b) :
    CommonMetric M m b ρ := by
  refine candidate.common gap hm hm' hb ?_
  intro t σ h x
  obtain ⟨_, _, gram⟩ := (checks t σ h).gram
    (candidateEntry_symm M m b ρ candidate.selfAdjoint t σ)
  exact gram.nonneg x

/-- Target for the rounded two-color proposal. Neither construction of the
operator nor certification of the arrays is asserted here. -/
theorem two_color_decay {M : Lattice →L[ℝ] Lattice} {T a : ℝ}
    (candidate : SectorCandidate M)
    (checks : CandidateReplay M (971799 / 1000000) (1028201 / 1000000) (1 / 20))
    (hT : 0 ≤ T) (ha : |a| ≤ 20) :
    ‖NormedSpace.exp (T • (-atAmplitude a))‖ ≤
      Real.sqrt (1028201 / 971799) * Real.exp (-(T / 20)) := by
  have h := candidate.of_replay checks (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h.decay (by norm_num) hT ha using 1
  congr 2 <;> norm_num
  ring

def MetricReplay (R : ℕ) (c m b ρ : ℝ) : Prop :=
  ∀ t σ (h : representative σ),
    Replayed (layout σ h).order (sectorEntry R c m b ρ t σ)

theorem MetricReplay.common {R : ℕ} {c m b ρ : ℝ}
    (checks : MetricReplay R c m b ρ)
    (hR : R ≤ 5) (gap : ρ < 43 / 75)
    (hm : 0 < m) (hm' : m ≤ 1) (hb : 1 ≤ b) :
    CommonMetric (commutatorMetric R c) m b ρ := by
  refine (commutator_candidate hR c).of_replay ?_ gap hm hm' hb
  intro t σ h
  have same : sectorEntry R c m b ρ t σ =
      candidateEntry (commutatorMetric R c) m b ρ t σ :=
    funext fun _ => funext fun _ => sectorEntry_eq R c m b ρ t σ _ _
  rw [← same]
  exact checks t σ h

theorem MetricReplay.decay {R : ℕ} {c m b ρ T a : ℝ}
    (checks : MetricReplay R c m b ρ)
    (hR : R ≤ 5) (hr : 0 < ρ) (gap : ρ < 43 / 75)
    (hm : 0 < m) (hm' : m ≤ 1) (hb : 1 ≤ b)
    (hT : 0 ≤ T) (ha : |a| ≤ 20) :
    ‖NormedSpace.exp (T • (-atAmplitude a))‖ ≤
      Real.sqrt (b / m) * Real.exp (-(ρ * T)) := by
  exact (checks.common hR gap hm hm' hb).decay hr hT ha

/-- The radius-five rate extends the imaginary-axis certificate to |a| < 160/7.
The inverse bound uses the metric angle, independent of the forcing frequency. -/
theorem eighth_frequency {a : ℝ}
    (checks : MetricReplay 5 (3 / 8) (849 / 1000) (1263 / 1000) (1 / 8))
    (ha : |a| < 160 / 7) (ω : ℝ) :
    ∃ H : Quadratures ≃L[ℝ] Quadratures, H.toContinuousLinearMap = frequencyOperator a 0 ω ∧
      ‖H.symm.toContinuousLinearMap‖ ≤
        ((1 - 7 * |a| / 160) * Navier.Analysis.metricCosine (849 / 1000) (1263 / 1000))⁻¹ := by
  have h := checks.common (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : rateAt (1 / 8) a + 0 = 1 - 7 * |a| / 160 := by unfold rateAt; ring
  simpa only [e] using h.frequency_inverse (a := a) (s := 0) ω (by rw [e]; linarith only [ha])

theorem primary_decay {T a : ℝ}
    (checks : MetricReplay 3 (1 / 6) (927 / 1000) (223 / 200) (1 / 20))
    (hT : 0 ≤ T) (ha : |a| ≤ 20) :
    ‖NormedSpace.exp (T • (-atAmplitude a))‖ ≤
      Real.sqrt (1115 / 927) * Real.exp (-(T / 20)) := by
  convert checks.decay (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hT ha using 1
  congr 2 <;> norm_num
  ring

end Navier.CyclicTail.Lattice.Relaxation

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.MetricReplay.common' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.MetricReplay.common

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.MetricReplay.decay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.MetricReplay.decay

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.primary_decay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.primary_decay

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.eighth_frequency' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.eighth_frequency

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.SectorCandidate.of_replay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.SectorCandidate.of_replay

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.two_color_decay' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.two_color_decay
