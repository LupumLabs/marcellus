import Navier.Analysis.MeasuredOrbit
import Navier.Analysis.TrialSelection
import Navier.CyclicTail.PeakLedger
import Navier.CyclicTail.PeakRigidity
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# A measured branch for the candidate sector

The Gram operator includes the input projection on both sides. Its least
upper form bound is the existing squared candidate gain. A single measured
trial then selects a differentiable top branch on the local cell.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open ContinuousLinearMap Filter Topology Navier.Analysis
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

def candidateGram (t : ℝ) := (adjoint (candidateFlow t)).comp (candidateFlow t)

theorem candidateGram_analytic (t : ℝ) : AnalyticAt ℝ candidateGram t := by
  have flow : AnalyticAt ℝ candidateFlow t :=
    (weightedFlow_analytic t).fun_mul (analyticAt_const (v := Symmetry.candidate))
  let starMap : (Lattice →L[ℝ] Lattice) →L[ℝ] (Lattice →L[ℝ] Lattice) :=
    (starL' ℝ).toContinuousLinearMap
  exact ((starMap.analyticAt _).comp flow).fun_mul flow

theorem candidateGram_family : MeasuredOrbit.Family candidateGram where
  sym t x y := by
    change ⟪adjoint (candidateFlow t) (candidateFlow t x), y⟫_ℝ =
      ⟪x, adjoint (candidateFlow t) (candidateFlow t y)⟫_ℝ
    rw [adjoint_inner_left, adjoint_inner_right]
  diff t := (candidateGram_analytic t).differentiableAt
  diff₂ t := (candidateGram_analytic t).deriv.differentiableAt
  diff₃ t := (candidateGram_analytic t).deriv.deriv.differentiableAt

theorem candidateGram_form (t : ℝ) (x : Lattice) :
    ⟪x, candidateGram t x⟫_ℝ = ‖candidateFlow t x‖ ^ 2 := by
  rw [candidateGram, comp_apply, adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- The variational edge agrees with the squared norm even before attainment. -/
theorem candidateGram_edge (t : ℝ) :
    IsLeast {a : ℝ | ∀ x : Lattice, ⟪x, candidateGram t x⟫_ℝ ≤ a * ‖x‖ ^ 2}
      (candidateGainSq t) := by
  constructor
  · intro x
    rw [candidateGram_form]
    have h := pow_le_pow_left₀ (norm_nonneg _) ((candidateFlow t).le_opNorm x) 2
    rw [mul_pow] at h
    exact h
  intro a bound
  obtain ⟨u, hu, _⟩ := gainMap_background t 20
  have pos : 0 ≤ a := by
    have h := bound (u 0)
    rw [candidateGram_form, hu.1 0, one_pow, mul_one] at h
    exact (sq_nonneg _).trans h
  change ‖candidateFlow t‖ ^ 2 ≤ a
  apply (Real.le_sqrt (norm_nonneg _) pos).mp
  refine opNorm_le_of_unit_norm (Real.sqrt_nonneg _) fun x hx => ?_
  apply (Real.le_sqrt (norm_nonneg _) pos).mpr
  simpa only [candidateGram_form, hx, one_pow, mul_one] using bound x

/-- Positive overlap with the measured input fixes a single sign throughout
the cell, with ordinary derivatives at both endpoints. -/
theorem candidate_branch {u z : Lattice} (m : MeasuredOrbit.Measurements candidateGram u z) :
    ∃ v : ℝ → Lattice, ∀ t ∈ MeasuredOrbit.cell,
      (∀ᶠ s in 𝓝 t, ReducedCurvature.EigenpairAt candidateGram v candidateGainSq s) ∧
      0 < ⟪u, v t⟫_ℝ :=
  trial_selection (c := 0.9661) m.unit (fun t _ ha => (candidateGram_edge t).2 ha)
    (fun t => (candidateGram_edge t).1) (fun _ ht => m.neighborhood candidateGram_family ht)

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.candidateGram_analytic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.candidateGram_analytic

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.candidateGram_family' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.candidateGram_family

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.candidateGram_form' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.candidateGram_form

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.candidateGram_edge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.candidateGram_edge

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.candidate_branch' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.candidate_branch
